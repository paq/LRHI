// Direct3D 12 shim, on enhanced barriers. d3d12.dll and dxgi.dll are opened at run time.
//
// Lean links with its own C++ runtime, so this file uses no exceptions, no `new` and no
// standard library types.
#include "lrhi.h"

#include <stdlib.h>
#include <windows.h>

#include <directx/d3d12.h>
#include <directx/d3d12sdklayers.h>
#include <dxgi1_6.h>
#include <dcomp.h>
#include <dxguids/dxguids.h>

namespace {

constexpr UINT imageCapacity = 4096;

constexpr UINT passLimit = 64;
constexpr UINT passSlots = LRHI_FRAMES * passLimit;
struct PassData {
    uint64_t start, end, samples;
    D3D12_QUERY_DATA_PIPELINE_STATISTICS stats;
};
constexpr UINT64 passBase = 2 * LRHI_FRAMES * sizeof(uint64_t);
struct Frame {
    UINT passes;
    ID3D12DescriptorHeap* images;
    UINT imageCount;
    ID3D12CommandAllocator* allocator;
    uint64_t point; // Fence value of its last submission.
};

struct Device {
    HMODULE d3d12, dxgi;
    IDXGIFactory6* factory;
    ID3D12Device10* device;
    PFN_D3D12_SERIALIZE_ROOT_SIGNATURE serialize_root;
    ID3D12InfoQueue* messages; // Null without validation.
    ID3D12CommandQueue* queue;
    ID3D12CommandQueue* workers[2];
    ID3D12CommandSignature* indirect[3];
    ID3D12GraphicsCommandList7* commands;
    ID3D12GraphicsCommandList9* biasCommands;
    bool recording;
    // Keep the previous frame's completed query range intact until submission.
    UINT recordedPasses;
    // Direct3D 12 copies the views out at each pass, so every pass can write over them.
    ID3D12DescriptorHeap* targets;
    ID3D12DescriptorHeap* depthTarget;
    ID3D12DescriptorHeap* samplers;
    ID3D12Fence* fence;
    HANDLE event;
    uint64_t submitted;
    // Two timestamps for each frame. Null unless timing is on.
    ID3D12QueryHeap *times, *visibility, *statistics;
    ID3D12Resource* times_buffer;
    const uint64_t* ticks; // Where `times_buffer` is mapped.
    uint64_t tick_rate;    // Per second.
    Frame frames[LRHI_FRAMES];
    uint32_t frame; // The frame being recorded.
    char name[256];
};

struct Pipeline {
    lrhi_bindings bindings;
    ID3D12RootSignature* root;
    ID3D12PipelineState* state;
    bool graphics;
    D3D_PRIMITIVE_TOPOLOGY primitive;
};

struct Buffer {
    ID3D12Resource* resource;
    uint8_t* mapped;
    bool readback;
};

enum { IMAGES = 3 };

struct Swapchain {
    bool sampled;
    HWND window;
    bool composition;
    UINT interval;
    lrhi_present_history history;
    HMODULE library;
    IDCompositionDevice* compositor;
    IDCompositionTarget* target;
    IDCompositionVisual* visual;
    DXGI_FORMAT format;
    IDXGISwapChain3* chain; // Null until the window has an area to draw to.
    ID3D12Resource* images[IMAGES];
};

lean_external_class* device_class;

Device* get(b_lean_obj_arg d) { return static_cast<Device*>(lean_get_external_data(d)); }

lean_obj_res failed(const char* call, HRESULT result) {
    if (result == DXGI_ERROR_DEVICE_REMOVED || result == DXGI_ERROR_DEVICE_RESET ||
        result == DXGI_ERROR_DEVICE_HUNG || result == DXGI_ERROR_DRIVER_INTERNAL_ERROR) {
        return lrhi_error("LRHI device lost: Direct3D 12 %s (0x%08lx)", call, static_cast<unsigned long>(result));
    }
    return lrhi_error("Direct3D 12: %s failed with HRESULT 0x%08lx", call, static_cast<unsigned long>(result));
}

template <typename T> void release(T*& object) {
    if (object) {
        object->Release();
        object = nullptr;
    }
}

HRESULT wait(Device* d, uint64_t point) {
    const uint64_t completed = d->fence->GetCompletedValue();
    if (completed == UINT64_MAX) return DXGI_ERROR_DEVICE_REMOVED;
    if (completed >= point) {
        return S_OK;
    }
    const HRESULT r = d->fence->SetEventOnCompletion(point, d->event);
    if (SUCCEEDED(r)) {
        if (WaitForSingleObject(d->event, INFINITE) != WAIT_OBJECT_0) return HRESULT_FROM_WIN32(GetLastError());
        if (d->fence->GetCompletedValue() == UINT64_MAX) return DXGI_ERROR_DEVICE_REMOVED;
    }
    return r;
}

// Waits for everything on the queue. A present comes after the fence value of its frame, so waiting
// for the last submission is not enough before the images go away.
HRESULT wait_idle(Device* d) {
    // Present and resize are not submissions. A private fence keeps these
    // drains out of completedValue and preserves contiguous public points.
    ID3D12Fence* idle = nullptr;
    HRESULT r = d->device->CreateFence(0, D3D12_FENCE_FLAG_NONE, __uuidof(ID3D12Fence),
                                       reinterpret_cast<void**>(&idle));
    if (FAILED(r)) return r;
    if (d->submitted) r = d->queue->Wait(d->fence, d->submitted);
    if (SUCCEEDED(r)) r = d->queue->Signal(idle, 1);
    // A null event blocks the caller until the requested value is reached.
    if (SUCCEEDED(r)) r = idle->SetEventOnCompletion(1, nullptr);
    if (SUCCEEDED(r) && idle->GetCompletedValue() == UINT64_MAX) r = DXGI_ERROR_DEVICE_REMOVED;
    release(idle);
    return r;
}

// Releases whatever has been created so far. Also the second half of a failed open.
void shutdown(Device* d) {
    if (d->fence && d->event) {
        wait(d, d->submitted);
    }
    release(d->biasCommands);
    release(d->commands);
    for (Frame& f : d->frames) {
        release(f.images);
        release(f.allocator);
    }
    release(d->targets);
    release(d->depthTarget);
    release(d->samplers);
    release(d->times_buffer);
    release(d->times);
    release(d->visibility);
    release(d->statistics);
    release(d->fence);
    for (auto& signature : d->indirect) release(signature);
    for (auto& worker : d->workers) release(worker);
    release(d->queue);
    release(d->messages);
    release(d->device);
    release(d->factory);
    if (d->d3d12) FreeLibrary(d->d3d12);
    if (d->dxgi) FreeLibrary(d->dxgi);
    d->d3d12 = d->dxgi = nullptr;
    if (d->event) {
        CloseHandle(d->event);
        d->event = nullptr;
    }
}

void finalize(void* data) {
    shutdown(static_cast<Device*>(data));
    free(data);
}

lean_obj_res create(Device* d, bool validation, uint8_t software_mode, uint32_t index) {
    const HMODULE d3d12 = d->d3d12 = LoadLibraryA("d3d12.dll");
    const HMODULE dxgi = d->dxgi = LoadLibraryA("dxgi.dll");
    if (!d3d12 || !dxgi) {
        return lrhi_error("Direct3D 12: d3d12.dll or dxgi.dll is missing");
    }
    using CreateFactory = HRESULT(WINAPI*)(UINT, REFIID, void**);
    const auto create_factory =
        reinterpret_cast<CreateFactory>(reinterpret_cast<void*>(GetProcAddress(dxgi, "CreateDXGIFactory2")));
    const auto create_device = reinterpret_cast<PFN_D3D12_CREATE_DEVICE>(
        reinterpret_cast<void*>(GetProcAddress(d3d12, "D3D12CreateDevice")));
    const auto get_debug = reinterpret_cast<PFN_D3D12_GET_DEBUG_INTERFACE>(
        reinterpret_cast<void*>(GetProcAddress(d3d12, "D3D12GetDebugInterface")));
    d->serialize_root = reinterpret_cast<PFN_D3D12_SERIALIZE_ROOT_SIGNATURE>(
        reinterpret_cast<void*>(GetProcAddress(d3d12, "D3D12SerializeRootSignature")));
    if (!create_factory || !create_device || !get_debug || !d->serialize_root) {
        return lrhi_error("Direct3D 12: the system libraries lack a required entry point");
    }

    if (validation) {
        ID3D12Debug* debug = nullptr;
        const HRESULT r = get_debug(__uuidof(ID3D12Debug), reinterpret_cast<void**>(&debug));
        if (FAILED(r)) {
            return failed("D3D12GetDebugInterface", r);
        }
        debug->EnableDebugLayer();
        debug->Release();
    }

    HRESULT r = create_factory(0, __uuidof(IDXGIFactory6), reinterpret_cast<void**>(&d->factory));
    if (FAILED(r)) {
        return failed("CreateDXGIFactory2", r);
    }

    const bool force_warp = software_mode == 2;
    const bool allow_software = software_mode != 0;
    // Explicit WARP skips hardware enumeration entirely.
    for (UINT i = index ? index - 1 : 0; !d->device; ++i) {
        IDXGIAdapter1* adapter = nullptr;
        const bool hardware = !force_warp && SUCCEEDED(d->factory->EnumAdapterByGpuPreference(
            i, DXGI_GPU_PREFERENCE_HIGH_PERFORMANCE, __uuidof(IDXGIAdapter1), reinterpret_cast<void**>(&adapter)));
        if (index && !hardware) return lrhi_error("Direct3D 12: requested adapter %u unavailable", index);
        if (!hardware &&
            (!allow_software ||
             FAILED(d->factory->EnumWarpAdapter(__uuidof(IDXGIAdapter1), reinterpret_cast<void**>(&adapter))))) {
            if (force_warp) return lrhi_error("Direct3D 12: requested WARP adapter unavailable");
            return lrhi_error("Direct3D 12: no adapter supports enhanced barriers at feature level 12.0");
        }
        DXGI_ADAPTER_DESC1 desc = {};
        adapter->GetDesc1(&desc);
        if (!hardware || (index && allow_software) || !(desc.Flags & DXGI_ADAPTER_FLAG_SOFTWARE)) {
            r = create_device(adapter, D3D_FEATURE_LEVEL_12_0, __uuidof(ID3D12Device10),
                              reinterpret_cast<void**>(&d->device));
        }
        adapter->Release();
        if (d->device) {
            D3D12_FEATURE_DATA_D3D12_OPTIONS12 options = {};
            r = d->device->CheckFeatureSupport(D3D12_FEATURE_D3D12_OPTIONS12, &options, sizeof options);
            if (FAILED(r) || !options.EnhancedBarriersSupported) {
                release(d->device);
            } else {
                WideCharToMultiByte(CP_UTF8, 0, desc.Description, -1, d->name, sizeof d->name, nullptr, nullptr);
            }
        }
        if (index && !d->device)
            return lrhi_error("Direct3D 12: requested adapter %u requires enabled software or enhanced barriers", index);
        if (!hardware && !d->device) {
            return lrhi_error("Direct3D 12: WARP does not support enhanced barriers on this system");
        }
    }

    if (validation) {
        r = d->device->QueryInterface(__uuidof(ID3D12InfoQueue), reinterpret_cast<void**>(&d->messages));
        if (FAILED(r)) {
            return failed("QueryInterface(ID3D12InfoQueue)", r);
        }
    }

    D3D12_COMMAND_QUEUE_DESC queue = {};
    queue.Type = D3D12_COMMAND_LIST_TYPE_DIRECT;
    r = d->device->CreateCommandQueue(&queue, __uuidof(ID3D12CommandQueue), reinterpret_cast<void**>(&d->queue));
    if (FAILED(r)) {
        return failed("CreateCommandQueue", r);
    }
    for (auto& worker : d->workers) {
        r = d->device->CreateCommandQueue(&queue, __uuidof(ID3D12CommandQueue), reinterpret_cast<void**>(&worker));
        if (FAILED(r)) return failed("CreateCommandQueue", r);
    }
    r = d->device->CreateFence(0, D3D12_FENCE_FLAG_NONE, __uuidof(ID3D12Fence), reinterpret_cast<void**>(&d->fence));
    if (FAILED(r)) {
        return failed("CreateFence", r);
    }
    d->event = CreateEventW(nullptr, FALSE, FALSE, nullptr);
    if (!d->event) {
        return failed("CreateEvent", HRESULT_FROM_WIN32(GetLastError()));
    }
    const D3D12_INDIRECT_ARGUMENT_TYPE kinds[] = {D3D12_INDIRECT_ARGUMENT_TYPE_DRAW,
        D3D12_INDIRECT_ARGUMENT_TYPE_DRAW_INDEXED, D3D12_INDIRECT_ARGUMENT_TYPE_DISPATCH};
    const UINT strides[] = {sizeof(D3D12_DRAW_ARGUMENTS), sizeof(D3D12_DRAW_INDEXED_ARGUMENTS),
                            sizeof(D3D12_DISPATCH_ARGUMENTS)};
    for (UINT i = 0; i < 3; ++i) {
        D3D12_INDIRECT_ARGUMENT_DESC arg = {};
        arg.Type = kinds[i];
        D3D12_COMMAND_SIGNATURE_DESC desc = {strides[i], 1, &arg, 0};
        r = d->device->CreateCommandSignature(&desc, nullptr, __uuidof(ID3D12CommandSignature),
                                               reinterpret_cast<void**>(&d->indirect[i]));
        if (FAILED(r)) return failed("CreateCommandSignature", r);
    }
    D3D12_DESCRIPTOR_HEAP_DESC targets = {};
    targets.Type = D3D12_DESCRIPTOR_HEAP_TYPE_RTV;
    targets.NumDescriptors = LRHI_MAX_TARGETS;
    r = d->device->CreateDescriptorHeap(&targets, __uuidof(ID3D12DescriptorHeap),
                                        reinterpret_cast<void**>(&d->targets));
    if (FAILED(r)) {
        return failed("CreateDescriptorHeap", r);
    }
    targets.Type = D3D12_DESCRIPTOR_HEAP_TYPE_DSV;
    targets.NumDescriptors = 1;
    r = d->device->CreateDescriptorHeap(&targets, __uuidof(ID3D12DescriptorHeap),
                                        reinterpret_cast<void**>(&d->depthTarget));
    if (FAILED(r)) return failed("CreateDescriptorHeap(depth)", r);
    D3D12_DESCRIPTOR_HEAP_DESC samplers = {};
    samplers.Type = D3D12_DESCRIPTOR_HEAP_TYPE_SAMPLER;
    samplers.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;
    samplers.NumDescriptors = LRHI_SAMPLERS;
    r = d->device->CreateDescriptorHeap(&samplers, __uuidof(ID3D12DescriptorHeap),
                                        reinterpret_cast<void**>(&d->samplers));
    if (FAILED(r)) return failed("CreateDescriptorHeap(samplers)", r);
    D3D12_CPU_DESCRIPTOR_HANDLE cpu;
#ifdef __MINGW32__
    d->samplers->GetCPUDescriptorHandleForHeapStart(&cpu);
#else
    cpu = d->samplers->GetCPUDescriptorHandleForHeapStart();
#endif
    for (UINT index = 0; index < LRHI_SAMPLERS; ++index) {
        const lrhi_sampler s = lrhi_sampler_at(index);
        const D3D12_TEXTURE_ADDRESS_MODE address[] = {D3D12_TEXTURE_ADDRESS_MODE_CLAMP,
            D3D12_TEXTURE_ADDRESS_MODE_WRAP, D3D12_TEXTURE_ADDRESS_MODE_MIRROR};
        const UINT key = s.filter;
        const UINT filter = s.anisotropy > 1 ? UINT(D3D12_FILTER_ANISOTROPIC) :
            ((key & 1) << 4) | ((key & 2) << 1) | ((key & 4) >> 2);
        D3D12_SAMPLER_DESC sampler = {};
        sampler.Filter = static_cast<D3D12_FILTER>(filter | (s.compare ? 0x80 : 0));
        sampler.AddressU = address[s.u];
        sampler.AddressV = address[s.v];
        sampler.AddressW = D3D12_TEXTURE_ADDRESS_MODE_CLAMP;
        sampler.ComparisonFunc = s.compare ? static_cast<D3D12_COMPARISON_FUNC>(s.compare) : D3D12_COMPARISON_FUNC_NEVER;
        sampler.MaxAnisotropy = s.anisotropy;
        sampler.MaxLOD = D3D12_FLOAT32_MAX;
        d->device->CreateSampler(&sampler, cpu);
        cpu.ptr += d->device->GetDescriptorHandleIncrementSize(D3D12_DESCRIPTOR_HEAP_TYPE_SAMPLER);
    }
    for (Frame& f : d->frames) {
        r = d->device->CreateCommandAllocator(D3D12_COMMAND_LIST_TYPE_DIRECT, __uuidof(ID3D12CommandAllocator),
                                              reinterpret_cast<void**>(&f.allocator));
        if (FAILED(r)) {
            return failed("CreateCommandAllocator", r);
        }
    }
    r = d->device->CreateCommandList1(0, D3D12_COMMAND_LIST_TYPE_DIRECT, D3D12_COMMAND_LIST_FLAG_NONE,
                                      __uuidof(ID3D12GraphicsCommandList7), reinterpret_cast<void**>(&d->commands));
    if (FAILED(r)) return failed("CreateCommandList1", r);
    D3D12_FEATURE_DATA_D3D12_OPTIONS16 opts = {};
    if (SUCCEEDED(d->device->CheckFeatureSupport(D3D12_FEATURE_D3D12_OPTIONS16, &opts, sizeof opts)) &&
        opts.DynamicDepthBiasSupported)
        d->commands->QueryInterface(__uuidof(ID3D12GraphicsCommandList9), reinterpret_cast<void**>(&d->biasCommands));
    return nullptr;
}

D3D12_RESOURCE_DESC1 buffer_desc(uint64_t size) {
    D3D12_RESOURCE_DESC1 desc = {};
    desc.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER;
    desc.Width = size;
    desc.Height = 1;
    desc.DepthOrArraySize = 1;
    desc.MipLevels = 1;
    desc.SampleDesc.Count = 1;
    desc.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    return desc;
}

// Returns an error, or null.
lean_obj_res create_root(Device* d, const lrhi_bindings& bindings, ID3D12RootSignature** root, bool inputLayout = false) {
    // Buffers use root descriptors. Each texture array uses one table in the frame heap.
    D3D12_DESCRIPTOR_RANGE ranges[LRHI_MAX_BINDINGS] = {};
    D3D12_ROOT_PARAMETER parameters[LRHI_MAX_BINDINGS] = {};
    UINT parameterCount = 0;
    for (uint32_t i = 0; i < bindings.count; ++i) {
        const lrhi_binding& b = bindings.at[i];
        if (b.array_index) {
            ++ranges[parameterCount - 1].NumDescriptors;
            continue;
        }
        const UINT rootIndex = parameterCount++;
        if (b.kind == LRHI_BINDING_PUSH) {
            parameters[rootIndex].ParameterType = D3D12_ROOT_PARAMETER_TYPE_32BIT_CONSTANTS;
            parameters[rootIndex].Constants = {UINT(b.slot), UINT(b.space), UINT(b.size / 4)};
            continue;
        }
        if (b.kind == LRHI_BINDING_SAMPLED_IMAGE || b.kind == LRHI_BINDING_STORAGE_IMAGE || b.kind == LRHI_BINDING_SAMPLER) {
            ranges[rootIndex].RangeType = b.kind == LRHI_BINDING_STORAGE_IMAGE ? D3D12_DESCRIPTOR_RANGE_TYPE_UAV
                                                                       : D3D12_DESCRIPTOR_RANGE_TYPE_SRV;
            if (b.kind == LRHI_BINDING_SAMPLER) ranges[rootIndex].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_SAMPLER;
            ranges[rootIndex].NumDescriptors = 1;
            ranges[rootIndex].BaseShaderRegister = static_cast<UINT>(b.slot);
            ranges[rootIndex].RegisterSpace = static_cast<UINT>(b.space);
            parameters[rootIndex].ParameterType = D3D12_ROOT_PARAMETER_TYPE_DESCRIPTOR_TABLE;
            parameters[rootIndex].DescriptorTable = {1, &ranges[rootIndex]};
            continue;
        }
        parameters[rootIndex].ParameterType = b.kind == LRHI_BINDING_UNIFORM ? D3D12_ROOT_PARAMETER_TYPE_CBV
                                      : b.kind == LRHI_BINDING_READ  ? D3D12_ROOT_PARAMETER_TYPE_SRV
                                                                     : D3D12_ROOT_PARAMETER_TYPE_UAV;
        parameters[rootIndex].Descriptor.ShaderRegister = static_cast<UINT>(b.slot);
        parameters[rootIndex].Descriptor.RegisterSpace = static_cast<UINT>(b.space);
        parameters[rootIndex].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL;
    }
    D3D12_ROOT_SIGNATURE_DESC desc = {};
    if (inputLayout) desc.Flags = D3D12_ROOT_SIGNATURE_FLAG_ALLOW_INPUT_ASSEMBLER_INPUT_LAYOUT;
    desc.NumParameters = parameterCount;
    desc.pParameters = parameters;
    ID3DBlob* blob = nullptr;
    ID3DBlob* message = nullptr;
    HRESULT r = d->serialize_root(&desc, D3D_ROOT_SIGNATURE_VERSION_1, &blob, &message);
    if (FAILED(r)) {
        lean_obj_res error = message ? lrhi_error("Direct3D 12: D3D12SerializeRootSignature failed: %s",
                                                  static_cast<const char*>(message->GetBufferPointer()))
                                     : failed("D3D12SerializeRootSignature", r);
        release(message);
        return error;
    }
    r = d->device->CreateRootSignature(0, blob->GetBufferPointer(), blob->GetBufferSize(),
                                       __uuidof(ID3D12RootSignature), reinterpret_cast<void**>(root));
    release(blob);
    release(message);
    return FAILED(r) ? failed("CreateRootSignature", r) : nullptr;
}

lean_obj_res publish(const lrhi_bindings& bindings, ID3D12RootSignature* root, ID3D12PipelineState* state,
                     bool graphics, D3D_PRIMITIVE_TOPOLOGY primitive = D3D_PRIMITIVE_TOPOLOGY_UNDEFINED) {
    Pipeline* p = static_cast<Pipeline*>(malloc(sizeof(Pipeline)));
    if (!p) {
        lean_internal_panic_out_of_memory();
    }
    *p = {bindings, root, state, graphics, primitive};
    return lrhi_ok_u64(reinterpret_cast<uintptr_t>(p));
}

lean_obj_res bind(Device* d, const Pipeline* p, b_lean_obj_arg buffers) {
    auto* commands = d->commands;
    Frame& frame = d->frames[d->frame];
    if (!frame.imageCount) {
        if (!frame.images) {
            D3D12_DESCRIPTOR_HEAP_DESC desc = {};
            desc.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV;
            desc.NumDescriptors = imageCapacity;
            desc.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;
            HRESULT r = d->device->CreateDescriptorHeap(&desc, __uuidof(ID3D12DescriptorHeap),
                                                         reinterpret_cast<void**>(&frame.images));
            if (FAILED(r)) return failed("CreateDescriptorHeap", r);
        }
        ID3D12DescriptorHeap* heaps[] = {frame.images, d->samplers};
        commands->SetDescriptorHeaps(2, heaps);
    }
    commands->SetPipelineState(p->state);
    if (p->graphics) {
        commands->SetGraphicsRootSignature(p->root);
    } else {
        commands->SetComputeRootSignature(p->root);
    }
    UINT parameterCount = 0;
    for (uint32_t i = 0; i < p->bindings.count; ++i) {
        const bool continuation = p->bindings.at[i].array_index != 0;
        const UINT rootIndex = continuation ? parameterCount - 1 : parameterCount++;
        const auto ref = static_cast<uintptr_t>(lrhi_ref_at(buffers, 3 * i));
        const uint64_t kind = p->bindings.at[i].kind;
        if (kind == LRHI_BINDING_SAMPLER) {
            if (ref >= LRHI_SAMPLERS) return lrhi_error("Direct3D 12: invalid sampler");
            D3D12_GPU_DESCRIPTOR_HANDLE gpu;
#ifdef __MINGW32__
            d->samplers->GetGPUDescriptorHandleForHeapStart(&gpu);
#else
            gpu = d->samplers->GetGPUDescriptorHandleForHeapStart();
#endif
            gpu.ptr += ref * d->device->GetDescriptorHandleIncrementSize(D3D12_DESCRIPTOR_HEAP_TYPE_SAMPLER);
            if (p->graphics) commands->SetGraphicsRootDescriptorTable(rootIndex, gpu);
            else commands->SetComputeRootDescriptorTable(rootIndex, gpu);
            continue;
        }
        if (kind == LRHI_BINDING_PUSH) {
            uint32_t words[32];
            const auto size = p->bindings.at[i].size;
            if (!lrhi_push_words(buffers, p->bindings.count, size, words)) return lrhi_error("Invalid inline data");
            if (p->graphics) commands->SetGraphicsRoot32BitConstants(rootIndex, UINT(size / 4), words, 0);
            else commands->SetComputeRoot32BitConstants(rootIndex, UINT(size / 4), words, 0);
            continue;
        }
        if (kind == LRHI_BINDING_SAMPLED_IMAGE || kind == LRHI_BINDING_STORAGE_IMAGE) {
            if (frame.imageCount == imageCapacity) return lrhi_error("Direct3D 12: frame texture heap exhausted");
            D3D12_CPU_DESCRIPTOR_HANDLE cpu;
            D3D12_GPU_DESCRIPTOR_HANDLE gpu;
            auto* resource = reinterpret_cast<ID3D12Resource*>(ref);
            D3D12_RESOURCE_DESC desc;
#ifdef __MINGW32__
            frame.images->GetCPUDescriptorHandleForHeapStart(&cpu);
            frame.images->GetGPUDescriptorHandleForHeapStart(&gpu);
            resource->GetDesc(&desc);
#else
            cpu = frame.images->GetCPUDescriptorHandleForHeapStart();
            gpu = frame.images->GetGPUDescriptorHandleForHeapStart();
            desc = resource->GetDesc();
#endif
            const UINT stride = d->device->GetDescriptorHandleIncrementSize(D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV);
            const UINT offset = frame.imageCount++ * stride;
            cpu.ptr += offset;
            gpu.ptr += offset;
            const uint64_t range = lrhi_ref_at(buffers, 3 * i + 1);
            const UINT mip = lrhi_view_mip(range);
            const UINT layer = static_cast<UINT>(lrhi_ref_at(buffers, 3 * i + 2));
            const UINT chain = static_cast<UINT>(lrhi_ref_at(buffers, 3 * i + 2) >> 32);
            const UINT levels = chain ? chain : 1;
            if (kind == LRHI_BINDING_STORAGE_IMAGE) {
                D3D12_UNORDERED_ACCESS_VIEW_DESC view = {};
                view.Format = desc.Format;
                if (desc.DepthOrArraySize > 1) {
                    view.ViewDimension = D3D12_UAV_DIMENSION_TEXTURE2DARRAY;
                    view.Texture2DArray = {mip, layer, 1, 0};
                } else {
                    view.ViewDimension = D3D12_UAV_DIMENSION_TEXTURE2D;
                    view.Texture2D.MipSlice = mip;
                }
                d->device->CreateUnorderedAccessView(resource, nullptr, &view, cpu);
            } else {
                D3D12_SHADER_RESOURCE_VIEW_DESC view = {};
                view.Format = lrhi_view_format(range) ? static_cast<DXGI_FORMAT>(lrhi_view_format(range)) :
                    desc.Format == DXGI_FORMAT_R32_TYPELESS ? DXGI_FORMAT_R32_FLOAT : desc.Format;
                view.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING;
                const UINT shape = range >> 56, slices = (range >> 32) & 0xffffff;
                if (shape == 3) {
                    view.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE3D;
                    view.Texture3D = {mip, levels, 0};
                } else if (shape == 2) {
                    view.ViewDimension = D3D12_SRV_DIMENSION_TEXTURECUBE;
                    view.TextureCube = {mip, levels, 0};
                } else if (shape == 1 || desc.DepthOrArraySize > 1) {
                    view.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2DARRAY;
                    view.Texture2DArray = {mip, levels, layer, slices ? slices : 1, 0, 0};
                } else {
                    view.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
                    view.Texture2D = {mip, levels, 0, 0};
                }
                d->device->CreateShaderResourceView(resource, &view, cpu);
            }
            if (continuation) continue;
            if (p->graphics) commands->SetGraphicsRootDescriptorTable(rootIndex, gpu);
            else commands->SetComputeRootDescriptorTable(rootIndex, gpu);
            continue;
        }
        const Buffer* buffer = reinterpret_cast<const Buffer*>(ref);
        const D3D12_GPU_VIRTUAL_ADDRESS address =
            buffer->resource->GetGPUVirtualAddress() + lrhi_ref_at(buffers, 3 * i + 1);
        if (p->graphics) {
            // Graphics shaders only read their buffers.
            if (kind == LRHI_BINDING_UNIFORM) {
                commands->SetGraphicsRootConstantBufferView(rootIndex, address);
            } else {
                commands->SetGraphicsRootShaderResourceView(rootIndex, address);
            }
        } else if (kind == LRHI_BINDING_UNIFORM) {
            commands->SetComputeRootConstantBufferView(rootIndex, address);
        } else if (kind == LRHI_BINDING_READ) {
            commands->SetComputeRootShaderResourceView(rootIndex, address);
        } else {
            commands->SetComputeRootUnorderedAccessView(rootIndex, address);
        }
    }
    return nullptr;
}

} // namespace

LRHI_API lean_obj_res lrhi_d3d12_enumerate(void) {
    const HMODULE dxgi = LoadLibraryA("dxgi.dll");
    if (!dxgi) return lrhi_error("Direct3D 12: dxgi.dll is missing");
    using CreateFactory = HRESULT(WINAPI*)(UINT, REFIID, void**);
    auto createFactory = reinterpret_cast<CreateFactory>(reinterpret_cast<void*>(GetProcAddress(dxgi, "CreateDXGIFactory2")));
    IDXGIFactory6* factory = nullptr;
    HRESULT r = createFactory ? createFactory(0, __uuidof(IDXGIFactory6), reinterpret_cast<void**>(&factory)) : E_FAIL;
    if (FAILED(r)) {
        FreeLibrary(dxgi);
        return failed("CreateDXGIFactory2", r);
    }
    lean_object* names = lean_mk_empty_array();
    for (UINT i = 0;; ++i) {
        IDXGIAdapter1* adapter = nullptr;
        r = factory->EnumAdapterByGpuPreference(i, DXGI_GPU_PREFERENCE_HIGH_PERFORMANCE,
                                               __uuidof(IDXGIAdapter1), reinterpret_cast<void**>(&adapter));
        if (FAILED(r)) break;
        DXGI_ADAPTER_DESC1 desc = {};
        adapter->GetDesc1(&desc);
        adapter->Release();
        char name[512] = {};
        WideCharToMultiByte(CP_UTF8, 0, desc.Description, -1, name, sizeof name, nullptr, nullptr);
        names = lean_array_push(names, lean_mk_string(name));
    }
    factory->Release();
    FreeLibrary(dxgi);
    if (r != DXGI_ERROR_NOT_FOUND) {
        lean_dec(names);
        return failed("EnumAdapterByGpuPreference", r);
    }
    return lean_io_result_mk_ok(names);
}

LRHI_API lean_obj_res lrhi_d3d12_capabilities(b_lean_obj_arg device) {
    D3D12_FEATURE_DATA_D3D12_OPTIONS6 options = {};
    uint32_t mask = 16384 | (16u << 16) | (3u << 24);
    if (SUCCEEDED(get(device)->device->CheckFeatureSupport(D3D12_FEATURE_D3D12_OPTIONS6, &options, sizeof options))) {
        mask |= uint32_t(options.VariableShadingRateTier) << 26;
        mask |= (options.ShadingRateImageTileSize / 8u) << 28;
        if (options.AdditionalShadingRatesSupported) mask |= 1u << 31;
    }
    return lrhi_ok_u32(mask);
}

static bool supportsColorViews(ID3D12Device* gpu, uint32_t format) {
    DXGI_FORMAT linear, srgb;
    if (format == DXGI_FORMAT_R8G8B8A8_UNORM || format == DXGI_FORMAT_R8G8B8A8_UNORM_SRGB) {
        linear = DXGI_FORMAT_R8G8B8A8_UNORM;
        srgb = DXGI_FORMAT_R8G8B8A8_UNORM_SRGB;
    } else if (format == DXGI_FORMAT_B8G8R8A8_UNORM || format == DXGI_FORMAT_B8G8R8A8_UNORM_SRGB) {
        linear = DXGI_FORMAT_B8G8R8A8_UNORM;
        srgb = DXGI_FORMAT_B8G8R8A8_UNORM_SRGB;
    } else return false;
    const DXGI_FORMAT pair[] = {linear, srgb};
    const UINT required = D3D12_FORMAT_SUPPORT1_RENDER_TARGET | D3D12_FORMAT_SUPPORT1_SHADER_SAMPLE;
    for (const auto fmt : pair) {
        D3D12_FEATURE_DATA_FORMAT_SUPPORT f = {};
        f.Format = fmt;
        if (FAILED(gpu->CheckFeatureSupport(D3D12_FEATURE_FORMAT_SUPPORT, &f, sizeof f)) ||
            (f.Support1 & required) != required) return false;
    }
    return true;
}

LRHI_API lean_obj_res lrhi_d3d12_format_properties(b_lean_obj_arg device, uint32_t fmt) {
    auto* gpu = get(device)->device;
    D3D12_FEATURE_DATA_FORMAT_SUPPORT f = {};
    f.Format = static_cast<DXGI_FORMAT>(fmt);
    if (FAILED(gpu->CheckFeatureSupport(D3D12_FEATURE_FORMAT_SUPPORT, &f, sizeof f)) ||
        !(f.Support1 & D3D12_FORMAT_SUPPORT1_TEXTURE2D)) return lrhi_ok_u32(0);
    uint32_t mask = (f.Support1 & D3D12_FORMAT_SUPPORT1_SHADER_LOAD) ? 16 : 0;
    if (fmt == DXGI_FORMAT_D32_FLOAT) {
        D3D12_FEATURE_DATA_FORMAT_SUPPORT srv = {};
        srv.Format = DXGI_FORMAT_R32_FLOAT;
        mask = SUCCEEDED(gpu->CheckFeatureSupport(D3D12_FEATURE_FORMAT_SUPPORT, &srv, sizeof srv)) &&
               (srv.Support1 & D3D12_FORMAT_SUPPORT1_SHADER_LOAD) ? 16 : 0;
    }
    if (supportsColorViews(gpu, fmt)) mask |= LRHI_FORMAT_VIEWS;
    if (f.Support2 & D3D12_FORMAT_SUPPORT2_UAV_TYPED_STORE) mask |= 32;
    if (f.Support1 & (D3D12_FORMAT_SUPPORT1_RENDER_TARGET | D3D12_FORMAT_SUPPORT1_DEPTH_STENCIL)) {
        for (UINT n = 1; n <= 8; n *= 2) {
            D3D12_FEATURE_DATA_MULTISAMPLE_QUALITY_LEVELS q = {};
            q.Format = f.Format;
            q.SampleCount = n;
            if (SUCCEEDED(gpu->CheckFeatureSupport(D3D12_FEATURE_MULTISAMPLE_QUALITY_LEVELS, &q, sizeof q)) &&
                q.NumQualityLevels) mask |= n;
        }
    }
    return lrhi_ok_u32(mask);
}

LRHI_API lean_obj_res lrhi_d3d12_open(uint8_t validation, uint8_t software_mode, uint32_t index) {
    Device* d = static_cast<Device*>(calloc(1, sizeof(Device)));
    if (!d) {
        lean_internal_panic_out_of_memory();
    }
    if (lean_obj_res error = create(d, validation, software_mode, index)) {
        finalize(d);
        return error;
    }
    if (!device_class) {
        device_class = lean_register_external_class(finalize, lrhi_no_children);
    }
    return lean_io_result_mk_ok(lean_alloc_external(device_class, d));
}

static ID3D12Resource* allocation(uint64_t n, bool texture) {
    return texture ? reinterpret_cast<ID3D12Resource*>(n) : reinterpret_cast<Buffer*>(n)->resource;
}

LRHI_API lean_obj_res lrhi_d3d12_memory_info(b_lean_obj_arg device, uint64_t n, uint32_t field) {
    Device* d = get(device);
    if (field >= 2) {
#ifdef __MINGW32__
        D3D12_RESOURCE_DESC desc;
        D3D12_RESOURCE_ALLOCATION_INFO info;
        allocation(n, field == 3)->GetDesc(&desc);
        d->device->GetResourceAllocationInfo(&info, 0, 1, &desc);
        return lrhi_ok_u64(info.SizeInBytes);
#else
        auto desc = allocation(n, field == 3)->GetDesc();
        return lrhi_ok_u64(d->device->GetResourceAllocationInfo(0, 1, &desc).SizeInBytes);
#endif
    }
    LUID luid;
#ifdef __MINGW32__
    d->device->GetAdapterLuid(&luid);
#else
    luid = d->device->GetAdapterLuid();
#endif
    IDXGIAdapter3* adapter = nullptr;
    HRESULT hr = d->factory->EnumAdapterByLuid(luid, __uuidof(IDXGIAdapter3),
                                               reinterpret_cast<void**>(&adapter));
    if (FAILED(hr)) return failed("EnumAdapterByLuid", hr);
    DXGI_QUERY_VIDEO_MEMORY_INFO info = {};
    hr = adapter->QueryVideoMemoryInfo(0, DXGI_MEMORY_SEGMENT_GROUP_LOCAL, &info);
    adapter->Release();
    if (FAILED(hr)) return failed("QueryVideoMemoryInfo", hr);
    return lrhi_ok_u64(field == 0 ? info.Budget : info.CurrentUsage);
}

LRHI_API lean_obj_res lrhi_d3d12_set_resident(b_lean_obj_arg device, uint64_t n, uint8_t texture, uint8_t resident) {
    auto* gpu = get(device)->device;
    ID3D12Pageable* object = allocation(n, texture);
    HRESULT hr = resident ? gpu->MakeResident(1, &object) : gpu->Evict(1, &object);
    if (FAILED(hr)) return failed(resident ? "MakeResident" : "Evict", hr);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_adapter_name(b_lean_obj_arg device) {
    return lean_io_result_mk_ok(lean_mk_string(get(device)->name));
}

LRHI_API lean_obj_res lrhi_d3d12_debug_label(b_lean_obj_arg device, uint32_t kind, b_lean_obj_arg label) {
    auto* commands = get(device)->commands;
    const char* name = lean_string_cstr(label);
    const UINT size = static_cast<UINT>(strlen(name) + 1);
    if (kind == 0) commands->BeginEvent(1, name, size);
    else if (kind == 1) commands->EndEvent();
    else commands->SetMarker(1, name, size);
    return lrhi_ok();
}

// A dropped entry or a failed read must never be reported as a verified zero.
static uint32_t read_messages(Device* d, uint64_t counts[3], uint32_t severity, lean_object** result) {
    auto* queue = d->messages;
    if (!queue) return LRHI_VALIDATION_OFF;
    uint32_t status = LRHI_VALIDATION_SUPPORTED;
    const UINT64 count = queue->GetNumStoredMessagesAllowedByRetrievalFilter();
    for (UINT64 i = 0; i < count; ++i) {
        SIZE_T size = 0;
        if (FAILED(queue->GetMessage(i, nullptr, &size)) || !size) {
            status = LRHI_VALIDATION_INCOMPLETE;
            continue;
        }
        auto* message = static_cast<D3D12_MESSAGE*>(malloc(size));
        if (message && SUCCEEDED(queue->GetMessage(i, message, &size))) {
            const uint32_t level = message->Severity <= D3D12_MESSAGE_SEVERITY_ERROR ? 2 :
                                   message->Severity == D3D12_MESSAGE_SEVERITY_WARNING ? 1 : 0;
            ++counts[level];
            if (result && level == severity) *result = lean_array_push(*result, lean_mk_string(message->pDescription));
        } else {
            status = LRHI_VALIDATION_INCOMPLETE;
        }
        free(message);
    }
    if (queue->GetNumMessagesDiscardedByMessageCountLimit()) status = LRHI_VALIDATION_INCOMPLETE;
    return status;
}

LRHI_API lean_obj_res lrhi_d3d12_diagnostics(b_lean_obj_arg device, uint32_t severity) {
    lean_object* result = lean_mk_empty_array();
    uint64_t counts[3] = {};
    read_messages(get(device), counts, severity, &result);
    return lean_io_result_mk_ok(result);
}

LRHI_API lean_obj_res lrhi_d3d12_validation_report(b_lean_obj_arg device) {
    uint64_t counts[3] = {};
    const uint32_t status = read_messages(get(device), counts, 0, nullptr);
    return lrhi_ok_validation(status, counts, 0);
}

LRHI_API lean_obj_res lrhi_d3d12_close(b_lean_obj_arg device) {
    shutdown(get(device));
    return lrhi_ok();
}

enum : uint64_t { HOLDS_BUFFERS, HOLDS_TEXTURES, HOLDS_TARGETS, HOLDS_COUNT };

lean_obj_res ok_needs(Device* d, const D3D12_RESOURCE_DESC1& desc, D3D12_HEAP_TYPE type, uint64_t holds) {
    D3D12_RESOURCE_ALLOCATION_INFO needs = {};
#ifdef __MINGW32__
    d->device->GetResourceAllocationInfo2(&needs, 0, 1, &desc, nullptr);
#else
    needs = d->device->GetResourceAllocationInfo2(0, 1, &desc, nullptr);
#endif
    if (needs.SizeInBytes == UINT64_MAX) {
        return lrhi_error("Direct3D 12: the adapter does not take a resource like this");
    }
    return lrhi_ok_needs(needs.SizeInBytes, needs.Alignment, type * HOLDS_COUNT + holds, false);
}
LRHI_API lean_obj_res lrhi_d3d12_create_heap(b_lean_obj_arg device, uint64_t pool, uint64_t size) {
    static const D3D12_HEAP_FLAGS holds[HOLDS_COUNT] = {
        D3D12_HEAP_FLAG_ALLOW_ONLY_BUFFERS,
        D3D12_HEAP_FLAG_ALLOW_ONLY_NON_RT_DS_TEXTURES,
        D3D12_HEAP_FLAG_ALLOW_ONLY_RT_DS_TEXTURES,
    };
    D3D12_HEAP_DESC desc = {};
    desc.SizeInBytes = size;
    desc.Properties.Type = static_cast<D3D12_HEAP_TYPE>(pool / HOLDS_COUNT);
    desc.Flags = holds[pool % HOLDS_COUNT];
    ID3D12Heap* heap = nullptr;
    const HRESULT r = get(device)->device->CreateHeap(&desc, __uuidof(ID3D12Heap), reinterpret_cast<void**>(&heap));
    return FAILED(r) ? failed("CreateHeap", r) : lrhi_ok_u64(reinterpret_cast<uintptr_t>(heap));
}

LRHI_API lean_obj_res lrhi_d3d12_destroy_heap(b_lean_obj_arg, uint64_t heap) {
    reinterpret_cast<ID3D12Heap*>(static_cast<uintptr_t>(heap))->Release();
    return lrhi_ok();
}

static lean_obj_res d3d12_allocate_buffer(b_lean_obj_arg device, uint64_t size, uint32_t kind, uint64_t placement, uint64_t offset, bool query) {
    Device* d = get(device);
    Buffer* b = static_cast<Buffer*>(calloc(1, sizeof(Buffer)));
    if (!b) {
        lean_internal_panic_out_of_memory();
    }
    D3D12_HEAP_PROPERTIES heap = {};
    heap.Type = kind == LRHI_MEMORY_GPU      ? D3D12_HEAP_TYPE_DEFAULT
                : kind == LRHI_MEMORY_UPLOAD ? D3D12_HEAP_TYPE_UPLOAD
                                             : D3D12_HEAP_TYPE_READBACK;
    D3D12_RESOURCE_DESC1 desc = buffer_desc(size);
    if (kind == LRHI_MEMORY_GPU) {
        desc.Flags = D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS;
    }
    if (query) { free(b); return ok_needs(d, desc, heap.Type, HOLDS_BUFFERS); }
    HRESULT r = placement ?
        d->device->CreatePlacedResource2(reinterpret_cast<ID3D12Heap*>(static_cast<uintptr_t>(placement)), offset,
                                          &desc, D3D12_BARRIER_LAYOUT_UNDEFINED, nullptr, 0, nullptr,
                                          __uuidof(ID3D12Resource), reinterpret_cast<void**>(&b->resource)) :
        d->device->CreateCommittedResource3(&heap, D3D12_HEAP_FLAG_NONE, &desc, D3D12_BARRIER_LAYOUT_UNDEFINED,
                                                    nullptr, nullptr, 0, nullptr, __uuidof(ID3D12Resource),
                                                    reinterpret_cast<void**>(&b->resource));
    if (FAILED(r)) {
        free(b);
        return failed(placement ? "CreatePlacedResource2" : "CreateCommittedResource3", r);
    }
    b->readback = kind == LRHI_MEMORY_READBACK;
    if (kind != LRHI_MEMORY_GPU) {
        const D3D12_RANGE nothing = {0, 0};
        r = b->resource->Map(0, kind == LRHI_MEMORY_UPLOAD ? &nothing : nullptr, reinterpret_cast<void**>(&b->mapped));
        if (FAILED(r)) {
            b->resource->Release();
            free(b);
            return failed("Map", r);
        }
    }
    return lrhi_ok_u64(reinterpret_cast<uintptr_t>(b));
}

LRHI_API lean_obj_res lrhi_d3d12_buffer_needs(b_lean_obj_arg device, uint64_t size, uint32_t kind) {
    return d3d12_allocate_buffer(device, size, kind, 0, 0, true);
}

LRHI_API lean_obj_res lrhi_d3d12_create_buffer(b_lean_obj_arg device, uint64_t size, uint32_t kind, uint64_t heap, uint64_t offset) {
    return d3d12_allocate_buffer(device, size, kind, heap, offset, false);
}

LRHI_API lean_obj_res lrhi_d3d12_destroy_buffer(b_lean_obj_arg, uint64_t buffer) {
    Buffer* b = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(buffer));
    b->resource->Release(); // Also unmaps it.
    free(b);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_write_buffer(b_lean_obj_arg, uint64_t buffer, uint64_t offset, b_lean_obj_arg data) {
    memcpy(reinterpret_cast<Buffer*>(static_cast<uintptr_t>(buffer))->mapped + offset, lean_sarray_cptr(data),
           lean_sarray_size(data));
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_read_buffer(b_lean_obj_arg, uint64_t buffer, uint64_t offset, uint64_t size) {
    return lrhi_ok_bytes(reinterpret_cast<Buffer*>(static_cast<uintptr_t>(buffer))->mapped + offset, size);
}

static lean_obj_res d3d12_allocate_texture(b_lean_obj_arg device, uint32_t format, uint32_t width,
                                                uint32_t height, uint32_t mips, uint32_t layers,
                                                uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format, uint64_t placement, uint64_t offset, bool query,
                                                const D3D12_CLEAR_VALUE* optimized = nullptr) {
    Device* d = get(device);
    D3D12_HEAP_PROPERTIES heap = {};
    heap.Type = D3D12_HEAP_TYPE_DEFAULT;
    D3D12_RESOURCE_DESC1 desc = {};
    desc.Dimension = volume > 1 ? D3D12_RESOURCE_DIMENSION_TEXTURE3D : D3D12_RESOURCE_DIMENSION_TEXTURE2D;
    desc.Width = width;
    desc.Height = height;
    desc.DepthOrArraySize = static_cast<UINT16>(volume > 1 ? volume : layers);
    desc.MipLevels = static_cast<UINT16>(mips);
    desc.Format = static_cast<DXGI_FORMAT>(format);
    if (view_format) {
        desc.Format = format == DXGI_FORMAT_R8G8B8A8_UNORM || format == DXGI_FORMAT_R8G8B8A8_UNORM_SRGB ?
            DXGI_FORMAT_R8G8B8A8_TYPELESS : DXGI_FORMAT_B8G8R8A8_TYPELESS;
    }
    desc.SampleDesc.Count = samples;
    desc.Layout = D3D12_TEXTURE_LAYOUT_UNKNOWN;
    desc.Flags = render_target ? D3D12_RESOURCE_FLAG_ALLOW_RENDER_TARGET : D3D12_RESOURCE_FLAG_NONE;
    if (format == DXGI_FORMAT_D32_FLOAT || format == DXGI_FORMAT_D32_FLOAT_S8X24_UINT) desc.Flags = D3D12_RESOURCE_FLAG_ALLOW_DEPTH_STENCIL;
    // Use a typed DSV for writes and a scalar SRV for reads of the same depth allocation.
    if (format == DXGI_FORMAT_D32_FLOAT && samples == 1) desc.Format = DXGI_FORMAT_R32_TYPELESS;
    if (storage) desc.Flags |= D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS;
    if (query) return ok_needs(d, desc, heap.Type, render_target ? HOLDS_TARGETS : HOLDS_TEXTURES);
    ID3D12Resource* texture = nullptr;
    const HRESULT r = placement ?
        d->device->CreatePlacedResource2(reinterpret_cast<ID3D12Heap*>(static_cast<uintptr_t>(placement)), offset,
                                          &desc, D3D12_BARRIER_LAYOUT_UNDEFINED, optimized, 0, nullptr,
                                          __uuidof(ID3D12Resource), reinterpret_cast<void**>(&texture)) :
        d->device->CreateCommittedResource3(&heap, D3D12_HEAP_FLAG_NONE, &desc,
                                             D3D12_BARRIER_LAYOUT_UNDEFINED, optimized, nullptr, 0, nullptr,
                                             __uuidof(ID3D12Resource), reinterpret_cast<void**>(&texture));
    return FAILED(r) ? failed(placement ? "CreatePlacedResource2" : "CreateCommittedResource3", r)
                     : lrhi_ok_u64(reinterpret_cast<uintptr_t>(texture));
}

LRHI_API lean_obj_res lrhi_d3d12_texture_needs(b_lean_obj_arg device, uint32_t format, uint32_t width,
                                                uint32_t height, uint32_t mips, uint32_t layers,
                                                uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format) {
    return d3d12_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage, samples, view_format, 0, 0, true);
}

LRHI_API lean_obj_res lrhi_d3d12_create_texture(b_lean_obj_arg device, uint32_t format, uint32_t width,
                                                uint32_t height, uint32_t mips, uint32_t layers,
                                                uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format, uint64_t heap, uint64_t offset) {
    return d3d12_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage, samples, view_format, heap, offset, false);
}

LRHI_API lean_obj_res lrhi_d3d12_create_texture_clear(b_lean_obj_arg device, uint32_t format, b_lean_obj_arg packed,
                                                      uint32_t width, uint32_t height, uint32_t mips, uint32_t layers,
                                                      uint32_t volume, uint8_t render_target, uint8_t storage,
                                                      uint32_t samples, uint32_t view_format, uint64_t heap, uint64_t offset) {
    double values[4];
    if (!render_target || lean_sarray_size(packed) != sizeof values)
        return lrhi_error("Invalid optimized clear value");
    memcpy(values, lean_sarray_cptr(packed), sizeof values);
    D3D12_CLEAR_VALUE clear = {};
    // D32 and dual-view resources can have a typeless allocation. Use the typed view.
    clear.Format = static_cast<DXGI_FORMAT>(format);
    if (format == DXGI_FORMAT_D32_FLOAT || format == DXGI_FORMAT_D32_FLOAT_S8X24_UINT) {
        if (!(values[0] >= 0 && values[0] <= 1 && values[1] >= 0 && values[1] <= 255))
            return lrhi_error("Invalid optimized depth/stencil clear");
        clear.DepthStencil.Depth = static_cast<FLOAT>(values[0]);
        clear.DepthStencil.Stencil = static_cast<UINT8>(values[1]);
    } else {
        for (unsigned i = 0; i < 4; ++i) clear.Color[i] = static_cast<FLOAT>(values[i]);
    }
    return d3d12_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage,
                                  samples, view_format, heap, offset, false, &clear);
}

LRHI_API lean_obj_res lrhi_d3d12_destroy_texture(b_lean_obj_arg, uint64_t texture) {
    reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(texture))->Release();
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_create_compute_pipeline(b_lean_obj_arg device, b_lean_obj_arg code, b_lean_obj_arg,
                                                         b_lean_obj_arg packed) {
    Device* d = get(device);
    const lrhi_bindings bindings = lrhi_unpack_bindings(packed);
    ID3D12RootSignature* root = nullptr;
    if (lean_obj_res error = create_root(d, bindings, &root)) {
        return error;
    }
    D3D12_COMPUTE_PIPELINE_STATE_DESC desc = {};
    desc.pRootSignature = root;
    desc.CS = {lean_sarray_cptr(code), lean_sarray_size(code)};
    ID3D12PipelineState* state = nullptr;
    const HRESULT r =
        d->device->CreateComputePipelineState(&desc, __uuidof(ID3D12PipelineState), reinterpret_cast<void**>(&state));
    if (FAILED(r)) {
        root->Release();
        return failed("CreateComputePipelineState", r);
    }
    return publish(bindings, root, state, false);
}

static D3D12_DEPTH_STENCILOP_DESC stencil_face(uint64_t depth, unsigned shift) {
    const uint32_t face = depth >> shift;
    return {static_cast<D3D12_STENCIL_OP>(1 + ((face >> 3) & 7)),
            static_cast<D3D12_STENCIL_OP>(1 + ((face >> 6) & 7)),
            static_cast<D3D12_STENCIL_OP>(1 + ((face >> 9) & 7)),
            static_cast<D3D12_COMPARISON_FUNC>(1 + (face & 7))};
}

LRHI_API lean_obj_res lrhi_d3d12_create_graphics_pipeline(b_lean_obj_arg device, b_lean_obj_arg vertex, b_lean_obj_arg,
                                                          b_lean_obj_arg fragment, b_lean_obj_arg,
                                                          b_lean_obj_arg packed, b_lean_obj_arg attributes, b_lean_obj_arg formats,
                                                          uint32_t topology, uint8_t raster, uint32_t samples, uint16_t blend_code, uint64_t depth) {
    static constexpr D3D_PRIMITIVE_TOPOLOGY modes[] = {D3D_PRIMITIVE_TOPOLOGY_POINTLIST,
        D3D_PRIMITIVE_TOPOLOGY_LINELIST, D3D_PRIMITIVE_TOPOLOGY_LINESTRIP,
        D3D_PRIMITIVE_TOPOLOGY_TRIANGLELIST, D3D_PRIMITIVE_TOPOLOGY_TRIANGLESTRIP};
    if (topology >= 5) return lrhi_error("D3D12: invalid topology");
    Device* d = get(device);
    const lrhi_bindings bindings = lrhi_unpack_bindings(packed);
    ID3D12RootSignature* root = nullptr;
    lrhi_vertex_element elements[LRHI_MAX_ATTRIBUTES];
    const UINT elementCount = lrhi_unpack_elements(attributes, elements);
    if (lean_obj_res error = create_root(d, bindings, &root, elementCount != 0)) {
        return error;
    }
    D3D12_GRAPHICS_PIPELINE_STATE_DESC desc = {};
    static constexpr DXGI_FORMAT types[] = {
        DXGI_FORMAT_R32_FLOAT, DXGI_FORMAT_R32G32_FLOAT, DXGI_FORMAT_R32G32B32_FLOAT, DXGI_FORMAT_R32G32B32A32_FLOAT,
        DXGI_FORMAT_R32_SINT, DXGI_FORMAT_R32G32_SINT, DXGI_FORMAT_R32G32B32_SINT, DXGI_FORMAT_R32G32B32A32_SINT,
        DXGI_FORMAT_R32_UINT, DXGI_FORMAT_R32G32_UINT, DXGI_FORMAT_R32G32B32_UINT, DXGI_FORMAT_R32G32B32A32_UINT,
        DXGI_FORMAT_R16G16_FLOAT, DXGI_FORMAT_R16G16B16A16_FLOAT, DXGI_FORMAT_R8G8B8A8_UNORM, DXGI_FORMAT_R8G8B8A8_SNORM,
    };
    D3D12_INPUT_ELEMENT_DESC inputs[LRHI_MAX_ATTRIBUTES];
    for (UINT i = 0; i < elementCount; ++i) {
        const auto& e = elements[i];
        inputs[i] = {e.semantic, UINT(e.semantic_index), types[e.format], UINT(e.stream), UINT(e.offset),
            e.per_instance ? D3D12_INPUT_CLASSIFICATION_PER_INSTANCE_DATA : D3D12_INPUT_CLASSIFICATION_PER_VERTEX_DATA,
            UINT(e.per_instance)};
    }
    if (elementCount) desc.InputLayout = {inputs, elementCount};
    desc.pRootSignature = root;
    desc.VS = {lean_sarray_cptr(vertex), lean_sarray_size(vertex)};
    desc.PS = {lean_sarray_cptr(fragment), lean_sarray_size(fragment)};
    desc.SampleMask = UINT_MAX;
    desc.RasterizerState.FillMode = raster & LRHI_WIREFRAME ? D3D12_FILL_MODE_WIREFRAME : D3D12_FILL_MODE_SOLID;
    desc.RasterizerState.CullMode = raster & LRHI_CULL_FRONT ? D3D12_CULL_MODE_FRONT :
                                    raster & LRHI_CULL_BACK ? D3D12_CULL_MODE_BACK : D3D12_CULL_MODE_NONE;
    desc.RasterizerState.FrontCounterClockwise = !(raster & LRHI_CLOCKWISE);
    desc.RasterizerState.DepthClipEnable = TRUE;
    desc.PrimitiveTopologyType = topology == 0 ? D3D12_PRIMITIVE_TOPOLOGY_TYPE_POINT :
        topology < 3 ? D3D12_PRIMITIVE_TOPOLOGY_TYPE_LINE : D3D12_PRIMITIVE_TOPOLOGY_TYPE_TRIANGLE;
    if (d->biasCommands) desc.Flags = D3D12_PIPELINE_STATE_FLAG_DYNAMIC_DEPTH_BIAS;
    if (depth) {
        desc.DSVFormat = depth & 32 ? DXGI_FORMAT_D32_FLOAT_S8X24_UINT : DXGI_FORMAT_D32_FLOAT;
        desc.DepthStencilState.StencilEnable = (depth & 32) != 0;
        desc.DepthStencilState.StencilReadMask = (depth >> 32) & 255;
        desc.DepthStencilState.StencilWriteMask = (depth >> 40) & 255;
        desc.DepthStencilState.FrontFace = stencil_face(depth, 8);
        desc.DepthStencilState.BackFace = stencil_face(depth, 20);
        desc.DepthStencilState.DepthEnable = TRUE;
        desc.DepthStencilState.DepthWriteMask = (depth & 16) ? D3D12_DEPTH_WRITE_MASK_ALL : D3D12_DEPTH_WRITE_MASK_ZERO;
        desc.DepthStencilState.DepthFunc = static_cast<D3D12_COMPARISON_FUNC>(depth & 15);
    }
    desc.NumRenderTargets = lrhi_ref_count(formats);
    for (UINT i = 0; i < desc.NumRenderTargets; ++i) {
        desc.RTVFormats[i] = static_cast<DXGI_FORMAT>(lrhi_ref_at(formats, i));
    }
    const lrhi_blend weights = lrhi_unpack_blend(blend_code);
    static const D3D12_BLEND factors[] = {D3D12_BLEND_ZERO, D3D12_BLEND_ONE,
        D3D12_BLEND_SRC_ALPHA, D3D12_BLEND_INV_SRC_ALPHA, D3D12_BLEND_DEST_ALPHA, D3D12_BLEND_INV_DEST_ALPHA};
    for (D3D12_RENDER_TARGET_BLEND_DESC& blend : desc.BlendState.RenderTarget) {
        blend.BlendEnable = weights.enabled;
        blend.SrcBlend = factors[weights.src_rgb];
        blend.DestBlend = factors[weights.dst_rgb];
        blend.SrcBlendAlpha = factors[weights.src_alpha];
        blend.DestBlendAlpha = factors[weights.dst_alpha];
        blend.BlendOp = blend.BlendOpAlpha = D3D12_BLEND_OP_ADD;
        blend.RenderTargetWriteMask = D3D12_COLOR_WRITE_ENABLE_ALL;
    }
    desc.SampleDesc.Count = samples;
    desc.RasterizerState.MultisampleEnable = samples > 1;
    ID3D12PipelineState* state = nullptr;
    const HRESULT r =
        d->device->CreateGraphicsPipelineState(&desc, __uuidof(ID3D12PipelineState), reinterpret_cast<void**>(&state));
    if (FAILED(r)) {
        root->Release();
        return failed("CreateGraphicsPipelineState", r);
    }
    return publish(bindings, root, state, true, modes[topology]);
}

LRHI_API lean_obj_res lrhi_d3d12_destroy_pipeline(b_lean_obj_arg, uint64_t pipeline) {
    Pipeline* p = reinterpret_cast<Pipeline*>(static_cast<uintptr_t>(pipeline));
    p->state->Release();
    p->root->Release();
    free(p);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_begin(b_lean_obj_arg device) {
    Device* d = get(device);
    Frame& f = d->frames[d->frame];
    if (d->recording) {
        d->commands->Close(); // Drops a recording that was never submitted.
        d->recording = false;
    }
    HRESULT r = wait(d, f.point);
    if (FAILED(r)) {
        return failed("SetEventOnCompletion", r);
    }
    d->recordedPasses = 0;
    f.imageCount = 0;
    r = f.allocator->Reset();
    if (FAILED(r)) {
        return failed("ID3D12CommandAllocator::Reset", r);
    }
    r = d->commands->Reset(f.allocator, nullptr);
    if (FAILED(r)) {
        return failed("ID3D12GraphicsCommandList::Reset", r);
    }
    d->recording = true;
    if (d->times) {
        d->commands->EndQuery(d->times, D3D12_QUERY_TYPE_TIMESTAMP, 2 * d->frame);
    }
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_enable_timing(b_lean_obj_arg device) {
    Device* d = get(device);
    HRESULT r = d->queue->GetTimestampFrequency(&d->tick_rate);
    if (FAILED(r)) {
        return failed("GetTimestampFrequency", r);
    }
    D3D12_HEAP_PROPERTIES heap = {};
    heap.Type = D3D12_HEAP_TYPE_READBACK;
    const D3D12_RESOURCE_DESC1 desc = buffer_desc(passBase + passSlots * sizeof(PassData));
    r = d->device->CreateCommittedResource3(&heap, D3D12_HEAP_FLAG_NONE, &desc, D3D12_BARRIER_LAYOUT_UNDEFINED, nullptr,
                                            nullptr, 0, nullptr, __uuidof(ID3D12Resource),
                                            reinterpret_cast<void**>(&d->times_buffer));
    if (FAILED(r)) {
        return failed("CreateCommittedResource3", r);
    }
    void* mapped = nullptr;
    r = d->times_buffer->Map(0, nullptr, &mapped);
    if (FAILED(r)) {
        return failed("Map", r);
    }
    d->ticks = static_cast<const uint64_t*>(mapped);
    D3D12_QUERY_HEAP_DESC times = {};
    times.Type = D3D12_QUERY_HEAP_TYPE_TIMESTAMP;
    times.Count = 2 * (LRHI_FRAMES + passSlots);
    r = d->device->CreateQueryHeap(&times, __uuidof(ID3D12QueryHeap), reinterpret_cast<void**>(&d->times));
    if (FAILED(r)) return failed("timestamp heap", r);
    times.Count = passSlots;
    times.Type = D3D12_QUERY_HEAP_TYPE_OCCLUSION;
    r = d->device->CreateQueryHeap(&times, __uuidof(ID3D12QueryHeap), reinterpret_cast<void**>(&d->visibility));
    if (FAILED(r)) return failed("visibility heap", r);
    times.Type = D3D12_QUERY_HEAP_TYPE_PIPELINE_STATISTICS;
    r = d->device->CreateQueryHeap(&times, __uuidof(ID3D12QueryHeap), reinterpret_cast<void**>(&d->statistics));
    return FAILED(r) ? failed("statistics heap", r) : lrhi_ok();
}

// The submission must have finished. Fails if a later one has taken its place.
LRHI_API lean_obj_res lrhi_d3d12_gpu_time(b_lean_obj_arg device, uint64_t point) {
    const Device* d = get(device);
    for (uint32_t i = 0; d->times && i < LRHI_FRAMES; ++i) {
        if (point && d->frames[i].point == point) {
            const uint64_t ticks = d->ticks[2 * i + 1] - d->ticks[2 * i];
            return lrhi_ok_u64(
                static_cast<uint64_t>(static_cast<double>(ticks) * 1e9 / static_cast<double>(d->tick_rate)));
        }
    }
    return lrhi_error("Direct3D 12: the time of this submission is not known");
}

LRHI_API lean_obj_res lrhi_d3d12_barriers(b_lean_obj_arg device, b_lean_obj_arg packed) {
    const size_t count = lrhi_barrier_count(packed);
    D3D12_BUFFER_BARRIER* buffers = static_cast<D3D12_BUFFER_BARRIER*>(calloc(count, sizeof *buffers));
    D3D12_TEXTURE_BARRIER* textures = static_cast<D3D12_TEXTURE_BARRIER*>(calloc(count, sizeof *textures));
    D3D12_GLOBAL_BARRIER* globals = static_cast<D3D12_GLOBAL_BARRIER*>(calloc(count, sizeof *globals));
    if (!buffers || !textures || !globals) {
        lean_internal_panic_out_of_memory();
    }
    UINT32 buffer_count = 0;
    UINT32 texture_count = 0;
    UINT32 global_count = 0;
    for (size_t i = 0; i < count; ++i) {
        const lrhi_barrier b = lrhi_barrier_at(packed, i);
        if (b.is_texture) {
            D3D12_TEXTURE_BARRIER& t = textures[texture_count++];
            t.SyncBefore = static_cast<D3D12_BARRIER_SYNC>(b.src_stages);
            t.SyncAfter = static_cast<D3D12_BARRIER_SYNC>(b.dst_stages);
            t.AccessBefore = static_cast<D3D12_BARRIER_ACCESS>(b.src_access);
            t.AccessAfter = static_cast<D3D12_BARRIER_ACCESS>(b.dst_access);
            t.LayoutBefore = static_cast<D3D12_BARRIER_LAYOUT>(b.old_layout);
            t.LayoutAfter = static_cast<D3D12_BARRIER_LAYOUT>(b.new_layout);
            t.pResource = reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(b.resource));
            t.Subresources.IndexOrFirstMipLevel = static_cast<UINT>(b.mip);
            t.Subresources.NumMipLevels = static_cast<UINT>(b.mips);
            t.Subresources.FirstArraySlice = static_cast<UINT>(b.layer);
            t.Subresources.NumArraySlices = static_cast<UINT>(b.layers);
            D3D12_RESOURCE_DESC desc;
#ifdef __MINGW32__
            t.pResource->GetDesc(&desc);
#else
            desc = t.pResource->GetDesc();
#endif
            // R8_UINT is reserved for rate maps. The planner tracks a fragment-stage read.
            if (desc.Format == DXGI_FORMAT_R8_UINT) {
                if (t.LayoutBefore == D3D12_BARRIER_LAYOUT_SHADER_RESOURCE) {
                    t.LayoutBefore = D3D12_BARRIER_LAYOUT_SHADING_RATE_SOURCE;
                    t.AccessBefore = D3D12_BARRIER_ACCESS_SHADING_RATE_SOURCE;
                }
                if (t.LayoutAfter == D3D12_BARRIER_LAYOUT_SHADER_RESOURCE) {
                    t.LayoutAfter = D3D12_BARRIER_LAYOUT_SHADING_RATE_SOURCE;
                    t.AccessAfter = D3D12_BARRIER_ACCESS_SHADING_RATE_SOURCE;
                }
            }
            t.Subresources.NumPlanes = desc.Format == DXGI_FORMAT_D32_FLOAT_S8X24_UINT ? 2 : 1;
        } else if (reinterpret_cast<Buffer*>(static_cast<uintptr_t>(b.resource))->readback) {
            // The debug layer rejects a buffer barrier here (message 1351): it takes a buffer in a
            // readback heap to have a legacy state. A global barrier covers every buffer.
            D3D12_GLOBAL_BARRIER& t = globals[global_count++];
            t.SyncBefore = static_cast<D3D12_BARRIER_SYNC>(b.src_stages);
            t.SyncAfter = static_cast<D3D12_BARRIER_SYNC>(b.dst_stages);
            t.AccessBefore = static_cast<D3D12_BARRIER_ACCESS>(b.src_access);
            t.AccessAfter = static_cast<D3D12_BARRIER_ACCESS>(b.dst_access);
        } else {
            D3D12_BUFFER_BARRIER& t = buffers[buffer_count++];
            t.SyncBefore = static_cast<D3D12_BARRIER_SYNC>(b.src_stages);
            t.SyncAfter = static_cast<D3D12_BARRIER_SYNC>(b.dst_stages);
            t.AccessBefore = static_cast<D3D12_BARRIER_ACCESS>(b.src_access);
            t.AccessAfter = static_cast<D3D12_BARRIER_ACCESS>(b.dst_access);
            t.pResource = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(b.resource))->resource;
            t.Size = UINT64_MAX; // Direct3D 12 accepts only whole-buffer barriers.
        }
    }
    D3D12_BARRIER_GROUP groups[3] = {};
    UINT32 group_count = 0;
    if (buffer_count) {
        D3D12_BARRIER_GROUP& g = groups[group_count++];
        g.Type = D3D12_BARRIER_TYPE_BUFFER;
        g.NumBarriers = buffer_count;
        g.pBufferBarriers = buffers;
    }
    if (texture_count) {
        D3D12_BARRIER_GROUP& g = groups[group_count++];
        g.Type = D3D12_BARRIER_TYPE_TEXTURE;
        g.NumBarriers = texture_count;
        g.pTextureBarriers = textures;
    }
    if (global_count) {
        D3D12_BARRIER_GROUP& g = groups[group_count++];
        g.Type = D3D12_BARRIER_TYPE_GLOBAL;
        g.NumBarriers = global_count;
        g.pGlobalBarriers = globals;
    }
    get(device)->commands->Barrier(group_count, groups);
    free(buffers);
    free(textures);
    free(globals);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_copy_buffer(b_lean_obj_arg device, uint64_t src, uint64_t src_offset, uint64_t dst,
                                             uint64_t dst_offset, uint64_t size) {
    get(device)->commands->CopyBufferRegion(
        reinterpret_cast<Buffer*>(static_cast<uintptr_t>(dst))->resource, dst_offset,
        reinterpret_cast<Buffer*>(static_cast<uintptr_t>(src))->resource, src_offset, size);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_resolve(b_lean_obj_arg device, uint64_t src, uint64_t dst,
                                         uint32_t, uint32_t, uint32_t format) {
    auto* cmd = get(device)->commands;
    auto* source = reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(src));
    auto* target = reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(dst));
    // The outer planner models a color pass. Restore that state after the native resolve.
    auto transition = [&](bool entering) {
        D3D12_TEXTURE_BARRIER barriers[2] = {};
        for (UINT i = 0; i < 2; ++i) {
            auto& b = barriers[i];
            auto layout = i ? D3D12_BARRIER_LAYOUT_RESOLVE_DEST : D3D12_BARRIER_LAYOUT_RESOLVE_SOURCE;
            auto access = i ? D3D12_BARRIER_ACCESS_RESOLVE_DEST : D3D12_BARRIER_ACCESS_RESOLVE_SOURCE;
            b.SyncBefore = entering ? D3D12_BARRIER_SYNC_RENDER_TARGET : D3D12_BARRIER_SYNC_RESOLVE;
            b.SyncAfter = entering ? D3D12_BARRIER_SYNC_RESOLVE : D3D12_BARRIER_SYNC_RENDER_TARGET;
            b.LayoutBefore = entering ? D3D12_BARRIER_LAYOUT_RENDER_TARGET : layout;
            b.LayoutAfter = entering ? layout : D3D12_BARRIER_LAYOUT_RENDER_TARGET;
            b.AccessBefore = entering ? D3D12_BARRIER_ACCESS_RENDER_TARGET : access;
            b.AccessAfter = entering ? access : D3D12_BARRIER_ACCESS_RENDER_TARGET;
            b.pResource = i ? target : source;
            b.Subresources.NumMipLevels = b.Subresources.NumArraySlices = b.Subresources.NumPlanes = 1;
        }
        D3D12_BARRIER_GROUP group = {};
        group.Type = D3D12_BARRIER_TYPE_TEXTURE;
        group.NumBarriers = 2;
        group.pTextureBarriers = barriers;
        cmd->Barrier(1, &group);
    };
    transition(true);
    cmd->ResolveSubresource(target, 0, source, 0, static_cast<DXGI_FORMAT>(format));
    transition(false);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_copy_image(b_lean_obj_arg device, b_lean_obj_arg packed) {
    const lrhi_image_copy c = lrhi_unpack_copy(packed);
    auto location = [](uint64_t ref, uint64_t mip, uint64_t layer) {
        D3D12_TEXTURE_COPY_LOCATION loc = {};
        loc.pResource = reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(ref));
        D3D12_RESOURCE_DESC desc;
#ifdef __MINGW32__
        loc.pResource->GetDesc(&desc);
#else
        desc = loc.pResource->GetDesc();
#endif
        loc.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
        loc.SubresourceIndex = static_cast<UINT>(layer * desc.MipLevels + mip);
        return loc;
    };
    const auto src = location(c.src, c.src_mip, c.src_layer);
    const auto dst = location(c.dst, c.dst_mip, c.dst_layer);
    const D3D12_BOX box = {UINT(c.src_x), UINT(c.src_y), 0, UINT(c.src_x + c.width), UINT(c.src_y + c.height), 1};
    get(device)->commands->CopyTextureRegion(&dst, UINT(c.dst_x), UINT(c.dst_y), 0, &src, &box);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_copy_texture(b_lean_obj_arg device, uint8_t to_texture, uint64_t buffer,
                                              uint64_t offset, uint64_t texture, uint32_t row_pitch, uint32_t,
                                              uint32_t format, uint32_t mip, uint32_t layer, uint32_t width,
                                              uint32_t height, uint32_t x, uint32_t y) {
    ID3D12Resource* native_texture = reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(texture));
    D3D12_RESOURCE_DESC desc;
#ifdef __MINGW32__
    native_texture->GetDesc(&desc);
#else
    desc = native_texture->GetDesc();
#endif
    D3D12_TEXTURE_COPY_LOCATION in_texture = {};
    in_texture.pResource = native_texture;
    in_texture.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
    in_texture.SubresourceIndex = mip + layer * desc.MipLevels;
    D3D12_TEXTURE_COPY_LOCATION in_buffer = {};
    in_buffer.pResource = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(buffer))->resource;
    in_buffer.Type = D3D12_TEXTURE_COPY_TYPE_PLACED_FOOTPRINT;
    in_buffer.PlacedFootprint.Offset = offset;
    in_buffer.PlacedFootprint.Footprint.Format = static_cast<DXGI_FORMAT>(format);
    // BC1 footprints include whole blocks even for the tail of a mip chain.
    if (format == DXGI_FORMAT_BC1_UNORM) {
        width = (width + 3u) & ~3u;
        height = (height + 3u) & ~3u;
    }
    in_buffer.PlacedFootprint.Footprint.Width = width;
    in_buffer.PlacedFootprint.Footprint.Height = height;
    in_buffer.PlacedFootprint.Footprint.Depth = desc.Dimension == D3D12_RESOURCE_DIMENSION_TEXTURE3D ?
        (desc.DepthOrArraySize >> mip ? desc.DepthOrArraySize >> mip : 1) : 1;
    in_buffer.PlacedFootprint.Footprint.RowPitch = row_pitch;
    get(device)->commands->CopyTextureRegion(to_texture ? &in_texture : &in_buffer, x, y, 0,
                                             to_texture ? &in_buffer : &in_texture, nullptr);
    return lrhi_ok();
}

// The shader states its own group size, so the last three arguments are not needed.
LRHI_API lean_obj_res lrhi_d3d12_dispatch(b_lean_obj_arg device, uint64_t pipeline, b_lean_obj_arg buffers, uint32_t x,
                                          uint32_t y, uint32_t z, uint32_t, uint32_t, uint32_t,
                                          uint64_t arguments, uint64_t offset) {
    ID3D12GraphicsCommandList7* commands = get(device)->commands;
    if (auto error = bind(get(device), reinterpret_cast<const Pipeline*>(static_cast<uintptr_t>(pipeline)), buffers))
        return error;
    if (arguments) {
        auto* args = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(arguments));
        commands->ExecuteIndirect(get(device)->indirect[2], 1, args->resource, offset, nullptr, 0);
    } else commands->Dispatch(x, y, z);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_begin_render(b_lean_obj_arg device, uint32_t, uint32_t,
                                              b_lean_obj_arg packed) {
    Device* d = get(device);
    if (d->times && d->recordedPasses < passLimit) {
        const UINT slot = d->frame * passLimit + d->recordedPasses;
        d->commands->EndQuery(d->times, D3D12_QUERY_TYPE_TIMESTAMP, 2 * (LRHI_FRAMES + slot));
        d->commands->BeginQuery(d->visibility, D3D12_QUERY_TYPE_OCCLUSION, slot);
        d->commands->BeginQuery(d->statistics, D3D12_QUERY_TYPE_PIPELINE_STATISTICS, slot);
    }
    const lrhi_targets targets = lrhi_unpack_targets(packed);
    D3D12_CPU_DESCRIPTOR_HANDLE depth = {};
    const bool stencil = targets.count && targets.at[targets.count - 1].format == DXGI_FORMAT_D32_FLOAT_S8X24_UINT;
    const bool hasDepth = stencil || (targets.count && targets.at[targets.count - 1].format == DXGI_FORMAT_D32_FLOAT);
    if (hasDepth) {
        const lrhi_target& t = targets.at[targets.count - 1];
#ifdef __MINGW32__
        d->depthTarget->GetCPUDescriptorHandleForHeapStart(&depth);
#else
        depth = d->depthTarget->GetCPUDescriptorHandleForHeapStart();
#endif
        auto* resource = reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(t.texture));
        D3D12_DEPTH_STENCIL_VIEW_DESC view = {};
        view.Format = static_cast<DXGI_FORMAT>(t.format);
        view.ViewDimension = t.samples > 1 ? D3D12_DSV_DIMENSION_TEXTURE2DMS : D3D12_DSV_DIMENSION_TEXTURE2D;
        d->device->CreateDepthStencilView(resource, &view, depth);
        if (t.load == LRHI_LOAD_CLEAR)
            d->commands->ClearDepthStencilView(depth, stencil ? D3D12_CLEAR_FLAG_DEPTH | D3D12_CLEAR_FLAG_STENCIL :
                D3D12_CLEAR_FLAG_DEPTH, FLOAT(t.clear[0]), UINT8(t.clear[1]), 0, nullptr);
    }
    D3D12_CPU_DESCRIPTOR_HANDLE first;
#ifdef __MINGW32__
    d->targets->GetCPUDescriptorHandleForHeapStart(&first);
#else
    first = d->targets->GetCPUDescriptorHandleForHeapStart();
#endif
    const UINT stride = d->device->GetDescriptorHandleIncrementSize(D3D12_DESCRIPTOR_HEAP_TYPE_RTV);
    for (uint32_t i = 0; i < targets.count - hasDepth; ++i) {
        const lrhi_target& t = targets.at[i];
        D3D12_RENDER_TARGET_VIEW_DESC view = {};
        view.Format = static_cast<DXGI_FORMAT>(t.format);
        view.ViewDimension = t.samples > 1 ? D3D12_RTV_DIMENSION_TEXTURE2DMS : D3D12_RTV_DIMENSION_TEXTURE2DARRAY;
        view.Texture2DArray.MipSlice = static_cast<UINT>(t.mip);
        view.Texture2DArray.FirstArraySlice = static_cast<UINT>(t.layer);
        view.Texture2DArray.ArraySize = 1;
        const D3D12_CPU_DESCRIPTOR_HANDLE handle = {first.ptr + i * stride};
        d->device->CreateRenderTargetView(reinterpret_cast<ID3D12Resource*>(static_cast<uintptr_t>(t.texture)), &view,
                                          handle);
        if (t.load == LRHI_LOAD_CLEAR) {
            const FLOAT color[4] = {static_cast<FLOAT>(t.clear[0]), static_cast<FLOAT>(t.clear[1]),
                                    static_cast<FLOAT>(t.clear[2]), static_cast<FLOAT>(t.clear[3])};
            d->commands->ClearRenderTargetView(handle, color, 0, nullptr);
        }
    }
    // OMSetRenderTargets may preserve discarded bytes. Lean invalidates their contents
    // per subresource, so a later pass cannot depend on those bytes.
    d->commands->OMSetRenderTargets(targets.count - hasDepth, &first, TRUE, hasDepth ? &depth : nullptr);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_draw(b_lean_obj_arg device, uint64_t pipeline, b_lean_obj_arg buffers,
                                      uint32_t vertices, uint32_t instances, b_lean_obj_arg packed_views, b_lean_obj_arg sources) {
    const lrhi_draw_buffers draw = lrhi_unpack_draw(sources);
    ID3D12GraphicsCommandList7* commands = get(device)->commands;
    lrhi_viewport data[16];
    const uint32_t count = lrhi_unpack_viewports(packed_views, data);
    if (!count) return lrhi_error("Invalid viewport count");
    D3D12_VIEWPORT views[16];
    D3D12_RECT scissors[16];
    for (uint32_t i = 0; i < count; ++i) {
        const lrhi_viewport& v = data[i];
        views[i] = {FLOAT(v.x), FLOAT(v.y), FLOAT(v.width), FLOAT(v.height), FLOAT(v.min_depth), FLOAT(v.max_depth)};
        scissors[i] = {LONG(v.left), LONG(v.top), LONG(v.left + v.w), LONG(v.top + v.h)};
    }
    commands->RSSetViewports(count, views);
    commands->RSSetScissorRects(count, scissors);
    if (auto error = bind(get(device), reinterpret_cast<const Pipeline*>(static_cast<uintptr_t>(pipeline)), buffers))
        return error;
    commands->OMSetStencilRef(UINT(draw.stencil_ref));
    if (auto* bias = get(device)->biasCommands) bias->RSSetDepthBias(draw.bias, 0, draw.slope);
    else if (draw.bias || draw.slope) return lrhi_error("Direct3D 12: dynamic depth bias unsupported");
    commands->IASetPrimitiveTopology(reinterpret_cast<const Pipeline*>(static_cast<uintptr_t>(pipeline))->primitive);
    lrhi_vertex_buffer streams[LRHI_MAX_STREAMS];
    const UINT streamCount = lrhi_unpack_streams(sources, streams);
    D3D12_VERTEX_BUFFER_VIEW vertexViews[LRHI_MAX_STREAMS];
    for (UINT i = 0; i < streamCount; ++i) {
        const auto& stream = streams[i];
        auto* buffer = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(stream.buffer));
        vertexViews[i] = {buffer->resource->GetGPUVirtualAddress() + stream.offset, UINT(stream.size), UINT(stream.stride)};
    }
    if (streamCount) commands->IASetVertexBuffers(0, streamCount, vertexViews);
    if (draw.indices) {
        auto* indices = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(draw.indices))->resource;
        D3D12_RESOURCE_DESC desc;
#ifdef __MINGW32__
        indices->GetDesc(&desc);
#else
        desc = indices->GetDesc();
#endif
        const uint64_t bytes = desc.Width - draw.index_offset;
        if (bytes > UINT_MAX) return lrhi_error("Direct3D 12: index view exceeds UINT_MAX");
        D3D12_INDEX_BUFFER_VIEW view = {indices->GetGPUVirtualAddress() + draw.index_offset,
            static_cast<UINT>(bytes), draw.index_bytes == 2 ? DXGI_FORMAT_R16_UINT : DXGI_FORMAT_R32_UINT};
        commands->IASetIndexBuffer(&view);
    }
    if (draw.rate || draw.rate_image) {
        const D3D12_SHADING_RATE_COMBINER combiners[] = {D3D12_SHADING_RATE_COMBINER_PASSTHROUGH,
            draw.rate_image ? D3D12_SHADING_RATE_COMBINER_OVERRIDE : D3D12_SHADING_RATE_COMBINER_PASSTHROUGH};
        commands->RSSetShadingRate(static_cast<D3D12_SHADING_RATE>(draw.rate), draw.rate_image ? combiners : nullptr);
        if (draw.rate_image) commands->RSSetShadingRateImage(reinterpret_cast<ID3D12Resource*>(draw.rate_image));
    }
    if (draw.arguments) {
        auto* args = reinterpret_cast<Buffer*>(static_cast<uintptr_t>(draw.arguments));
        commands->ExecuteIndirect(get(device)->indirect[draw.indices ? 1 : 0], 1, args->resource,
                                  draw.argument_offset, nullptr, 0);
    } else if (draw.indices) {
        commands->DrawIndexedInstanced(vertices, instances, 0, draw.base_vertex, draw.first_instance);
    } else commands->DrawInstanced(vertices, instances, static_cast<UINT>(draw.base_vertex), draw.first_instance);
    if (draw.rate_image) commands->RSSetShadingRateImage(nullptr);
    if (draw.rate || draw.rate_image) commands->RSSetShadingRate(D3D12_SHADING_RATE_1X1, nullptr);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_d3d12_end_render(b_lean_obj_arg device) {
    Device* d = get(device);
    if (d->times && d->recordedPasses < passLimit) {
        const UINT slot = d->frame * passLimit + d->recordedPasses++;
        const UINT timestamp = 2 * (LRHI_FRAMES + slot);
        const UINT64 base = passBase + slot * sizeof(PassData);
        auto* c = d->commands;
        c->EndQuery(d->statistics, D3D12_QUERY_TYPE_PIPELINE_STATISTICS, slot);
        c->EndQuery(d->visibility, D3D12_QUERY_TYPE_OCCLUSION, slot);
        c->EndQuery(d->times, D3D12_QUERY_TYPE_TIMESTAMP, timestamp + 1);
        c->ResolveQueryData(d->times, D3D12_QUERY_TYPE_TIMESTAMP, timestamp, 2, d->times_buffer, base);
        c->ResolveQueryData(d->visibility, D3D12_QUERY_TYPE_OCCLUSION, slot, 1, d->times_buffer, base + offsetof(PassData, samples));
        c->ResolveQueryData(d->statistics, D3D12_QUERY_TYPE_PIPELINE_STATISTICS, slot, 1, d->times_buffer, base + offsetof(PassData, stats));
    }
    d->commands->OMSetRenderTargets(0, nullptr, FALSE, nullptr);
    return lrhi_ok();
}

// The queue itself orders drawing and presenting, so the swapchain does not matter here.
LRHI_API lean_obj_res lrhi_d3d12_submit(b_lean_obj_arg device, uint64_t swapchain,
                                        uint32_t lane, uint64_t dependency) {
    if (lane > 2 || (lane && swapchain)) return lrhi_error("D3D12: invalid queue");
    Device* d = get(device);
    if (d->times) {
        d->commands->EndQuery(d->times, D3D12_QUERY_TYPE_TIMESTAMP, 2 * d->frame + 1);
        d->commands->ResolveQueryData(d->times, D3D12_QUERY_TYPE_TIMESTAMP, 2 * d->frame, 2, d->times_buffer,
                                      2 * d->frame * sizeof(uint64_t));
    }
    HRESULT r = d->commands->Close();
    d->recording = false;
    if (FAILED(r)) {
        return failed("ID3D12GraphicsCommandList::Close", r);
    }
    ID3D12CommandList* lists[] = {d->commands};
    auto queue = lane ? d->workers[lane - 1] : d->queue;
    // Timing resolves share a readback buffer across all frames.
    if (d->times) dependency = d->submitted;
    if (dependency && FAILED(r = queue->Wait(d->fence, dependency))) return failed("Queue dependency", r);
    queue->ExecuteCommandLists(1, lists);
    const uint64_t point = d->submitted + 1;
    // Keep the completion prefix ordered even for unrelated submissions.
    if (d->submitted) r = queue->Wait(d->fence, d->submitted);
    const char* operation = FAILED(r) ? "Queue join" : "ID3D12CommandQueue::Signal";
    if (SUCCEEDED(r)) r = queue->Signal(d->fence, point);
    if (FAILED(r)) {
        // ExecuteCommandLists has already consumed these resources. Without a
        // reliable completion point neither retry nor normal retirement is safe.
        d->device->RemoveDevice();
        return lrhi_error("LRHI device lost: Direct3D 12 %s after execution (0x%08lx)",
                          operation, static_cast<unsigned long>(r));
    }
    d->submitted = point;
    d->frames[d->frame].passes = d->recordedPasses;
    d->frames[d->frame].point = point;
    d->frame = (d->frame + 1) % LRHI_FRAMES;
    return lrhi_ok_u64(point);
}

LRHI_API lean_obj_res lrhi_d3d12_completed(b_lean_obj_arg device) {
    const uint64_t value = get(device)->fence->GetCompletedValue();
    // A removed device reports the largest value, which is not a point.
    return value == UINT64_MAX ? lrhi_error("LRHI device lost: Direct3D 12 GetCompletedValue (0x%08lx)",
                                            static_cast<unsigned long>(get(device)->device->GetDeviceRemovedReason()))
                               : lrhi_ok_u64(value);
}

LRHI_API lean_obj_res lrhi_d3d12_wait(b_lean_obj_arg device, uint64_t point) {
    const HRESULT r = wait(get(device), point);
    return SUCCEEDED(r) ? lrhi_ok() : failed("SetEventOnCompletion", r);
}

static constexpr DXGI_FORMAT displayFormat(uint32_t format) {
    return format == DXGI_FORMAT_R8G8B8A8_UNORM_SRGB ? DXGI_FORMAT_R8G8B8A8_UNORM :
           format == DXGI_FORMAT_B8G8R8A8_UNORM_SRGB ? DXGI_FORMAT_B8G8R8A8_UNORM : static_cast<DXGI_FORMAT>(format);
}
static_assert(displayFormat(DXGI_FORMAT_R8G8B8A8_UNORM_SRGB) == DXGI_FORMAT_R8G8B8A8_UNORM);
static_assert(displayFormat(DXGI_FORMAT_B8G8R8A8_UNORM_SRGB) == DXGI_FORMAT_B8G8R8A8_UNORM);

LRHI_API lean_obj_res lrhi_d3d12_surface_modes(b_lean_obj_arg device, b_lean_obj_arg window, uint32_t format) {
    if (!lrhi_window_get(window).id) return lrhi_error("Direct3D 12: window closed");
    D3D12_FEATURE_DATA_FORMAT_SUPPORT f = {};
    f.Format = displayFormat(format);
    HRESULT r = get(device)->device->CheckFeatureSupport(D3D12_FEATURE_FORMAT_SUPPORT, &f, sizeof f);
    if (FAILED(r) || !(f.Support1 & D3D12_FORMAT_SUPPORT1_DISPLAY)) return lrhi_ok_u32(0);
    f.Format = static_cast<DXGI_FORMAT>(format);
    r = get(device)->device->CheckFeatureSupport(D3D12_FEATURE_FORMAT_SUPPORT, &f, sizeof f);
    return lrhi_ok_u32(SUCCEEDED(r) && (f.Support1 & D3D12_FORMAT_SUPPORT1_RENDER_TARGET) ?
                       LRHI_FIFO | LRHI_IMMEDIATE | LRHI_FEEDBACK |
                       (supportsColorViews(get(device)->device, format) ? LRHI_SURFACE_VIEWS : 0) : 0);
}

LRHI_API lean_obj_res lrhi_d3d12_create_swapchain(b_lean_obj_arg, b_lean_obj_arg window, uint32_t format, uint32_t mode, uint32_t view_format) {
    if (mode != LRHI_FIFO && mode != LRHI_IMMEDIATE) return lrhi_error("Direct3D 12: unsupported present mode");
    const lrhi_window native = lrhi_window_get(window);
    if (!native.id) {
        return lrhi_error("Direct3D 12: the window is closed");
    }
    Swapchain* s = static_cast<Swapchain*>(calloc(1, sizeof(Swapchain)));
    if (!s) {
        lean_internal_panic_out_of_memory();
    }
    s->interval = mode == LRHI_FIFO ? 1 : 0;
    s->window = reinterpret_cast<HWND>(static_cast<uintptr_t>(native.id));
    // Flip-model buffers are UNORM. The sRGB conversion belongs to the RTV.
    s->format = displayFormat(format);
    s->sampled = view_format != 0;
    using GetStyle = LONG_PTR(WINAPI*)(HWND, int);
    auto style = reinterpret_cast<GetStyle>(reinterpret_cast<void*>(
        GetProcAddress(GetModuleHandleA("user32.dll"), "GetWindowLongPtrW")));
    s->composition = style && (style(s->window, GWL_EXSTYLE) & 0x00200000L /* WS_EX_NOREDIRECTIONBITMAP */);
    return lrhi_ok_u64(reinterpret_cast<uintptr_t>(s));
}

static void detach_visual(Swapchain* s) {
    if (s->target) {
        s->target->SetRoot(nullptr);
        s->compositor->Commit();
    }
    release(s->visual);
    release(s->target);
    release(s->compositor);
    if (s->library) FreeLibrary(s->library);
    s->library = nullptr;
}

static HRESULT attach_visual(Swapchain* s) {
    s->library = LoadLibraryA("dcomp.dll");
    if (!s->library) return HRESULT_FROM_WIN32(GetLastError());
    auto create = reinterpret_cast<decltype(&DCompositionCreateDevice)>(
        reinterpret_cast<void*>(GetProcAddress(s->library, "DCompositionCreateDevice")));
    if (!create) return E_NOINTERFACE;
    HRESULT r = create(nullptr, __uuidof(IDCompositionDevice), reinterpret_cast<void**>(&s->compositor));
    if (SUCCEEDED(r)) r = s->compositor->CreateTargetForHwnd(s->window, TRUE, &s->target);
    if (SUCCEEDED(r)) r = s->compositor->CreateVisual(&s->visual);
    if (SUCCEEDED(r)) r = s->visual->SetContent(s->chain);
    if (SUCCEEDED(r)) r = s->target->SetRoot(s->visual);
    if (SUCCEEDED(r)) r = s->compositor->Commit();
    return r;
}

LRHI_API lean_obj_res lrhi_d3d12_destroy_swapchain(b_lean_obj_arg device, uint64_t swapchain) {
    Swapchain* s = reinterpret_cast<Swapchain*>(static_cast<uintptr_t>(swapchain));
    const HRESULT r = wait_idle(get(device));
    for (ID3D12Resource*& image : s->images) {
        release(image);
    }
    detach_visual(s);
    release(s->chain);
    free(s);
    return SUCCEEDED(r) ? lrhi_ok() : failed("waiting for the GPU", r);
}

LRHI_API lean_obj_res lrhi_d3d12_configure_swapchain(b_lean_obj_arg device, uint64_t swapchain) {
    Device* d = get(device);
    Swapchain* s = reinterpret_cast<Swapchain*>(static_cast<uintptr_t>(swapchain));
    // The size of the images is chosen here, so that it is known even if the window changes again.
    const auto client_rect = reinterpret_cast<BOOL(WINAPI*)(HWND, RECT*)>(
        reinterpret_cast<void*>(GetProcAddress(GetModuleHandleA("user32.dll"), "GetClientRect")));
    RECT area = {};
    const auto iconic = reinterpret_cast<BOOL(WINAPI*)(HWND)>(
        reinterpret_cast<void*>(GetProcAddress(GetModuleHandleA("user32.dll"), "IsIconic")));
    if (iconic && iconic(s->window)) return lrhi_ok_u64(0);
    if (!client_rect(s->window, &area)) {
        return failed("GetClientRect", HRESULT_FROM_WIN32(GetLastError()));
    }
    const UINT width = static_cast<UINT>(area.right);
    const UINT height = static_cast<UINT>(area.bottom);
    if (width == 0 || height == 0) {
        return lrhi_ok_u64(0);
    }
    HRESULT r = wait_idle(d);
    if (FAILED(r)) {
        return failed("waiting for the GPU", r);
    }
    for (ID3D12Resource*& image : s->images) {
        release(image); // They must all be gone before ResizeBuffers.
    }
    if (s->chain) {
        r = s->chain->ResizeBuffers(IMAGES, width, height, s->format, 0);
        if (FAILED(r)) {
            return failed("ResizeBuffers", r);
        }
    } else {
        DXGI_SWAP_CHAIN_DESC1 desc = {};
        desc.Width = width;
        desc.Height = height;
        desc.Format = s->format;
        desc.SampleDesc.Count = 1;
        desc.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT | (s->sampled ? DXGI_USAGE_SHADER_INPUT : 0);
        desc.BufferCount = IMAGES;
        desc.Scaling = DXGI_SCALING_STRETCH;
        desc.SwapEffect = DXGI_SWAP_EFFECT_FLIP_DISCARD;
        desc.AlphaMode = s->composition ? DXGI_ALPHA_MODE_PREMULTIPLIED : DXGI_ALPHA_MODE_IGNORE;
        IDXGISwapChain1* chain = nullptr;
        r = s->composition ? d->factory->CreateSwapChainForComposition(d->queue, &desc, nullptr, &chain)
                           : d->factory->CreateSwapChainForHwnd(d->queue, s->window, &desc, nullptr, nullptr, &chain);
        if (FAILED(r)) {
            return failed(s->composition ? "CreateSwapChainForComposition" : "CreateSwapChainForHwnd", r);
        }
        r = chain->QueryInterface(__uuidof(IDXGISwapChain3), reinterpret_cast<void**>(&s->chain));
        chain->Release();
        if (FAILED(r)) {
            return failed("QueryInterface(IDXGISwapChain3)", r);
        }
        if (s->composition) {
            r = attach_visual(s);
            if (FAILED(r)) {
                detach_visual(s);
                release(s->chain);
                return failed("attaching DirectComposition visual", r);
            }
        } else d->factory->MakeWindowAssociation(s->window, DXGI_MWA_NO_ALT_ENTER);
    }
    for (UINT i = 0; i < IMAGES; ++i) {
        r = s->chain->GetBuffer(i, __uuidof(ID3D12Resource), reinterpret_cast<void**>(&s->images[i]));
        if (FAILED(r)) {
            return failed("IDXGISwapChain::GetBuffer", r);
        }
    }
    return lrhi_ok_u64(lrhi_pack_size(width, height));
}

// Direct3D 12 needs no semaphore, and its images always fit: Windows stretches them if need be.
LRHI_API lean_obj_res lrhi_d3d12_acquire_image(b_lean_obj_arg, uint64_t swapchain, uint32_t) {
    Swapchain* s = reinterpret_cast<Swapchain*>(static_cast<uintptr_t>(swapchain));
    return lrhi_ok_u64(reinterpret_cast<uintptr_t>(s->images[s->chain->GetCurrentBackBufferIndex()]));
}

// Only report a measured timestamp when the statistics describe the same
// refresh as the displayed frame. Never use CPU submission time as a substitute.
static void update_display(Swapchain* s) {
    if (!s->chain) return;
    DXGI_FRAME_STATISTICS stats = {};
    if (FAILED(s->chain->GetFrameStatistics(&stats)) || stats.SyncRefreshCount != stats.PresentRefreshCount ||
        !stats.PresentCount || stats.SyncQPCTime.QuadPart <= 0) return;
    LARGE_INTEGER rate;
    if (!QueryPerformanceFrequency(&rate)) return;
    for (auto& entry : s->history.records) {
        if (entry.id == stats.PresentCount && !entry.time)
            entry.time = static_cast<uint64_t>(double(stats.SyncQPCTime.QuadPart) * 1e9 / double(rate.QuadPart));
    }
}

LRHI_API lean_obj_res lrhi_d3d12_present(b_lean_obj_arg, uint64_t swapchain, uint64_t point) {
    Swapchain* s = reinterpret_cast<Swapchain*>(static_cast<uintptr_t>(swapchain));
    update_display(s);
    const HRESULT r = s->chain->Present(s->interval, 0);
    if (FAILED(r)) return failed("Present", r);
    const auto slot = lrhi_reserve_present(&s->history, point);
    auto& entry = s->history.records[slot];
    if (r == DXGI_STATUS_OCCLUDED) entry.time = LRHI_DROPPED;
    else if (FAILED(s->chain->GetLastPresentCount(&entry.id))) entry.time = LRHI_UNSUPPORTED;
    return lean_io_result_mk_ok(lean_box(r == DXGI_STATUS_OCCLUDED));
}

LRHI_API lean_obj_res lrhi_d3d12_presented_time(b_lean_obj_arg, uint64_t swapchain, uint64_t point) {
    Swapchain* s = reinterpret_cast<Swapchain*>(static_cast<uintptr_t>(swapchain));
    update_display(s);
    return lrhi_ok_u64(lrhi_present_time(&s->history, point));
}

LRHI_API lean_obj_res lrhi_d3d12_pass_data(b_lean_obj_arg device, uint64_t point, uint32_t pass) {
    const Device* d = get(device);
    if (!point || point > d->submitted || !d->statistics) return lrhi_error("invalid submission or timing disabled");
    const uint64_t done = d->fence->GetCompletedValue();
    if (done == UINT64_MAX) return failed("pass counters", DXGI_ERROR_DEVICE_REMOVED);
    if (done < point) return lrhi_ok_bytes("", 0);
    for (UINT i = 0; i < LRHI_FRAMES; ++i) {
        if (d->frames[i].point != point || pass >= d->frames[i].passes) continue;
        PassData data;
        memcpy(&data, reinterpret_cast<const uint8_t*>(d->ticks) + passBase +
               (i * passLimit + pass) * sizeof(data), sizeof(data));
        uint64_t result[] = {d->tick_rate, data.start - d->ticks[2*i], data.end - d->ticks[2*i],
            data.samples, data.stats.IAVertices, data.stats.IAPrimitives, data.stats.VSInvocations,
            data.stats.GSPrimitives, data.stats.PSInvocations, data.stats.HSInvocations, data.stats.DSInvocations};
        return lrhi_ok_bytes(result, sizeof(result));
    }
    return lrhi_error("pass unavailable or expired");
}
