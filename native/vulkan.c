// Vulkan 1.4 shim. The loader is opened at run time, so there is no link dependency on it.
#define VK_NO_PROTOTYPES
#include "lrhi.h"

#include <stdlib.h>
#include <vulkan/vulkan_core.h>

#ifdef _WIN32
#include <windows.h>

#include <vulkan/vulkan_win32.h>
#define VK_WINDOW_EXTENSION VK_KHR_WIN32_SURFACE_EXTENSION_NAME
#else
#include <dlfcn.h>

// All that vulkan_xcb.h needs from the headers of libxcb.
typedef struct xcb_connection_t xcb_connection_t;
typedef uint32_t xcb_window_t;
typedef uint32_t xcb_visualid_t;
#include <vulkan/vulkan_xcb.h>
#include <vulkan/vulkan_wayland.h>
#define VK_WINDOW_EXTENSION VK_KHR_XCB_SURFACE_EXTENSION_NAME
#endif

#define VK_INSTANCE_FUNCTIONS(X)                                                                                       \
    X(vkDestroyInstance)                                                                                               \
    X(vkEnumeratePhysicalDevices)                                                                                      \
    X(vkGetPhysicalDeviceFormatProperties)                                                                             \
    X(vkGetPhysicalDeviceImageFormatProperties) \
    X(vkGetPhysicalDeviceProperties)                                                                                   \
    X(vkGetPhysicalDeviceFeatures2)                                                                                    \
    X(vkGetPhysicalDeviceMemoryProperties2)                                                                           \
    X(vkGetPhysicalDeviceMemoryProperties)                                                                             \
    X(vkGetPhysicalDeviceQueueFamilyProperties)                                                                        \
    X(vkEnumerateDeviceExtensionProperties)                                                                            \
    X(vkCreateDevice)                                                                                                  \
    X(vkGetDeviceProcAddr)

// These are null if the loader or the adapter does not support windows.
#define VK_SURFACE_FUNCTIONS(X)                                                                                        \
    X(vkDestroySurfaceKHR)                                                                                             \
    X(vkGetPhysicalDeviceSurfaceSupportKHR)                                                                            \
    X(vkGetPhysicalDeviceSurfaceCapabilitiesKHR)                                                                       \
    X(vkGetPhysicalDeviceSurfacePresentModesKHR) \
    X(vkGetPhysicalDeviceSurfaceFormatsKHR)

#define VK_SWAPCHAIN_FUNCTIONS(X)                                                                                      \
    X(vkCreateSwapchainKHR)                                                                                            \
    X(vkDestroySwapchainKHR)                                                                                           \
    X(vkGetSwapchainImagesKHR)                                                                                         \
    X(vkAcquireNextImageKHR)                                                                                           \
    X(vkQueuePresentKHR)

#define VK_DEVICE_FUNCTIONS(X)                                                                                         \
    X(vkDestroyDevice)                                                                                                 \
    X(vkDeviceWaitIdle)                                                                                                \
    X(vkGetDeviceQueue)                                                                                                \
    X(vkCreateSemaphore)                                                                                               \
    X(vkDestroySemaphore)                                                                                              \
    X(vkGetSemaphoreCounterValue)                                                                                      \
    X(vkWaitSemaphores)                                                                                                \
    X(vkCreateCommandPool)                                                                                             \
    X(vkDestroyCommandPool)                                                                                            \
    X(vkResetCommandPool)                                                                                              \
    X(vkAllocateCommandBuffers)                                                                                        \
    X(vkBeginCommandBuffer)                                                                                            \
    X(vkEndCommandBuffer)                                                                                              \
    X(vkCreateBuffer)                                                                                                  \
    X(vkDestroyBuffer)                                                                                                 \
    X(vkGetDeviceBufferMemoryRequirements) \
    X(vkGetBufferMemoryRequirements2)                                                                                  \
    X(vkBindBufferMemory)                                                                                              \
    X(vkCreateImage)                                                                                                   \
    X(vkDestroyImage)                                                                                                  \
    X(vkGetDeviceImageMemoryRequirements) \
    X(vkGetImageMemoryRequirements2)                                                                                   \
    X(vkBindImageMemory)                                                                                               \
    X(vkAllocateMemory)                                                                                                \
    X(vkFreeMemory)                                                                                                    \
    X(vkFlushMappedMemoryRanges)                                                                                       \
    X(vkInvalidateMappedMemoryRanges)                                                                                  \
    X(vkMapMemory)                                                                                                     \
    X(vkCreatePipelineCache)                                                                                          \
    X(vkGetPipelineCacheData)                                                                                         \
    X(vkDestroyPipelineCache)                                                                                         \
    X(vkCreateShaderModule)                                                                                            \
    X(vkDestroyShaderModule)                                                                                           \
    X(vkCreateDescriptorPool)                                                                                          \
    X(vkDestroyDescriptorPool)                                                                                         \
    X(vkResetDescriptorPool)                                                                                           \
    X(vkAllocateDescriptorSets)                                                                                        \
    X(vkUpdateDescriptorSets)                                                                                          \
    X(vkCmdBindDescriptorSets)                                                                                         \
    X(vkCreateDescriptorSetLayout)                                                                                     \
    X(vkDestroyDescriptorSetLayout)                                                                                    \
    X(vkCreatePipelineLayout)                                                                                          \
    X(vkDestroyPipelineLayout)                                                                                         \
    X(vkCreateComputePipelines)                                                                                        \
    X(vkDestroyPipeline)                                                                                               \
    X(vkCmdBindPipeline)                                                                                               \
    X(vkCmdPushConstants)                                                                                              \
    X(vkCmdPushDescriptorSet)                                                                                          \
    X(vkCmdDispatchIndirect)                                                                                           \
    X(vkCmdBindVertexBuffers)                                                                                          \
    X(vkCmdBindIndexBuffer)                                                                                            \
    X(vkCmdDrawIndirect)                                                                                               \
    X(vkCmdDrawIndexed)                                                                                                \
    X(vkCmdDrawIndexedIndirect)                                                                                        \
    X(vkCmdDispatch)                                                                                                   \
    X(vkCreateGraphicsPipelines)                                                                                       \
    X(vkCreateSampler) \
    X(vkDestroySampler) \
    X(vkCreateImageView)                                                                                               \
    X(vkDestroyImageView)                                                                                              \
    X(vkCmdBeginRendering)                                                                                             \
    X(vkCmdEndRendering)                                                                                               \
    X(vkCmdSetDepthBias)                                                                                              \
    X(vkCmdSetStencilReference)                                                                                       \
    X(vkCmdSetViewportWithCount)                                                                                       \
    X(vkCmdSetScissorWithCount)                                                                                        \
    X(vkCmdDraw)                                                                                                       \
    X(vkCmdPipelineBarrier2)                                                                                           \
    X(vkCreateQueryPool)                                                                                               \
    X(vkDestroyQueryPool)                                                                                              \
    X(vkGetQueryPoolResults)                                                                                           \
    X(vkCmdResetQueryPool)                                                                                             \
    X(vkCmdWriteTimestamp2)                                                                                            \
    X(vkCmdCopyBuffer2)                                                                                                \
    X(vkCmdCopyBufferToImage2)                                                                                         \
    X(vkCmdCopyImage2)                                                                                                 \
    X(vkCmdCopyImageToBuffer2)                                                                                         \
    X(vkQueueSubmit2)

typedef struct vk_descriptor_page {
    VkDescriptorPool pool;
    struct vk_descriptor_page* next;
} vk_descriptor_page;

typedef struct vk_frame {
    vk_descriptor_page *pools, *current;
    VkDescriptorSet* handles;
    uint32_t capacity;
    VkCommandPool pool;
    VkCommandBuffer commands;
    uint64_t point; // Timeline value of its last submission.
} vk_frame;

typedef struct vk_device {
    VkBool32 wireframe, multi_view, bc, geometry, tessellation;
    void* library;
    PFN_vkGetInstanceProcAddr vkGetInstanceProcAddr;
#define X(name) PFN_##name name;
    VK_INSTANCE_FUNCTIONS(X)
    VK_DEVICE_FUNCTIONS(X)
    VK_SURFACE_FUNCTIONS(X)
    VK_SWAPCHAIN_FUNCTIONS(X)
#undef X
    bool platform_surface, wayland_surface;
    bool surfaces;   // The instance can make surfaces.
    bool swapchains; // The device can make swapchains.
    bool swapchain_views;
    uint32_t family;
    VkInstance instance;
    VkDebugUtilsMessengerEXT messenger;
    uint64_t validation_counts[3]; // Cumulative, independent of the message ring.
    bool debug_utils, display_timing, memory_budget;
    uint8_t message_lock;
    uint64_t message_count;
    struct { uint32_t level; char text[2048]; } messages[64];
    VkPhysicalDevice physical;
    VkPhysicalDeviceMemoryProperties memory;
    VkPhysicalDeviceLimits limits;
    char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE];
    VkDevice device;
    VkPipelineCache cache;
    VkQueue queue;
    VkQueue workers[2];
    VkSemaphore timeline;
    uint64_t submitted;
    VkQueryPool times; // Two timestamps for each frame. Null unless timing is on.
    uint64_t time_mask; // The bits of a timestamp that count.
    vk_frame frames[LRHI_FRAMES];
    bool anisotropy;
    VkSampler samplers[LRHI_SAMPLERS];
    uint32_t frame; // The frame being recorded.
} vk_device;

typedef struct vk_buffer {
    VkBuffer buffer;
    VkDeviceMemory memory;
    uint64_t size;
    uint8_t* mapped;
    VkDeviceSize allocation_size;
    bool noncoherent;
} vk_buffer;

typedef struct vk_pipeline {
    lrhi_bindings bindings;
    VkPipelineBindPoint bind_point;
    VkDescriptorSetLayout* sets;
    uint32_t set_count;
    VkPipelineLayout layout;
    VkPipeline pipeline;
} vk_pipeline;

typedef struct vk_range {
    uint64_t mip, layer;
    VkImageView view;
    struct vk_range* next;
} vk_range;

typedef struct vk_texture {
    vk_range* ranges;
    VkFormat format;
    uint32_t volume;
    VkDeviceSize allocation_size;
    VkImageAspectFlags depth;
    VkImage image;
    VkDeviceMemory memory;
    uint32_t mips;
    uint32_t view_count;
    VkImageView views[]; // One for each subresource that a pass can draw to: layer * mips + mip.
} vk_texture;

enum { VK_MAX_IMAGES = 16 };

typedef struct vk_swapchain {
    lrhi_window window;
    VkFormat format, view_format;
    VkSurfaceKHR surface;
    VkPresentModeKHR mode;
    uint32_t serial;
    lrhi_present_record history[LRHI_HISTORY];
    VkSwapchainKHR swapchain;
    uint32_t count;
    vk_texture* images[VK_MAX_IMAGES]; // Without memory. The swapchain owns the VkImage.
    // Signaled by the submission that draws to the image. Acquiring the image again means that the
    // system has finished presenting it, and so has finished waiting for this.
    VkSemaphore rendered[VK_MAX_IMAGES];
    // Signaled by acquisitions. Lean chooses which one is free.
    VkSemaphore acquired[LRHI_FRAMES];
    uint32_t image; // The image being drawn to, and the semaphore of its acquisition.
    uint32_t slot;
} vk_swapchain;

static lean_external_class* vk_class;

static vk_device* vk_get(b_lean_obj_arg d) { return (vk_device*)lean_get_external_data(d); }

static lean_obj_res vk_error(const char* call, VkResult result) {
    if (result == VK_ERROR_DEVICE_LOST) return lrhi_error("LRHI device lost: Vulkan %s (VK_ERROR_DEVICE_LOST)", call);
    return lrhi_error("Vulkan: %s failed with VkResult %d", call, (int)result);
}

static void* vk_load_library(void) {
#ifdef _WIN32
    return (void*)LoadLibraryA("vulkan-1.dll");
#elif defined(__APPLE__)
    return dlopen("libvulkan.1.dylib", RTLD_NOW | RTLD_LOCAL);
#else
    return dlopen("libvulkan.so.1", RTLD_NOW | RTLD_LOCAL);
#endif
}

// Keep exactly one reference alive across enumeration and device lifetimes.
static void* vk_open_library(void) {
    static void* cached;
    void* library = __atomic_load_n(&cached, __ATOMIC_ACQUIRE);
    if (library) return library;
    library = vk_load_library();
    if (!library) return NULL;
    void* other = NULL;
    if (__atomic_compare_exchange_n(&cached, &other, library, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
        return library;
#ifdef _WIN32
    FreeLibrary((HMODULE)library);
#else
    dlclose(library);
#endif
    return other;
}

static PFN_vkGetInstanceProcAddr vk_library_entry(void* library) {
#ifdef _WIN32
    return (PFN_vkGetInstanceProcAddr)(void*)GetProcAddress((HMODULE)library, "vkGetInstanceProcAddr");
#else
    return (PFN_vkGetInstanceProcAddr)dlsym(library, "vkGetInstanceProcAddr");
#endif
}

static VKAPI_ATTR VkBool32 VKAPI_CALL vk_message(VkDebugUtilsMessageSeverityFlagBitsEXT severity,
                                                 VkDebugUtilsMessageTypeFlagsEXT types,
                                                 const VkDebugUtilsMessengerCallbackDataEXT* data, void* user) {
    (void)types;
    vk_device* d = user;
    while (__atomic_test_and_set(&d->message_lock, __ATOMIC_ACQUIRE)) {}
    const unsigned i = d->message_count++ % 64;
    d->messages[i].level = severity >= VK_DEBUG_UTILS_MESSAGE_SEVERITY_ERROR_BIT_EXT ? 2 :
                           severity >= VK_DEBUG_UTILS_MESSAGE_SEVERITY_WARNING_BIT_EXT ? 1 : 0;
    ++d->validation_counts[d->messages[i].level];
    snprintf(d->messages[i].text, sizeof d->messages[i].text, "%s", data->pMessage);
    __atomic_clear(&d->message_lock, __ATOMIC_RELEASE);
    if (severity >= VK_DEBUG_UTILS_MESSAGE_SEVERITY_WARNING_BIT_EXT)
        fprintf(stderr, "Vulkan validation: %s\n", data->pMessage);
    return VK_FALSE;
}

// Releases whatever has been created so far. Also the second half of a failed open.
static void vk_free_pools(vk_device* d, vk_frame* f) {
    while (f->pools) {
        vk_descriptor_page* page = f->pools;
        f->pools = page->next;
        d->vkDestroyDescriptorPool(d->device, page->pool, NULL);
        free(page);
    }
    free(f->handles);
}

static void vk_shutdown(vk_device* d) {
    if (d->device) {
        d->vkDeviceWaitIdle(d->device);
        for (unsigned i = 0; i < LRHI_SAMPLERS; ++i)
            if (d->samplers[i]) d->vkDestroySampler(d->device, d->samplers[i], NULL);
        for (uint32_t i = 0; i < LRHI_FRAMES; ++i) {
            vk_free_pools(d, &d->frames[i]);
            d->vkDestroyCommandPool(d->device, d->frames[i].pool, NULL);
        }
        d->vkDestroySemaphore(d->device, d->timeline, NULL);
        if (d->times) {
            d->vkDestroyQueryPool(d->device, d->times, NULL);
        }
        if (d->cache) d->vkDestroyPipelineCache(d->device, d->cache, NULL);
        d->vkDestroyDevice(d->device, NULL);
        d->device = VK_NULL_HANDLE;
    }
    if (d->instance) {
        if (d->messenger) {
            PFN_vkDestroyDebugUtilsMessengerEXT destroy = (PFN_vkDestroyDebugUtilsMessengerEXT)d->vkGetInstanceProcAddr(
                d->instance, "vkDestroyDebugUtilsMessengerEXT");
            destroy(d->instance, d->messenger, NULL);
        }
        d->vkDestroyInstance(d->instance, NULL);
        d->instance = VK_NULL_HANDLE;
    }
    // The loader stays open: unloading it is not safe with every driver.
}

static void vk_finalize(void* data) {
    vk_shutdown((vk_device*)data);
    free(data);
}

static bool vk_has_extension(const VkExtensionProperties* all, uint32_t count, const char* name) {
    for (uint32_t i = 0; i < count; ++i) {
        if (strcmp(all[i].extensionName, name) == 0) {
            return true;
        }
    }
    return false;
}

// Can the loader make surfaces for the windows of this platform?
static bool vk_supports_surfaces(vk_device* d) {
    const PFN_vkEnumerateInstanceExtensionProperties enumerate =
        (PFN_vkEnumerateInstanceExtensionProperties)d->vkGetInstanceProcAddr(NULL,
                                                                             "vkEnumerateInstanceExtensionProperties");
    uint32_t count = 0;
    if (enumerate(NULL, &count, NULL) != VK_SUCCESS) {
        return false;
    }
    VkExtensionProperties* all = calloc(count ? count : 1, sizeof *all);
    if (!all) {
        lean_internal_panic_out_of_memory();
    }
    enumerate(NULL, &count, all);
    d->debug_utils = vk_has_extension(all, count, VK_EXT_DEBUG_UTILS_EXTENSION_NAME);
    d->platform_surface = vk_has_extension(all, count, VK_WINDOW_EXTENSION);
#ifndef _WIN32
    d->wayland_surface = vk_has_extension(all, count, VK_KHR_WAYLAND_SURFACE_EXTENSION_NAME);
#endif
    const bool found = vk_has_extension(all, count, VK_KHR_SURFACE_EXTENSION_NAME) &&
                       (d->platform_surface || d->wayland_surface);
    free(all);
    return found;
}

static bool vk_supports_swapchains(vk_device* d) {
    uint32_t count = 0;
    if (d->vkEnumerateDeviceExtensionProperties(d->physical, NULL, &count, NULL) != VK_SUCCESS) {
        return false;
    }
    VkExtensionProperties* all = calloc(count ? count : 1, sizeof *all);
    if (!all) {
        lean_internal_panic_out_of_memory();
    }
    d->vkEnumerateDeviceExtensionProperties(d->physical, NULL, &count, all);
    const bool found = vk_has_extension(all, count, VK_KHR_SWAPCHAIN_EXTENSION_NAME);
    d->memory_budget = vk_has_extension(all, count, VK_EXT_MEMORY_BUDGET_EXTENSION_NAME);
    d->swapchain_views = found && vk_has_extension(all, count, VK_KHR_SWAPCHAIN_MUTABLE_FORMAT_EXTENSION_NAME);
    d->display_timing = found && vk_has_extension(all, count, VK_GOOGLE_DISPLAY_TIMING_EXTENSION_NAME);
    free(all);
    return found;
}

static lean_obj_res vk_create_instance(vk_device* d, bool validation) {
    const VkApplicationInfo application = {
        .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
        .pEngineName = "LRHI",
        .apiVersion = VK_API_VERSION_1_4,
    };
    const char* const layer = "VK_LAYER_KHRONOS_validation";
    const char* extensions[4];
    uint32_t extension_count = 0;
    d->surfaces = vk_supports_surfaces(d);
    if (validation || d->debug_utils) {
        extensions[extension_count++] = VK_EXT_DEBUG_UTILS_EXTENSION_NAME;
    }
    if (d->surfaces) {
        extensions[extension_count++] = VK_KHR_SURFACE_EXTENSION_NAME;
        if (d->platform_surface) extensions[extension_count++] = VK_WINDOW_EXTENSION;
#ifndef _WIN32
        if (d->wayland_surface) extensions[extension_count++] = VK_KHR_WAYLAND_SURFACE_EXTENSION_NAME;
#endif
    }
    const VkValidationFeatureEnableEXT sync = VK_VALIDATION_FEATURE_ENABLE_SYNCHRONIZATION_VALIDATION_EXT;
    const VkValidationFeaturesEXT features = {
        .sType = VK_STRUCTURE_TYPE_VALIDATION_FEATURES_EXT,
        .enabledValidationFeatureCount = 1,
        .pEnabledValidationFeatures = &sync,
    };
    const VkDebugUtilsMessengerCreateInfoEXT messenger = {
        .sType = VK_STRUCTURE_TYPE_DEBUG_UTILS_MESSENGER_CREATE_INFO_EXT,
        .pNext = &features,
        .messageSeverity = VK_DEBUG_UTILS_MESSAGE_SEVERITY_INFO_BIT_EXT |
            VK_DEBUG_UTILS_MESSAGE_SEVERITY_WARNING_BIT_EXT | VK_DEBUG_UTILS_MESSAGE_SEVERITY_ERROR_BIT_EXT,
        .messageType = VK_DEBUG_UTILS_MESSAGE_TYPE_VALIDATION_BIT_EXT,
        .pfnUserCallback = vk_message,
        .pUserData = d,
    };
    const VkInstanceCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
        .pNext = validation ? &messenger : NULL,
        .pApplicationInfo = &application,
        .enabledLayerCount = validation ? 1 : 0,
        .ppEnabledLayerNames = &layer,
        .enabledExtensionCount = extension_count,
        .ppEnabledExtensionNames = extensions,
    };
    const PFN_vkCreateInstance create = (PFN_vkCreateInstance)d->vkGetInstanceProcAddr(NULL, "vkCreateInstance");
    VkResult r = create(&info, NULL, &d->instance);
    if (r != VK_SUCCESS) {
        return vk_error("vkCreateInstance", r);
    }
#define X(name) d->name = (PFN_##name)d->vkGetInstanceProcAddr(d->instance, #name);
    VK_INSTANCE_FUNCTIONS(X)
    VK_SURFACE_FUNCTIONS(X)
#undef X
    if (validation) {
        PFN_vkCreateDebugUtilsMessengerEXT create_messenger =
            (PFN_vkCreateDebugUtilsMessengerEXT)d->vkGetInstanceProcAddr(d->instance, "vkCreateDebugUtilsMessengerEXT");
        VkDebugUtilsMessengerCreateInfoEXT own = messenger;
        own.pNext = NULL;
        r = create_messenger(d->instance, &own, NULL, &d->messenger);
        if (r != VK_SUCCESS) {
            return vk_error("vkCreateDebugUtilsMessengerEXT", r);
        }
    }
    return NULL;
}

// Higher is better, and zero means unusable. `family` receives a graphics and compute family.
static int vk_score(vk_device* d, VkPhysicalDevice physical, bool allow_software, uint32_t* family) {
    VkPhysicalDeviceProperties properties;
    d->vkGetPhysicalDeviceProperties(physical, &properties);
    if (properties.apiVersion < VK_API_VERSION_1_4) {
        return 0;
    }
    if (properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_CPU && !allow_software) {
        return 0;
    }
    VkQueueFamilyProperties families[16];
    uint32_t count = 16;
    d->vkGetPhysicalDeviceQueueFamilyProperties(physical, &count, families);
    const VkQueueFlags needed = VK_QUEUE_GRAPHICS_BIT | VK_QUEUE_COMPUTE_BIT;
    uint32_t i = 0;
    while (i < count && (families[i].queueFlags & needed) != needed) {
        ++i;
    }
    if (i == count) {
        return 0;
    }
    *family = i;
    switch (properties.deviceType) {
        case VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU: return 4;
        case VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU: return 3;
        case VK_PHYSICAL_DEVICE_TYPE_CPU: return 1;
        default: return 2;
    }
}

static VkResult vk_adapters(vk_device* d, uint32_t* count, VkPhysicalDevice** devices) {
    for (;;) {
        VkResult r = d->vkEnumeratePhysicalDevices(d->instance, count, NULL);
        if (r != VK_SUCCESS || !*count) return r;
        VkPhysicalDevice* list = calloc(*count, sizeof *list);
        if (!list) return VK_ERROR_OUT_OF_HOST_MEMORY;
        r = d->vkEnumeratePhysicalDevices(d->instance, count, list);
        if (r == VK_SUCCESS) {
            *devices = list;
            return r;
        }
        free(list);
        if (r != VK_INCOMPLETE) return r;
    }
}

static lean_obj_res vk_create_device(vk_device* d, bool allow_software, uint32_t index) {
    VkPhysicalDevice* physicals = NULL;
    uint32_t count = 0;
    VkResult r = vk_adapters(d, &count, &physicals);
    if (r != VK_SUCCESS) {
        return vk_error("vkEnumeratePhysicalDevices", r);
    }
    int best = 0;
    uint32_t family = 0;
    for (uint32_t i = 0; i < count; ++i) {
        if (index && index != i + 1) continue;
        uint32_t candidate = 0;
        const int score = vk_score(d, physicals[i], allow_software, &candidate);
        if (score > best) {
            best = score;
            family = candidate;
            d->physical = physicals[i];
        }
    }
    free(physicals);
    if (best == 0) {
        if (index) return lrhi_error("Vulkan: requested adapter %u unavailable or incompatible", index);
        return lrhi_error("Vulkan: none of the %u adapters supports Vulkan 1.4%s", count,
                          allow_software ? "" : " in hardware");
    }
    VkPhysicalDeviceProperties properties;
    d->vkGetPhysicalDeviceProperties(d->physical, &properties);
    memcpy(d->name, properties.deviceName, sizeof d->name);
    d->limits = properties.limits;
    d->vkGetPhysicalDeviceMemoryProperties(d->physical, &d->memory);

    // Keep all queues in one family so images never require ownership transfers.
    VkQueueFamilyProperties families[16];
    uint32_t familyCount = 16;
    d->vkGetPhysicalDeviceQueueFamilyProperties(d->physical, &familyCount, families);
    const uint32_t countQueues = families[family].queueCount < 3 ? families[family].queueCount : 3;
    const float priorities[] = {1.0f, 1.0f, 1.0f};
    const VkDeviceQueueCreateInfo queue = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = family,
        .queueCount = countQueues,
        .pQueuePriorities = priorities,
    };
    // Slang subtracts the base vertex from the vertex number, which takes shaderDrawParameters.
    // Vulkan 1.4 does not promise it.
    VkPhysicalDeviceVulkan11Features features11 = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_1_FEATURES,
    };
    VkPhysicalDeviceFeatures2 supported = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2,
        .pNext = &features11,
    };
    d->vkGetPhysicalDeviceFeatures2(d->physical, &supported);
    if (!features11.shaderDrawParameters) {
        return lrhi_error("Vulkan: %s lacks the feature shaderDrawParameters", d->name);
    }
    features11 = (VkPhysicalDeviceVulkan11Features) {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_1_FEATURES,
        .shaderDrawParameters = VK_TRUE,
    };
    // Vulkan 1.4 requires all of the other features, so there is nothing to query.
    VkPhysicalDeviceVulkan14Features features14 = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_4_FEATURES,
        .pNext = &features11,
        .pushDescriptor = VK_TRUE,
    };
    VkPhysicalDeviceVulkan13Features features13 = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
        .pNext = &features14,
        .synchronization2 = VK_TRUE,
        .dynamicRendering = VK_TRUE,
        .maintenance4 = VK_TRUE,
    };
    const VkPhysicalDeviceVulkan12Features features12 = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,
        .pNext = &features13,
        .scalarBlockLayout = VK_TRUE, // Shaders lay out their data by Direct3D's rules.
        .timelineSemaphore = VK_TRUE,
    };
    const char* extensions[4];
    uint32_t extension_count = 0;
    d->swapchains = vk_supports_swapchains(d) && d->surfaces;
    if (d->swapchains) extensions[extension_count++] = VK_KHR_SWAPCHAIN_EXTENSION_NAME;
    if (d->swapchains && d->swapchain_views) extensions[extension_count++] = VK_KHR_SWAPCHAIN_MUTABLE_FORMAT_EXTENSION_NAME;
    if (d->swapchains && d->display_timing) extensions[extension_count++] = VK_GOOGLE_DISPLAY_TIMING_EXTENSION_NAME;
    if (d->memory_budget) extensions[extension_count++] = VK_EXT_MEMORY_BUDGET_EXTENSION_NAME;
    d->family = family;
    d->geometry = supported.features.geometryShader;
    d->tessellation = supported.features.tessellationShader;
    d->wireframe = supported.features.fillModeNonSolid;
    d->multi_view = supported.features.multiViewport;
    d->anisotropy = supported.features.samplerAnisotropy;
    d->bc = supported.features.textureCompressionBC;
    const VkPhysicalDeviceFeatures enabled = {.geometryShader = d->geometry, .tessellationShader = d->tessellation, .fillModeNonSolid = d->wireframe, .multiViewport = d->multi_view,
                                               .drawIndirectFirstInstance = supported.features.drawIndirectFirstInstance,
                                               .textureCompressionBC = d->bc, .samplerAnisotropy = d->anisotropy};
    const VkDeviceCreateInfo info = {
        .pEnabledFeatures = &enabled,
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .pNext = &features12,
        .queueCreateInfoCount = 1,
        .pQueueCreateInfos = &queue,
        .enabledExtensionCount = extension_count,
        .ppEnabledExtensionNames = extensions,
    };
    VkDevice device = VK_NULL_HANDLE;
    r = d->vkCreateDevice(d->physical, &info, NULL, &device);
    if (r != VK_SUCCESS) {
        return vk_error("vkCreateDevice", r);
    }
    d->device = device;
#define X(name) d->name = (PFN_##name)d->vkGetDeviceProcAddr(d->device, #name);
    VK_DEVICE_FUNCTIONS(X)
    VK_SWAPCHAIN_FUNCTIONS(X)
#undef X
    d->vkGetDeviceQueue(d->device, family, 0, &d->queue);
    for (uint32_t i = 0; i < 2; ++i)
        d->vkGetDeviceQueue(d->device, family, (i + 1) % countQueues, &d->workers[i]);
    const VkPipelineCacheCreateInfo cache = {.sType = VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO};
    r = d->vkCreatePipelineCache(d->device, &cache, NULL, &d->cache);
    if (r != VK_SUCCESS) return vk_error("vkCreatePipelineCache", r);

    const VkSemaphoreTypeCreateInfo timeline = {
        .sType = VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO,
        .semaphoreType = VK_SEMAPHORE_TYPE_TIMELINE,
    };
    const VkSemaphoreCreateInfo semaphore = {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, .pNext = &timeline};
    r = d->vkCreateSemaphore(d->device, &semaphore, NULL, &d->timeline);
    if (r != VK_SUCCESS) {
        return vk_error("vkCreateSemaphore", r);
    }
    for (uint32_t i = 0; i < LRHI_FRAMES; ++i) {
        const VkCommandPoolCreateInfo pool = {
            .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
            .queueFamilyIndex = family,
        };
        r = d->vkCreateCommandPool(d->device, &pool, NULL, &d->frames[i].pool);
        if (r != VK_SUCCESS) {
            return vk_error("vkCreateCommandPool", r);
        }
        const VkCommandBufferAllocateInfo commands = {
            .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            .commandPool = d->frames[i].pool,
            .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
            .commandBufferCount = 1,
        };
        r = d->vkAllocateCommandBuffers(d->device, &commands, &d->frames[i].commands);
        if (r != VK_SUCCESS) {
            return vk_error("vkAllocateCommandBuffers", r);
        }
    }
    return NULL;
}

static lean_obj_res vk_open_instance(bool validation, vk_device** out) {
    void* library = vk_open_library();
    if (!library) {
        return lrhi_error("Vulkan: the Vulkan loader is not installed");
    }
    vk_device* d = calloc(1, sizeof *d);
    if (!d) {
        lean_internal_panic_out_of_memory();
    }
    d->library = library;
    d->vkGetInstanceProcAddr = vk_library_entry(library);
    lean_obj_res error = d->vkGetInstanceProcAddr ? vk_create_instance(d, validation)
                                                  : lrhi_error("Vulkan: the loader has no vkGetInstanceProcAddr");
    if (error) {
        vk_finalize(d);
        return error;
    }
    *out = d;
    return NULL;
}

LRHI_API lean_obj_res lrhi_vk_enumerate(void) {
    vk_device* d = NULL;
    lean_obj_res error = vk_open_instance(false, &d);
    if (error) return error;
    VkPhysicalDevice* devices = NULL;
    uint32_t count = 0;
    VkResult r = vk_adapters(d, &count, &devices);
    if (r != VK_SUCCESS) {
        vk_finalize(d);
        return vk_error("vkEnumeratePhysicalDevices", r);
    }
    lean_object* names = lean_mk_empty_array();
    for (uint32_t i = 0; i < count; ++i) {
        VkPhysicalDeviceProperties p;
        d->vkGetPhysicalDeviceProperties(devices[i], &p);
        names = lean_array_push(names, lean_mk_string(p.deviceName));
    }
    free(devices);
    vk_finalize(d);
    return lean_io_result_mk_ok(names);
}

LRHI_API lean_obj_res lrhi_vk_capabilities(b_lean_obj_arg device) {
    vk_device* d = vk_get(device);
    uint32_t extent = d->limits.maxImageDimension2D;
    uint32_t views = d->multi_view ? d->limits.maxViewports : 1;
    return lrhi_ok_u32((extent > 16384 ? 16384 : extent) | ((views > 16 ? 16 : views) << 16) |
                       (d->wireframe ? 1u << 24 : 0) | (d->swapchains ? 1u << 25 : 0));
}

static uint32_t vk_format_samples(vk_device* d, VkFormat fmt, VkImageUsageFlags usage) {
    VkImageFormatProperties props;
    VkResult r = d->vkGetPhysicalDeviceImageFormatProperties(d->physical, fmt, VK_IMAGE_TYPE_2D,
                                                            VK_IMAGE_TILING_OPTIMAL, usage, 0, &props);
    return r == VK_SUCCESS ? props.sampleCounts & 15u : 0;
}

static bool vk_color_views(vk_device* d, VkFormat format) {
    VkFormat pair[2];
    if (format == VK_FORMAT_R8G8B8A8_UNORM || format == VK_FORMAT_R8G8B8A8_SRGB) {
        pair[0] = VK_FORMAT_R8G8B8A8_UNORM;
        pair[1] = VK_FORMAT_R8G8B8A8_SRGB;
    } else if (format == VK_FORMAT_B8G8R8A8_UNORM || format == VK_FORMAT_B8G8R8A8_SRGB) {
        pair[0] = VK_FORMAT_B8G8R8A8_UNORM;
        pair[1] = VK_FORMAT_B8G8R8A8_SRGB;
    } else return false;
    const VkImageUsageFlags usage = VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT |
                                    VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT;
    for (unsigned i = 0; i < 2; ++i) {
        VkImageFormatProperties props;
        if (d->vkGetPhysicalDeviceImageFormatProperties(d->physical, pair[i], VK_IMAGE_TYPE_2D,
                VK_IMAGE_TILING_OPTIMAL, usage, VK_IMAGE_CREATE_MUTABLE_FORMAT_BIT, &props) != VK_SUCCESS ||
            !(props.sampleCounts & VK_SAMPLE_COUNT_1_BIT)) return false;
    }
    return true;
}

LRHI_API lean_obj_res lrhi_vk_format_properties(b_lean_obj_arg device, uint32_t fmt) {
    vk_device* d = vk_get(device);
    if (fmt == VK_FORMAT_BC1_RGBA_UNORM_BLOCK && !d->bc) return lrhi_ok_u32(0);
    if (fmt == VK_FORMAT_D32_SFLOAT || fmt == VK_FORMAT_D32_SFLOAT_S8_UINT) {
        uint32_t mask = vk_format_samples(d, (VkFormat)fmt, VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT);
        mask &= d->limits.framebufferDepthSampleCounts;
        if (fmt == VK_FORMAT_D32_SFLOAT_S8_UINT) mask &= d->limits.framebufferStencilSampleCounts;
        if (fmt == VK_FORMAT_D32_SFLOAT &&
            (vk_format_samples(d, (VkFormat)fmt, VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT |
                                                VK_IMAGE_USAGE_SAMPLED_BIT) & 1)) mask |= 16;
        return lrhi_ok_u32(mask);
    }
    const VkImageUsageFlags usage = VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT |
                                    VK_IMAGE_USAGE_SAMPLED_BIT;
    uint32_t mask = vk_format_samples(d, (VkFormat)fmt, usage | VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT) &
                    d->limits.framebufferColorSampleCounts;
    if (vk_color_views(d, (VkFormat)fmt)) mask |= LRHI_FORMAT_VIEWS;
    if (vk_format_samples(d, (VkFormat)fmt, usage) & 1) mask |= 16;
    if (vk_format_samples(d, (VkFormat)fmt, usage | VK_IMAGE_USAGE_STORAGE_BIT) & 1) mask |= 32;
    return lrhi_ok_u32(mask);
}

LRHI_API lean_obj_res lrhi_vk_open(uint8_t validation, uint8_t allow_software, uint32_t index) {
    vk_device* d = NULL;
    lean_obj_res error = vk_open_instance(validation, &d);
    if (error) return error;
    error = vk_create_device(d, allow_software, index);
    if (error) {
        vk_finalize(d);
        return error;
    }
    if (!vk_class) {
        vk_class = lean_register_external_class(vk_finalize, lrhi_no_children);
    }
    return lean_io_result_mk_ok(lean_alloc_external(vk_class, d));
}

static uint64_t vk_local_total(const VkPhysicalDeviceMemoryProperties* props, const VkDeviceSize* values) {
    uint64_t total = 0;
    for (uint32_t i = 0; i < props->memoryHeapCount; ++i)
        if (props->memoryHeaps[i].flags & VK_MEMORY_HEAP_DEVICE_LOCAL_BIT) total += values[i];
    return total;
}

LRHI_API lean_obj_res lrhi_vk_memory_info(b_lean_obj_arg device, uint64_t n, uint32_t field) {
    vk_device* d = vk_get(device);
    if (field == 2) return lrhi_ok_u64(((vk_buffer*)(uintptr_t)n)->allocation_size);
    if (field == 3) return lrhi_ok_u64(((vk_texture*)(uintptr_t)n)->allocation_size);
    if (!d->memory_budget) return lrhi_ok_u64(0);
    VkPhysicalDeviceMemoryBudgetPropertiesEXT budget = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MEMORY_BUDGET_PROPERTIES_EXT};
    VkPhysicalDeviceMemoryProperties2 props = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MEMORY_PROPERTIES_2, .pNext = &budget};
    d->vkGetPhysicalDeviceMemoryProperties2(d->physical, &props);
    return lrhi_ok_u64(vk_local_total(&props.memoryProperties, field ? budget.heapUsage : budget.heapBudget));
}

LRHI_API lean_obj_res lrhi_vk_adapter_name(b_lean_obj_arg device) {
    return lean_io_result_mk_ok(lean_mk_string(vk_get(device)->name));
}

LRHI_API lean_obj_res lrhi_vk_debug_label(b_lean_obj_arg device, uint32_t kind, b_lean_obj_arg label) {
    vk_device* d = vk_get(device);
    if (!d->debug_utils) return lrhi_ok();
    VkCommandBuffer cmd = d->frames[d->frame].commands;
    const VkDebugUtilsLabelEXT info = {.sType = VK_STRUCTURE_TYPE_DEBUG_UTILS_LABEL_EXT,
                                       .pLabelName = lean_string_cstr(label)};
    PFN_vkCmdBeginDebugUtilsLabelEXT begin =
        (PFN_vkCmdBeginDebugUtilsLabelEXT)d->vkGetDeviceProcAddr(d->device, "vkCmdBeginDebugUtilsLabelEXT");
    PFN_vkCmdEndDebugUtilsLabelEXT end =
        (PFN_vkCmdEndDebugUtilsLabelEXT)d->vkGetDeviceProcAddr(d->device, "vkCmdEndDebugUtilsLabelEXT");
    PFN_vkCmdInsertDebugUtilsLabelEXT insert =
        (PFN_vkCmdInsertDebugUtilsLabelEXT)d->vkGetDeviceProcAddr(d->device, "vkCmdInsertDebugUtilsLabelEXT");
    if (kind == 0 && begin && end) begin(cmd, &info);
    if (kind == 1 && begin && end) end(cmd);
    if (kind == 2 && insert) insert(cmd, &info);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_diagnostics(b_lean_obj_arg device, uint32_t severity) {
    vk_device* d = vk_get(device);
    lean_object* result = lean_mk_empty_array();
    while (__atomic_test_and_set(&d->message_lock, __ATOMIC_ACQUIRE)) {}
    for (uint64_t n = d->message_count > 64 ? d->message_count - 64 : 0; n < d->message_count; ++n) {
        if (d->messages[n % 64].level == severity)
            result = lean_array_push(result, lean_mk_string(d->messages[n % 64].text));
    }
    __atomic_clear(&d->message_lock, __ATOMIC_RELEASE);
    return lean_io_result_mk_ok(result);
}

static uint32_t vk_validation_snapshot(vk_device* d, uint64_t counts[3]) {
    if (!d->messenger) return LRHI_VALIDATION_OFF;
    while (__atomic_test_and_set(&d->message_lock, __ATOMIC_ACQUIRE)) {}
    memcpy(counts, d->validation_counts, sizeof d->validation_counts);
    __atomic_clear(&d->message_lock, __ATOMIC_RELEASE);
    return LRHI_VALIDATION_SUPPORTED;
}

LRHI_API lean_obj_res lrhi_vk_validation_report(b_lean_obj_arg device) {
    uint64_t counts[3] = {0};
    const uint32_t status = vk_validation_snapshot(vk_get(device), counts);
    return lrhi_ok_validation(status, counts, 0);
}

LRHI_API lean_obj_res lrhi_vk_close(b_lean_obj_arg device) {
    vk_shutdown(vk_get(device));
    return lrhi_ok();
}

// Returns the first memory type with all `required` flags, preferring one with `preferred`.
static uint32_t vk_memory_type(const vk_device* d, uint32_t allowed, VkMemoryPropertyFlags required,
                               VkMemoryPropertyFlags preferred) {
    for (int pass = 0; pass < 2; ++pass) {
        const VkMemoryPropertyFlags flags = pass == 0 ? required | preferred : required;
        for (uint32_t i = 0; i < d->memory.memoryTypeCount; ++i) {
            if ((allowed >> i & 1) && (d->memory.memoryTypes[i].propertyFlags & flags) == flags) {
                return i;
            }
        }
    }
    return UINT32_MAX;
}

static VkResult vk_allocate(vk_device* d, VkMemoryRequirements needs, uint32_t kind, VkDeviceMemory* memory,
                            bool* noncoherent, const VkMemoryDedicatedAllocateInfo* dedicated) {
    const VkMemoryPropertyFlags host = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    uint32_t type =
        kind == LRHI_MEMORY_GPU ? vk_memory_type(d, needs.memoryTypeBits, 0, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT)
        : kind == LRHI_MEMORY_UPLOAD
            ? vk_memory_type(d, needs.memoryTypeBits, host, 0)
            : vk_memory_type(d, needs.memoryTypeBits, host, VK_MEMORY_PROPERTY_HOST_CACHED_BIT);
    if (type == UINT32_MAX && noncoherent && kind != LRHI_MEMORY_GPU) {
        type = vk_memory_type(d, needs.memoryTypeBits, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT,
                              kind == LRHI_MEMORY_READBACK ? VK_MEMORY_PROPERTY_HOST_CACHED_BIT : 0);
        *noncoherent = true;
    }
    if (type == UINT32_MAX) {
        return VK_ERROR_FEATURE_NOT_PRESENT;
    }
    const VkMemoryAllocateInfo info = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .pNext = dedicated,
        .allocationSize = needs.size,
        .memoryTypeIndex = type,
    };
    return d->vkAllocateMemory(d->device, &info, NULL, memory);
}

static void vk_free_buffer(vk_device* d, vk_buffer* b) {
    d->vkDestroyBuffer(d->device, b->buffer, NULL);
    d->vkFreeMemory(d->device, b->memory, NULL); // Also unmaps it.
    free(b);
}

LRHI_API lean_obj_res lrhi_vk_create_heap(b_lean_obj_arg device, uint64_t pool, uint64_t size) {
    vk_device* d = vk_get(device);
    const VkMemoryAllocateInfo info = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = size, .memoryTypeIndex = (uint32_t)(pool >> 1)};
    VkDeviceMemory memory;
    VkResult r = d->vkAllocateMemory(d->device, &info, NULL, &memory);
    return r == VK_SUCCESS ? lrhi_ok_u64((uint64_t)(uintptr_t)memory) : vk_error("vkAllocateMemory", r);
}

LRHI_API lean_obj_res lrhi_vk_destroy_heap(b_lean_obj_arg device, uint64_t heap) {
    vk_device* d = vk_get(device);
    d->vkFreeMemory(d->device, (VkDeviceMemory)(uintptr_t)heap, NULL);
    return lrhi_ok();
}

static lean_obj_res vk_allocate_buffer(b_lean_obj_arg device, uint64_t size, uint32_t kind, uint64_t placement, uint64_t offset, bool query) {
    vk_device* d = vk_get(device);
    vk_buffer* b = calloc(1, sizeof *b);
    if (!b) {
        lean_internal_panic_out_of_memory();
    }
    b->size = size;
    VkBufferUsageFlags usage = VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT;
    if (kind != LRHI_MEMORY_READBACK) {
        usage |= VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT | VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                 VK_BUFFER_USAGE_INDEX_BUFFER_BIT | VK_BUFFER_USAGE_VERTEX_BUFFER_BIT |
                 VK_BUFFER_USAGE_INDIRECT_BUFFER_BIT;
    }
    const VkBufferCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = size,
        .usage = usage,
    };
    if (query) {
        VkMemoryDedicatedRequirements dedicated = {.sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS};
        VkMemoryRequirements2 req = {.sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &dedicated};
        const VkDeviceBufferMemoryRequirements input = {
            .sType = VK_STRUCTURE_TYPE_DEVICE_BUFFER_MEMORY_REQUIREMENTS, .pCreateInfo = &info};
        d->vkGetDeviceBufferMemoryRequirements(d->device, &input, &req);
        free(b);
        const uint32_t type = vk_memory_type(d, req.memoryRequirements.memoryTypeBits, 0,
                                             VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
        if (type == UINT32_MAX) return lrhi_error("Vulkan: incompatible memory type");
        return lrhi_ok_needs(req.memoryRequirements.size, req.memoryRequirements.alignment,
                             ((uint64_t)type << 1) | 0, dedicated.requiresDedicatedAllocation || dedicated.prefersDedicatedAllocation);
    }
    const char* call = "vkCreateBuffer";
    VkResult r = d->vkCreateBuffer(d->device, &info, NULL, &b->buffer);
    if (r == VK_SUCCESS) {
        VkMemoryDedicatedRequirements dedicated = {.sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS};
        VkMemoryRequirements2 req = {.sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &dedicated};
        const VkBufferMemoryRequirementsInfo2 input = {
            .sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_REQUIREMENTS_INFO_2, .buffer = b->buffer};
        d->vkGetBufferMemoryRequirements2(d->device, &input, &req);
        call = "vkAllocateMemory";
        b->allocation_size = req.memoryRequirements.size;
        const VkMemoryDedicatedAllocateInfo owner = {
            .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO, .buffer = b->buffer};
        if (!placement) r = vk_allocate(d, req.memoryRequirements, kind, &b->memory, &b->noncoherent,
            dedicated.requiresDedicatedAllocation || dedicated.prefersDedicatedAllocation ? &owner : NULL);
    }
    if (r == VK_SUCCESS) {
        call = "vkBindBufferMemory";
        r = d->vkBindBufferMemory(d->device, b->buffer, placement ? (VkDeviceMemory)(uintptr_t)placement : b->memory, offset);
    }
    if (r == VK_SUCCESS && kind != LRHI_MEMORY_GPU) {
        call = "vkMapMemory";
        r = d->vkMapMemory(d->device, b->memory, 0, VK_WHOLE_SIZE, 0, (void**)&b->mapped);
    }
    if (r != VK_SUCCESS) {
        vk_free_buffer(d, b);
        return vk_error(call, r);
    }
    return lrhi_ok_u64((uint64_t)(uintptr_t)b);
}

LRHI_API lean_obj_res lrhi_vk_buffer_needs(b_lean_obj_arg device, uint64_t size, uint32_t kind) {
    return vk_allocate_buffer(device, size, kind, 0, 0, true);
}

LRHI_API lean_obj_res lrhi_vk_create_buffer(b_lean_obj_arg device, uint64_t size, uint32_t kind, uint64_t heap, uint64_t offset) {
    return vk_allocate_buffer(device, size, kind, heap, offset, false);
}

LRHI_API lean_obj_res lrhi_vk_destroy_buffer(b_lean_obj_arg device, uint64_t buffer) {
    vk_free_buffer(vk_get(device), (vk_buffer*)(uintptr_t)buffer);
    return lrhi_ok();
}

// Each buffer owns its allocation. Expansion to atom boundaries cannot touch another buffer.
static VkResult vk_sync_range(vk_device* d, vk_buffer* b, uint64_t offset, uint64_t size, bool write) {
    if (!b->noncoherent || !size) return VK_SUCCESS;
    const VkDeviceSize atom = d->limits.nonCoherentAtomSize;
    const VkDeviceSize start = offset - offset % atom;
    const VkDeviceSize end = offset + size;
    const VkDeviceSize padding = (atom - end % atom) % atom;
    const VkMappedMemoryRange range = {
        .sType = VK_STRUCTURE_TYPE_MAPPED_MEMORY_RANGE,
        .memory = b->memory,
        .offset = start,
        .size = padding > b->allocation_size - end ? VK_WHOLE_SIZE : end + padding - start,
    };
    return write ? d->vkFlushMappedMemoryRanges(d->device, 1, &range)
                 : d->vkInvalidateMappedMemoryRanges(d->device, 1, &range);
}

LRHI_API lean_obj_res lrhi_vk_write_buffer(b_lean_obj_arg device, uint64_t buffer, uint64_t offset,
                                           b_lean_obj_arg data) {
    vk_buffer* b = (vk_buffer*)(uintptr_t)buffer;
    memcpy(b->mapped + offset, lean_sarray_cptr(data), lean_sarray_size(data));
    VkResult r = vk_sync_range(vk_get(device), b, offset, lean_sarray_size(data), true);
    return r == VK_SUCCESS ? lrhi_ok() : vk_error("vkFlushMappedMemoryRanges", r);
}

LRHI_API lean_obj_res lrhi_vk_read_buffer(b_lean_obj_arg device, uint64_t buffer, uint64_t offset, uint64_t size) {
    vk_buffer* b = (vk_buffer*)(uintptr_t)buffer;
    VkResult r = vk_sync_range(vk_get(device), b, offset, size, false);
    return r == VK_SUCCESS ? lrhi_ok_bytes(b->mapped + offset, size) : vk_error("vkInvalidateMappedMemoryRanges", r);
}

static VkResult vk_range_view(vk_device* d, vk_texture* t, uint64_t mip, uint64_t layer, VkImageView* out) {
    for (vk_range* v = t->ranges; v; v = v->next) {
        if (v->mip == mip && v->layer == layer) {
            *out = v->view;
            return VK_SUCCESS;
        }
    }
    const uint32_t shape = mip >> 56;
    const VkImageViewCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .image = t->image,
        .format = lrhi_view_format(mip) ? (VkFormat)lrhi_view_format(mip) : t->format,
        .viewType = shape == 1 ? VK_IMAGE_VIEW_TYPE_2D_ARRAY : shape == 2 ? VK_IMAGE_VIEW_TYPE_CUBE :
                    shape == 3 ? VK_IMAGE_VIEW_TYPE_3D : VK_IMAGE_VIEW_TYPE_2D,
        .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, lrhi_view_mip(mip), (uint32_t)(layer >> 32),
                             (uint32_t)layer, (uint32_t)((mip >> 32) & 0xffffff)},
    };
    vk_range* v = calloc(1, sizeof *v);
    if (!v) return VK_ERROR_OUT_OF_HOST_MEMORY;
    VkResult result = d->vkCreateImageView(d->device, &info, NULL, &v->view);
    if (result != VK_SUCCESS) { free(v); return result; }
    v->mip = mip;
    v->layer = layer;
    v->next = t->ranges;
    t->ranges = v;
    *out = v->view;
    return VK_SUCCESS;
}

static void vk_free_views(vk_device* d, vk_texture* t) {
    while (t->ranges) {
        vk_range* v = t->ranges;
        t->ranges = v->next;
        d->vkDestroyImageView(d->device, v->view, NULL);
        free(v);
    }
    for (uint32_t i = 0; i < t->view_count; ++i) {
        d->vkDestroyImageView(d->device, t->views[i], NULL);
    }
}

static void vk_free_texture(vk_device* d, vk_texture* t) {
    vk_free_views(d, t);
    d->vkDestroyImage(d->device, t->image, NULL);
    d->vkFreeMemory(d->device, t->memory, NULL);
    free(t);
}

static lean_obj_res vk_allocate_texture(b_lean_obj_arg device, uint32_t format, uint32_t width, uint32_t height,
                                             uint32_t mips, uint32_t layers, uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format, uint64_t placement, uint64_t offset, bool query) {
    vk_device* d = vk_get(device);
    if (format == VK_FORMAT_BC1_RGBA_UNORM_BLOCK && !d->bc) return lrhi_error("BC1 unsupported");
    // Individual mips first, then one full chain per layer.
    const uint32_t view_count = mips * layers + (mips > 1 ? layers : 0);
    vk_texture* t = calloc(1, sizeof *t + view_count * sizeof(VkImageView));
    if (!t) {
        lean_internal_panic_out_of_memory();
    }
    t->format = (VkFormat)format;
    t->volume = volume;
    t->mips = mips;
    t->view_count = view_count;
    t->depth = format == VK_FORMAT_D32_SFLOAT_S8_UINT ? VK_IMAGE_ASPECT_DEPTH_BIT | VK_IMAGE_ASPECT_STENCIL_BIT :
               format == VK_FORMAT_D32_SFLOAT ? VK_IMAGE_ASPECT_DEPTH_BIT : 0;
    const VkFormat pair[] = {(VkFormat)format, (VkFormat)view_format};
    const VkImageFormatListCreateInfo formats = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_FORMAT_LIST_CREATE_INFO, .viewFormatCount = 2, .pViewFormats = pair,
    };
    const VkImageCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO,
        .pNext = view_format ? &formats : NULL,
        .flags = (layers >= 6 && width == height ? VK_IMAGE_CREATE_CUBE_COMPATIBLE_BIT : 0) |
                 (view_format ? VK_IMAGE_CREATE_MUTABLE_FORMAT_BIT : 0),
        .imageType = volume > 1 ? VK_IMAGE_TYPE_3D : VK_IMAGE_TYPE_2D,
        .format = (VkFormat)format,
        .extent = {width, height, volume},
        .mipLevels = mips,
        .arrayLayers = layers,
        .samples = (VkSampleCountFlagBits)samples,
        .tiling = VK_IMAGE_TILING_OPTIMAL,
        .usage = t->depth ? VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT |
                    (format == VK_FORMAT_D32_SFLOAT && samples == 1 ? VK_IMAGE_USAGE_SAMPLED_BIT : 0) :
                 VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT | VK_IMAGE_USAGE_SAMPLED_BIT |
                 (storage ? VK_IMAGE_USAGE_STORAGE_BIT : 0) | (render_target ? VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT : 0),
    };
    if (query) {
        VkMemoryDedicatedRequirements dedicated = {.sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS};
        VkMemoryRequirements2 req = {.sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &dedicated};
        const VkDeviceImageMemoryRequirements input = {
            .sType = VK_STRUCTURE_TYPE_DEVICE_IMAGE_MEMORY_REQUIREMENTS, .pCreateInfo = &info};
        d->vkGetDeviceImageMemoryRequirements(d->device, &input, &req);
        free(t);
        const uint32_t type = vk_memory_type(d, req.memoryRequirements.memoryTypeBits, 0,
                                             VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
        if (type == UINT32_MAX) return lrhi_error("Vulkan: incompatible memory type");
        return lrhi_ok_needs(req.memoryRequirements.size, req.memoryRequirements.alignment,
                             ((uint64_t)type << 1) | 1, dedicated.requiresDedicatedAllocation || dedicated.prefersDedicatedAllocation);
    }
    const char* call = "vkCreateImage";
    VkResult r = d->vkCreateImage(d->device, &info, NULL, &t->image);
    if (r == VK_SUCCESS) {
        VkMemoryDedicatedRequirements dedicated = {.sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS};
        VkMemoryRequirements2 req = {.sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &dedicated};
        const VkImageMemoryRequirementsInfo2 input = {
            .sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_REQUIREMENTS_INFO_2, .image = t->image};
        d->vkGetImageMemoryRequirements2(d->device, &input, &req);
        t->allocation_size = req.memoryRequirements.size;
        call = "vkAllocateMemory";
        const VkMemoryDedicatedAllocateInfo owner = {
            .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO, .image = t->image};
        if (!placement) r = vk_allocate(d, req.memoryRequirements, LRHI_MEMORY_GPU, &t->memory, NULL,
            dedicated.requiresDedicatedAllocation || dedicated.prefersDedicatedAllocation ? &owner : NULL);
    }
    if (r == VK_SUCCESS) {
        call = "vkBindImageMemory";
        r = d->vkBindImageMemory(d->device, t->image, placement ? (VkDeviceMemory)(uintptr_t)placement : t->memory, offset);
    }
    for (uint32_t i = 0; i < view_count && r == VK_SUCCESS; ++i) {
        const VkImageViewCreateInfo view = {
            .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO,
            .image = t->image,
            .viewType = volume > 1 ? VK_IMAGE_VIEW_TYPE_3D : VK_IMAGE_VIEW_TYPE_2D,
            .format = (VkFormat)format,
            .subresourceRange = {t->depth ? t->depth : VK_IMAGE_ASPECT_COLOR_BIT, i < mips * layers ? i % mips : 0,
                                 i < mips * layers ? 1 : mips, i < mips * layers ? i / mips : i - mips * layers, 1},
        };
        call = "vkCreateImageView";
        r = d->vkCreateImageView(d->device, &view, NULL, &t->views[i]);
    }
    if (r != VK_SUCCESS) {
        vk_free_texture(d, t);
        return vk_error(call, r);
    }
    return lrhi_ok_u64((uint64_t)(uintptr_t)t);
}

LRHI_API lean_obj_res lrhi_vk_texture_needs(b_lean_obj_arg device, uint32_t format, uint32_t width, uint32_t height,
                                             uint32_t mips, uint32_t layers, uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format) {
    return vk_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage, samples, view_format, 0, 0, true);
}

LRHI_API lean_obj_res lrhi_vk_create_texture(b_lean_obj_arg device, uint32_t format, uint32_t width, uint32_t height,
                                             uint32_t mips, uint32_t layers, uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format, uint64_t heap, uint64_t offset) {
    return vk_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage, samples, view_format, heap, offset, false);
}

LRHI_API lean_obj_res lrhi_vk_destroy_texture(b_lean_obj_arg device, uint64_t texture) {
    vk_free_texture(vk_get(device), (vk_texture*)(uintptr_t)texture);
    return lrhi_ok();
}

static void vk_free_pipeline(vk_device* d, vk_pipeline* p) {
    d->vkDestroyPipeline(d->device, p->pipeline, NULL);
    d->vkDestroyPipelineLayout(d->device, p->layout, NULL);
    if (p->sets) {
        for (uint32_t i = 0; i < p->set_count; ++i) d->vkDestroyDescriptorSetLayout(d->device, p->sets[i], NULL);
        free(p->sets);
    }
    free(p);
}

static VkDescriptorType vk_descriptor_type(const lrhi_binding* b) {
    if (b->kind == LRHI_BINDING_SAMPLER) return VK_DESCRIPTOR_TYPE_SAMPLER;
    if (b->kind == LRHI_BINDING_STORAGE_IMAGE) return VK_DESCRIPTOR_TYPE_STORAGE_IMAGE;
    if (b->kind == LRHI_BINDING_SAMPLED_IMAGE) return VK_DESCRIPTOR_TYPE_SAMPLED_IMAGE;
    return b->kind == LRHI_BINDING_UNIFORM ? VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER : VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
}

static VkResult vk_create_set_layouts(vk_device* d, vk_pipeline* p, VkShaderStageFlags stages) {
    // The set number indexes this array. Even skipped sets need an empty layout.
    p->sets = calloc(p->set_count, sizeof *p->sets);
    if (!p->sets) return VK_ERROR_OUT_OF_HOST_MEMORY;
    for (uint32_t set = 0; set < p->set_count; ++set) {
        VkDescriptorSetLayoutBinding slots[LRHI_MAX_BINDINGS];
        uint32_t count = 0;
        for (uint32_t i = 0; i < p->bindings.count; ++i) {
            const lrhi_binding* b = &p->bindings.at[i];
            if (b->kind == LRHI_BINDING_PUSH || b->space != set) continue;
            if (b->array_index) {
                ++slots[count - 1].descriptorCount;
                continue;
            }
            slots[count++] = (VkDescriptorSetLayoutBinding) {
                .binding = (uint32_t)b->slot,
                .descriptorType = vk_descriptor_type(b),
                .descriptorCount = 1,
                .stageFlags = stages,
            };
        }
        const VkDescriptorSetLayoutCreateInfo info = {
            .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
            .flags = p->set_count == 1 ? VK_DESCRIPTOR_SET_LAYOUT_CREATE_PUSH_DESCRIPTOR_BIT : 0,
            .bindingCount = count, .pBindings = slots,
        };
        VkResult r = d->vkCreateDescriptorSetLayout(d->device, &info, NULL, &p->sets[set]);
        if (r != VK_SUCCESS) return r;
    }
    return VK_SUCCESS;
}

// Vulkan permits only one push-descriptor layout per pipeline. Multi-set pipelines
// use fresh descriptors per draw. Pools belong to a frame until its timeline retires.
static VkResult vk_reset_sets(vk_device* d, vk_frame* f) {
    for (vk_descriptor_page* page = f->pools; page; page = page->next) {
        VkResult r = d->vkResetDescriptorPool(d->device, page->pool, 0);
        if (r != VK_SUCCESS) return r;
    }
    f->current = f->pools;
    return VK_SUCCESS;
}

static VkResult vk_bind_sets(vk_device* d, const vk_pipeline* p, uint32_t count, VkWriteDescriptorSet* writes,
                             const uint32_t* spaces) {
    vk_frame* f = &d->frames[d->frame];
    if (f->capacity < p->set_count) {
        VkDescriptorSet* handles = calloc(p->set_count, sizeof *handles);
        if (!handles) return VK_ERROR_OUT_OF_HOST_MEMORY;
        free(f->handles);
        f->handles = handles;
        f->capacity = p->set_count;
    }
    vk_descriptor_page** link = &f->pools;
    if (f->current) link = &f->current;
    for (;;) {
        const bool fresh = !*link;
        if (fresh) {
            const VkDescriptorPoolSize sizes[] = {
                {VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER, 512}, {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 512},
                {VK_DESCRIPTOR_TYPE_STORAGE_IMAGE, 512}, {VK_DESCRIPTOR_TYPE_SAMPLED_IMAGE, 512},
                {VK_DESCRIPTOR_TYPE_SAMPLER, 512},
            };
            const VkDescriptorPoolCreateInfo info = {
                .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
                .maxSets = p->set_count > 256 ? p->set_count : 256,
                .poolSizeCount = sizeof sizes / sizeof sizes[0], .pPoolSizes = sizes,
            };
            vk_descriptor_page* page = calloc(1, sizeof *page);
            if (!page) return VK_ERROR_OUT_OF_HOST_MEMORY;
            VkResult r = d->vkCreateDescriptorPool(d->device, &info, NULL, &page->pool);
            if (r != VK_SUCCESS) {
                free(page);
                return r;
            }
            *link = page;
        }
        f->current = *link;
        const VkDescriptorSetAllocateInfo allocation = {
            .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
            .descriptorPool = f->current->pool,
            .descriptorSetCount = p->set_count, .pSetLayouts = p->sets,
        };
        VkResult r = d->vkAllocateDescriptorSets(d->device, &allocation, f->handles);
        if (r == VK_SUCCESS) break;
        if (fresh || (r != VK_ERROR_OUT_OF_POOL_MEMORY && r != VK_ERROR_FRAGMENTED_POOL)) return r;
        link = &f->current->next;
    }
    for (uint32_t i = 0; i < count; ++i) writes[i].dstSet = f->handles[spaces[i]];
    d->vkUpdateDescriptorSets(d->device, count, writes, 0, NULL);
    d->vkCmdBindDescriptorSets(f->commands, p->bind_point, p->layout, 0, p->set_count, f->handles, 0, NULL);
    return VK_SUCCESS;
}

// Creates everything but the native pipeline. Returns an error, or NULL.
static lean_obj_res vk_new_pipeline(vk_device* d, b_lean_obj_arg packed, VkPipelineBindPoint bind_point,
                                    vk_pipeline** out) {
    vk_pipeline* p = calloc(1, sizeof *p);
    if (!p) {
        lean_internal_panic_out_of_memory();
    }
    p->bindings = lrhi_unpack_bindings(packed);
    p->bind_point = bind_point;

    p->set_count = 1;
    uint32_t uniforms = 0, images = 0, sampled = 0, samplers = 0;
    VkPushConstantRange push = {.stageFlags = bind_point == VK_PIPELINE_BIND_POINT_COMPUTE
        ? VK_SHADER_STAGE_COMPUTE_BIT : VK_SHADER_STAGE_VERTEX_BIT | VK_SHADER_STAGE_FRAGMENT_BIT};
    for (uint32_t i = 0; i < p->bindings.count; ++i) {
        if (p->bindings.at[i].kind == LRHI_BINDING_PUSH) {
            push.size = (uint32_t)p->bindings.at[i].size;
            continue;
        }
        uint64_t space = p->bindings.at[i].space;
        if (space >= d->limits.maxBoundDescriptorSets) {
            free(p);
            return lrhi_error("Vulkan: descriptor set %llu exceeds the device limit of %u sets",
                              (unsigned long long)space, d->limits.maxBoundDescriptorSets);
        }
        if (space >= p->set_count) p->set_count = (uint32_t)space + 1;
        samplers += p->bindings.at[i].kind == LRHI_BINDING_SAMPLER;
        uniforms += p->bindings.at[i].kind == LRHI_BINDING_UNIFORM;
        images += p->bindings.at[i].kind == LRHI_BINDING_STORAGE_IMAGE;
        sampled += p->bindings.at[i].kind == LRHI_BINDING_SAMPLED_IMAGE;
    }
    const uint32_t storages = p->bindings.count - (push.size != 0) - uniforms - images - sampled - samplers;
    if (samplers > d->limits.maxPerStageDescriptorSamplers || images > d->limits.maxPerStageDescriptorStorageImages || sampled > d->limits.maxPerStageDescriptorSampledImages) {
        free(p);
        return lrhi_error("Vulkan: shader exceeds image descriptor limits");
    }
    if (uniforms > d->limits.maxPerStageDescriptorUniformBuffers ||
        storages > d->limits.maxPerStageDescriptorStorageBuffers) {
        free(p);
        return lrhi_error("Vulkan: a shader binds %u constant and %u storage buffers, but this adapter allows %u and %u",
                          uniforms, storages, d->limits.maxPerStageDescriptorUniformBuffers,
                          d->limits.maxPerStageDescriptorStorageBuffers);
    }
    const char* call = "vkCreateDescriptorSetLayout";
    VkResult r = vk_create_set_layouts(d, p, push.stageFlags);
    if (r == VK_SUCCESS) {
        const VkPipelineLayoutCreateInfo layout = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
            .setLayoutCount = p->set_count,
            .pSetLayouts = p->sets,
            .pushConstantRangeCount = push.size ? 1 : 0, .pPushConstantRanges = &push,
        };
        call = "vkCreatePipelineLayout";
        r = d->vkCreatePipelineLayout(d->device, &layout, NULL, &p->layout);
    }
    if (r != VK_SUCCESS) {
        vk_free_pipeline(d, p);
        return vk_error(call, r);
    }
    *out = p;
    return NULL;
}

static VkResult vk_create_module(vk_device* d, b_lean_obj_arg code, VkShaderModule* module) {
    const VkShaderModuleCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = lean_sarray_size(code),
        .pCode = (const uint32_t*)(const void*)lean_sarray_cptr(code),
    };
    return d->vkCreateShaderModule(d->device, &info, NULL, module);
}

static VkPipelineShaderStageCreateInfo vk_stage(VkShaderStageFlagBits stage, VkShaderModule module,
                                                b_lean_obj_arg entry) {
    return (VkPipelineShaderStageCreateInfo) {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
        .stage = stage,
        .module = module,
        .pName = lean_string_cstr(entry),
    };
}

static bool vk_cache_matches(const VkPhysicalDeviceProperties* p, const void* bytes, size_t size) {
    VkPipelineCacheHeaderVersionOne h;
    if (size < sizeof(h)) return false;
    memcpy(&h, bytes, sizeof(h));
    return h.headerSize == sizeof(h) && h.headerVersion == VK_PIPELINE_CACHE_HEADER_VERSION_ONE &&
           h.vendorID == p->vendorID && h.deviceID == p->deviceID &&
           memcmp(h.pipelineCacheUUID, p->pipelineCacheUUID, VK_UUID_SIZE) == 0;
}

LRHI_API lean_obj_res lrhi_vk_cache_data(b_lean_obj_arg device) {
    vk_device* d = vk_get(device);
    size_t size = 0;
    VkResult r = d->vkGetPipelineCacheData(d->device, d->cache, &size, NULL);
    if (r != VK_SUCCESS) return vk_error("vkGetPipelineCacheData", r);
    void* bytes = malloc(size);
    if (!bytes) return lrhi_error("Vulkan: cache allocation failed");
    r = d->vkGetPipelineCacheData(d->device, d->cache, &size, bytes);
    lean_obj_res result = r == VK_SUCCESS ? lrhi_ok_bytes(bytes, size) : vk_error("vkGetPipelineCacheData", r);
    free(bytes);
    return result;
}

LRHI_API lean_obj_res lrhi_vk_restore_cache(b_lean_obj_arg device, b_lean_obj_arg data) {
    vk_device* d = vk_get(device);
    VkPhysicalDeviceProperties props;
    d->vkGetPhysicalDeviceProperties(d->physical, &props);
    const VkPipelineCacheCreateInfo info = {.sType = VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO,
        .initialDataSize = lean_sarray_size(data), .pInitialData = lean_sarray_cptr(data)};
    if (!vk_cache_matches(&props, info.pInitialData, info.initialDataSize))
        return lrhi_error("Vulkan: incompatible pipeline cache");
    VkPipelineCache replacement;
    VkResult r = d->vkCreatePipelineCache(d->device, &info, NULL, &replacement);
    if (r != VK_SUCCESS) return vk_error("vkCreatePipelineCache", r);
    d->vkDestroyPipelineCache(d->device, d->cache, NULL);
    d->cache = replacement;
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_create_compute_pipeline(b_lean_obj_arg device, b_lean_obj_arg code, b_lean_obj_arg entry,
                                                      b_lean_obj_arg packed) {
    vk_device* d = vk_get(device);
    vk_pipeline* p = NULL;
    lean_obj_res error = vk_new_pipeline(d, packed, VK_PIPELINE_BIND_POINT_COMPUTE, &p);
    if (error) {
        return error;
    }
    VkShaderModule module = VK_NULL_HANDLE;
    const char* call = "vkCreateShaderModule";
    VkResult r = vk_create_module(d, code, &module);
    if (r == VK_SUCCESS) {
        const VkComputePipelineCreateInfo info = {
            .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
            .stage = vk_stage(VK_SHADER_STAGE_COMPUTE_BIT, module, entry),
            .layout = p->layout,
        };
        call = "vkCreateComputePipelines";
        r = d->vkCreateComputePipelines(d->device, d->cache, 1, &info, NULL, &p->pipeline);
    }
    d->vkDestroyShaderModule(d->device, module, NULL);
    if (r != VK_SUCCESS) {
        vk_free_pipeline(d, p);
        return vk_error(call, r);
    }
    return lrhi_ok_u64((uint64_t)(uintptr_t)p);
}

static VkStencilOpState vk_stencil(uint64_t depth, unsigned shift) {
    const uint32_t face = depth >> shift;
    return (VkStencilOpState){.compareOp = (VkCompareOp)(face & 7),
        .failOp = (VkStencilOp)((face >> 3) & 7), .depthFailOp = (VkStencilOp)((face >> 6) & 7),
        .passOp = (VkStencilOp)((face >> 9) & 7), .compareMask = (depth >> 32) & 255,
        .writeMask = (depth >> 40) & 255};
}

// Called after the instruction boundaries have been checked. SPIR-V type
// declarations put the result ID first, constants and variables put it second.
static const uint32_t* stage_decl(const uint32_t* w, size_t count, uint32_t opcode,
                                  unsigned words, unsigned id_index, uint32_t id) {
    for (size_t j = 5; j < count; j += w[j] >> 16)
        if ((w[j] & 65535) == opcode && (w[j] >> 16) == words && w[j + id_index] == id)
            return w + j;
    return NULL;
}

// Single-entry SPIR-V with position-only links.
static bool stage_valid(const uint32_t *w, size_t bytes, uint32_t model, uint32_t points) {
    if (bytes < 20 || bytes % 4 || w[0] != 0x07230203) return false;
    const size_t count = bytes / 4;
    for (size_t i = 5; i < count;) {
        const size_t words = w[i] >> 16;
        if (!words || words > count-i) return false;
        i += words;
    }
    uint32_t entry = 0, input = 0, output = 0, vertices = 0;
    bool triangle = false;
    for (size_t i = 5; i < count;) {
        const uint32_t *p = w+i;
        uint32_t n = p[0] >> 16, op = p[0] & 65535;
        if (op == 15) {
            if (entry || n < 5 || p[1] != model || p[3] != 0x6e69616d || p[4]) return false;
            entry = p[2];
        }
        if (op == 16 && n >= 3 && p[1] == entry) {
            if (p[2] == 26 && n == 4) vertices = p[3];
            if (p[2] == 22) triangle = true;
        }
        // OpDecorate Location or BuiltIn Position. Only the fragment color
        // may use a location. All other stage links must be float4 positions.
        if (op == 71 && n >= 4 && (p[2] == 30 || (p[2] == 11 && p[3] == 0))) {
            const uint32_t* var = stage_decl(w, count, 59, 4, 2, p[1]);
            if (!var || (var[3] != 1 && var[3] != 3)) return false;
            bool in = var[3] == 1;
            if (p[2] == 30 && (model != 4 || in || p[3] != 0)) return false;
            if (p[2] == 11 && (model == 4 || (model == 0 && in))) return false;
            if (in) input = p[1]; else output = p[1];
            const uint32_t* ptr = stage_decl(w, count, 32, 4, 1, var[1]);
            if (!ptr || ptr[2] != var[3]) return false;
            uint32_t type = ptr[3];
            if (model == 1 || (in && (model == 2 || model == 3))) {
                const uint32_t* array = stage_decl(w, count, 28, 4, 1, type);
                if (!array) return false;
                const uint32_t* len = stage_decl(w, count, 43, 4, 2, array[3]);
                if (!len || len[3] != points) return false;
                type = array[2];
            }
            const uint32_t* vec = stage_decl(w, count, 23, 4, 1, type);
            if (!vec || vec[3] != 4) return false;
            const uint32_t* scalar = stage_decl(w, count, 22, 3, 1, vec[2]);
            if (!scalar || scalar[2] != 32) return false;
        }
        i += n;
    }
    if (!entry || model > 4) return false;
    if (model == 0) return output != 0;
    if (model == 4) return output != 0;
    return triangle && input && output && (model != 1 || vertices == points);
}

static bool vk_vertex_layout(vk_device* d, const lrhi_vertex_element* elements, uint32_t count,
                             VkVertexInputBindingDescription* bindings, VkVertexInputAttributeDescription* attributes,
                             VkPipelineVertexInputStateCreateInfo* input) {
    static const VkFormat types[] = {
        VK_FORMAT_R32_SFLOAT, VK_FORMAT_R32G32_SFLOAT, VK_FORMAT_R32G32B32_SFLOAT, VK_FORMAT_R32G32B32A32_SFLOAT,
        VK_FORMAT_R32_SINT, VK_FORMAT_R32G32_SINT, VK_FORMAT_R32G32B32_SINT, VK_FORMAT_R32G32B32A32_SINT,
        VK_FORMAT_R32_UINT, VK_FORMAT_R32G32_UINT, VK_FORMAT_R32G32B32_UINT, VK_FORMAT_R32G32B32A32_UINT,
        VK_FORMAT_R16G16_SFLOAT, VK_FORMAT_R16G16B16A16_SFLOAT, VK_FORMAT_R8G8B8A8_UNORM, VK_FORMAT_R8G8B8A8_SNORM,
    };
    uint32_t streams = 0;
    for (uint32_t i = 0; i < count; ++i) {
        const lrhi_vertex_element* e = &elements[i];
        const uint32_t stream = (uint32_t)e->stream;
        const VkFormat format = types[e->format];
        VkFormatProperties properties;
        d->vkGetPhysicalDeviceFormatProperties(d->physical, format, &properties);
        if (!(properties.bufferFeatures & VK_FORMAT_FEATURE_VERTEX_BUFFER_BIT)) return false;
        attributes[i] = (VkVertexInputAttributeDescription) {
            .location = (uint32_t)e->location, .binding = stream, .format = format, .offset = (uint32_t)e->offset,
        };
        bindings[stream] = (VkVertexInputBindingDescription) {
            .binding = stream, .stride = (uint32_t)e->stride,
            .inputRate = e->per_instance ? VK_VERTEX_INPUT_RATE_INSTANCE : VK_VERTEX_INPUT_RATE_VERTEX,
        };
        if (stream >= streams) streams = stream + 1;
    }
    *input = (VkPipelineVertexInputStateCreateInfo) {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO,
        .vertexBindingDescriptionCount = streams, .pVertexBindingDescriptions = bindings,
        .vertexAttributeDescriptionCount = count, .pVertexAttributeDescriptions = attributes,
    };
    return true;
}

LRHI_API lean_obj_res lrhi_vk_create_graphics_pipeline(b_lean_obj_arg device, b_lean_obj_arg vertex,
                                                       b_lean_obj_arg vertex_entry, b_lean_obj_arg fragment,
                                                       b_lean_obj_arg fragment_entry, b_lean_obj_arg packed,
                                                       b_lean_obj_arg attributes, b_lean_obj_arg packed_formats,
                                                       uint32_t topology, uint8_t raster, uint32_t samples, uint16_t blend_code, uint64_t depth,
                                                       b_lean_obj_arg geometry, b_lean_obj_arg hull,
                                                       b_lean_obj_arg domain, uint32_t points) {
    vk_device* d = vk_get(device);
    if ((lrhi_ref_count(packed_formats) && !(d->limits.framebufferColorSampleCounts & samples)) ||
        (depth && !(d->limits.framebufferDepthSampleCounts & samples)) ||
        ((depth & 32) && !(d->limits.framebufferStencilSampleCounts & samples)))
        return lrhi_error("Vulkan: unsupported sample count");
    if ((raster & LRHI_WIREFRAME) && !d->wireframe) return lrhi_error("Vulkan: wireframe requires fillModeNonSolid");
    static const VkPrimitiveTopology modes[] = {VK_PRIMITIVE_TOPOLOGY_POINT_LIST, VK_PRIMITIVE_TOPOLOGY_LINE_LIST,
        VK_PRIMITIVE_TOPOLOGY_LINE_STRIP, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_STRIP};
    if (topology >= 5) return lrhi_error("Vulkan: invalid topology");
    const bool gs = lean_sarray_size(geometry) != 0, hs = lean_sarray_size(hull) != 0;
    if (hs != (lean_sarray_size(domain) != 0) || hs != (points != 0) || points > d->limits.maxTessellationPatchSize)
        return lrhi_error("Vulkan: invalid patch or missing tessellation stage");
    if ((gs && !d->geometry) || (hs && !d->tessellation)) return lrhi_error("Vulkan: unsupported shader stage");
    if (gs || hs) {
        if (topology != 3 || lrhi_unpack_bindings(packed).count || strcmp(lean_string_cstr(vertex_entry),"main") ||
            strcmp(lean_string_cstr(fragment_entry),"main")) return lrhi_error("Vulkan: expected unbound triangle stages");
        b_lean_obj_arg codes[] = {vertex, hull, domain, geometry, fragment};
        for (unsigned i = 0; i < 5; ++i) {
            if ((!hs && (i == 1 || i == 2)) || (!gs && i == 3)) continue;
            if (!stage_valid((const uint32_t*)lean_sarray_cptr(codes[i]), lean_sarray_size(codes[i]), i, i == 3 ? 3 : points))
                return lrhi_error("Vulkan: incompatible position or patch stage %u", i);
        }
    }
    vk_pipeline* p = NULL;
    lrhi_vertex_element elements[LRHI_MAX_ATTRIBUTES];
    uint32_t element_count = lrhi_unpack_elements(attributes, elements);
    VkVertexInputBindingDescription stream_layouts[LRHI_MAX_STREAMS];
    VkVertexInputAttributeDescription locations[LRHI_MAX_ATTRIBUTES];
    VkPipelineVertexInputStateCreateInfo vertex_input;
    if (!vk_vertex_layout(d, elements, element_count, stream_layouts, locations, &vertex_input))
        return lrhi_error("Vulkan: unsupported vertex input format");
    lean_obj_res error = vk_new_pipeline(d, packed, VK_PIPELINE_BIND_POINT_GRAPHICS, &p);
    if (error) {
        return error;
    }
    const uint32_t targets = lrhi_ref_count(packed_formats);
    VkFormat formats[LRHI_MAX_TARGETS];
    const lrhi_blend state = lrhi_unpack_blend(blend_code);
    static const VkBlendFactor factors[] = {VK_BLEND_FACTOR_ZERO, VK_BLEND_FACTOR_ONE,
        VK_BLEND_FACTOR_SRC_ALPHA, VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA,
        VK_BLEND_FACTOR_DST_ALPHA, VK_BLEND_FACTOR_ONE_MINUS_DST_ALPHA};
    VkPipelineColorBlendAttachmentState blend[LRHI_MAX_TARGETS];
    for (uint32_t i = 0; i < targets; ++i) {
        formats[i] = (VkFormat)lrhi_ref_at(packed_formats, i);
        blend[i] = (VkPipelineColorBlendAttachmentState) {
            .blendEnable = state.enabled,
            .srcColorBlendFactor = factors[state.src_rgb],
            .dstColorBlendFactor = factors[state.dst_rgb],
            .colorBlendOp = VK_BLEND_OP_ADD,
            .srcAlphaBlendFactor = factors[state.src_alpha],
            .dstAlphaBlendFactor = factors[state.dst_alpha],
            .alphaBlendOp = VK_BLEND_OP_ADD,
            .colorWriteMask = VK_COLOR_COMPONENT_R_BIT | VK_COLOR_COMPONENT_G_BIT | VK_COLOR_COMPONENT_B_BIT |
                              VK_COLOR_COMPONENT_A_BIT,
        };
    }
    const VkPipelineRenderingCreateInfo rendering = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_RENDERING_CREATE_INFO,
        .colorAttachmentCount = targets,
        .pColorAttachmentFormats = formats,
        .stencilAttachmentFormat = depth & 32 ? VK_FORMAT_D32_SFLOAT_S8_UINT : VK_FORMAT_UNDEFINED,
        .depthAttachmentFormat = depth & 32 ? VK_FORMAT_D32_SFLOAT_S8_UINT : depth ? VK_FORMAT_D32_SFLOAT : VK_FORMAT_UNDEFINED,
    };
    const VkPipelineInputAssemblyStateCreateInfo assembly = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO,
        .topology = hs ? VK_PRIMITIVE_TOPOLOGY_PATCH_LIST : modes[topology],
    };
    const VkPipelineViewportStateCreateInfo viewport = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO,
        .viewportCount = 0,
        .scissorCount = 0,
    };
    const VkPipelineRasterizationStateCreateInfo rasterization = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO,
        .polygonMode = raster & LRHI_WIREFRAME ? VK_POLYGON_MODE_LINE : VK_POLYGON_MODE_FILL,
        .cullMode = raster & LRHI_CULL_FRONT ? VK_CULL_MODE_FRONT_BIT :
                    raster & LRHI_CULL_BACK ? VK_CULL_MODE_BACK_BIT : VK_CULL_MODE_NONE,
        // Negative viewport height already converts from LRHI's positive-Y-up coordinates.
        .frontFace = raster & LRHI_CLOCKWISE ? VK_FRONT_FACE_CLOCKWISE : VK_FRONT_FACE_COUNTER_CLOCKWISE,
        .depthBiasEnable = depth != 0,
        .lineWidth = 1.0f,
    };
    const VkPipelineMultisampleStateCreateInfo multisample = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO,
        .rasterizationSamples = (VkSampleCountFlagBits)samples,
    };
    const VkPipelineDepthStencilStateCreateInfo ds = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_DEPTH_STENCIL_STATE_CREATE_INFO,
        .stencilTestEnable = (depth & 32) != 0,
        .front = vk_stencil(depth, 8),
        .back = vk_stencil(depth, 20),
        .depthTestEnable = depth != 0,
        .depthWriteEnable = (depth & 16) != 0,
        .depthCompareOp = depth ? (VkCompareOp)((depth & 15) - 1) : VK_COMPARE_OP_ALWAYS,
    };
    const VkPipelineColorBlendStateCreateInfo color = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO,
        .attachmentCount = targets,
        .pAttachments = blend,
    };
    const VkDynamicState states[] = {VK_DYNAMIC_STATE_VIEWPORT_WITH_COUNT, VK_DYNAMIC_STATE_SCISSOR_WITH_COUNT,
                                     VK_DYNAMIC_STATE_DEPTH_BIAS, VK_DYNAMIC_STATE_STENCIL_REFERENCE};
    const VkPipelineDynamicStateCreateInfo dynamic = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO,
        .dynamicStateCount = 4,
        .pDynamicStates = states,
    };
    VkShaderModule modules[5] = {0};
    const char* call = "vkCreateShaderModule";
    VkResult r = vk_create_module(d, vertex, &modules[0]);
    if (r == VK_SUCCESS) {
        r = vk_create_module(d, fragment, &modules[1]);
    }
    if (r == VK_SUCCESS && gs) r = vk_create_module(d, geometry, &modules[2]);
    if (r == VK_SUCCESS && hs) r = vk_create_module(d, hull, &modules[3]);
    if (r == VK_SUCCESS && hs) r = vk_create_module(d, domain, &modules[4]);
    if (r == VK_SUCCESS) {
        VkPipelineShaderStageCreateInfo stages[5] = {
            vk_stage(VK_SHADER_STAGE_VERTEX_BIT, modules[0], vertex_entry),
            vk_stage(VK_SHADER_STAGE_FRAGMENT_BIT, modules[1], fragment_entry),
        };
        uint32_t count = 2;
        if (gs) stages[count++] = vk_stage(VK_SHADER_STAGE_GEOMETRY_BIT, modules[2], vertex_entry);
        if (hs) {
            stages[count++] = vk_stage(VK_SHADER_STAGE_TESSELLATION_CONTROL_BIT, modules[3], vertex_entry);
            stages[count++] = vk_stage(VK_SHADER_STAGE_TESSELLATION_EVALUATION_BIT, modules[4], vertex_entry);
        }
        const VkPipelineTessellationStateCreateInfo tess = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_TESSELLATION_STATE_CREATE_INFO, .patchControlPoints = points};
        const VkGraphicsPipelineCreateInfo info = {
            .sType = VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO,
            .pNext = &rendering,
            .stageCount = count,
            .pTessellationState = hs ? &tess : NULL,
            .pStages = stages,
            .pVertexInputState = &vertex_input,
            .pInputAssemblyState = &assembly,
            .pViewportState = &viewport,
            .pRasterizationState = &rasterization,
            .pMultisampleState = &multisample,
            .pDepthStencilState = &ds,
            .pColorBlendState = &color,
            .pDynamicState = &dynamic,
            .layout = p->layout,
        };
        call = "vkCreateGraphicsPipelines";
        r = d->vkCreateGraphicsPipelines(d->device, d->cache, 1, &info, NULL, &p->pipeline);
    }
    for (unsigned i = 0; i < 5; ++i) d->vkDestroyShaderModule(d->device, modules[i], NULL);
    if (r != VK_SUCCESS) {
        vk_free_pipeline(d, p);
        return vk_error(call, r);
    }
    return lrhi_ok_u64((uint64_t)(uintptr_t)p);
}

LRHI_API lean_obj_res lrhi_vk_destroy_pipeline(b_lean_obj_arg device, uint64_t pipeline) {
    vk_free_pipeline(vk_get(device), (vk_pipeline*)(uintptr_t)pipeline);
    return lrhi_ok();
}

static VkResult vk_wait(vk_device* d, uint64_t point) {
    const VkSemaphoreWaitInfo info = {
        .sType = VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO,
        .semaphoreCount = 1,
        .pSemaphores = &d->timeline,
        .pValues = &point,
    };
    return d->vkWaitSemaphores(d->device, &info, UINT64_MAX);
}

LRHI_API lean_obj_res lrhi_vk_begin(b_lean_obj_arg device) {
    vk_device* d = vk_get(device);
    vk_frame* f = &d->frames[d->frame];
    VkResult r = vk_wait(d, f->point);
    if (r != VK_SUCCESS) {
        return vk_error("vkWaitSemaphores", r);
    }
    r = d->vkResetCommandPool(d->device, f->pool, 0);
    if (r != VK_SUCCESS) {
        return vk_error("vkResetCommandPool", r);
    }
    r = vk_reset_sets(d, f);
    if (r != VK_SUCCESS) return vk_error("vkResetDescriptorPool", r);
    const VkCommandBufferBeginInfo info = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
    };
    r = d->vkBeginCommandBuffer(f->commands, &info);
    if (r != VK_SUCCESS) {
        return vk_error("vkBeginCommandBuffer", r);
    }
    if (d->times) {
        d->vkCmdResetQueryPool(f->commands, d->times, 2 * d->frame, 2);
        d->vkCmdWriteTimestamp2(f->commands, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, d->times, 2 * d->frame);
    }
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_enable_timing(b_lean_obj_arg device) {
    vk_device* d = vk_get(device);
    VkQueueFamilyProperties families[16];
    uint32_t count = 16;
    d->vkGetPhysicalDeviceQueueFamilyProperties(d->physical, &count, families);
    const uint32_t bits = families[d->family].timestampValidBits;
    if (bits == 0) {
        return lrhi_error("Vulkan: %s has no timestamps", d->name);
    }
    d->time_mask = bits >= 64 ? UINT64_MAX : ((uint64_t)1 << bits) - 1;
    const VkQueryPoolCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
        .queryType = VK_QUERY_TYPE_TIMESTAMP,
        .queryCount = 2 * LRHI_FRAMES,
    };
    const VkResult r = d->vkCreateQueryPool(d->device, &info, NULL, &d->times);
    return r == VK_SUCCESS ? lrhi_ok() : vk_error("vkCreateQueryPool", r);
}

// The submission must have finished. Fails if a later one has taken its place.
LRHI_API lean_obj_res lrhi_vk_gpu_time(b_lean_obj_arg device, uint64_t point) {
    vk_device* d = vk_get(device);
    for (uint32_t i = 0; d->times && i < LRHI_FRAMES; ++i) {
        if (point && d->frames[i].point == point) {
            uint64_t ticks[2];
            const VkResult r = d->vkGetQueryPoolResults(d->device, d->times, 2 * i, 2, sizeof ticks, ticks,
                                                        sizeof ticks[0], VK_QUERY_RESULT_64_BIT);
            return r == VK_SUCCESS ? lrhi_ok_u64((uint64_t)((double)((ticks[1] - ticks[0]) & d->time_mask) *
                                                            (double)d->limits.timestampPeriod))
                                   : vk_error("vkGetQueryPoolResults", r);
        }
    }
    return lrhi_error("Vulkan: the time of this submission is not known");
}

LRHI_API lean_obj_res lrhi_vk_barriers(b_lean_obj_arg device, b_lean_obj_arg packed) {
    vk_device* d = vk_get(device);
    const size_t count = lrhi_barrier_count(packed);
    VkBufferMemoryBarrier2* buffers = calloc(count, sizeof *buffers);
    VkImageMemoryBarrier2* images = calloc(count, sizeof *images);
    if (!buffers || !images) {
        lean_internal_panic_out_of_memory();
    }
    VkDependencyInfo info = {
        .sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO,
        .pBufferMemoryBarriers = buffers,
        .pImageMemoryBarriers = images,
    };
    for (size_t i = 0; i < count; ++i) {
        const lrhi_barrier b = lrhi_barrier_at(packed, i);
        if (b.is_texture) {
            images[info.imageMemoryBarrierCount++] = (VkImageMemoryBarrier2) {
                .sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2,
                .srcStageMask = b.src_stages,
                .srcAccessMask = b.src_access,
                .dstStageMask = b.dst_stages,
                .dstAccessMask = b.dst_access,
                .oldLayout = (VkImageLayout)b.old_layout,
                .newLayout = (VkImageLayout)b.new_layout,
                .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED,
                .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED,
                .image = ((vk_texture*)(uintptr_t)b.resource)->image,
                .subresourceRange = {((vk_texture*)(uintptr_t)b.resource)->depth ? ((vk_texture*)(uintptr_t)b.resource)->depth : VK_IMAGE_ASPECT_COLOR_BIT, (uint32_t)b.mip, (uint32_t)b.mips, (uint32_t)b.layer, (uint32_t)b.layers},
            };
        } else {
            buffers[info.bufferMemoryBarrierCount++] = (VkBufferMemoryBarrier2) {
                .sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER_2,
                .srcStageMask = b.src_stages,
                .srcAccessMask = b.src_access,
                .dstStageMask = b.dst_stages,
                .dstAccessMask = b.dst_access,
                .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED,
                .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED,
                .buffer = ((vk_buffer*)(uintptr_t)b.resource)->buffer,
                .size = VK_WHOLE_SIZE,
            };
        }
    }
    d->vkCmdPipelineBarrier2(d->frames[d->frame].commands, &info);
    free(buffers);
    free(images);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_copy_buffer(b_lean_obj_arg device, uint64_t src, uint64_t src_offset, uint64_t dst,
                                          uint64_t dst_offset, uint64_t size) {
    vk_device* d = vk_get(device);
    const VkBufferCopy2 region = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_COPY_2,
        .srcOffset = src_offset,
        .dstOffset = dst_offset,
        .size = size,
    };
    const VkCopyBufferInfo2 info = {
        .sType = VK_STRUCTURE_TYPE_COPY_BUFFER_INFO_2,
        .srcBuffer = ((vk_buffer*)(uintptr_t)src)->buffer,
        .dstBuffer = ((vk_buffer*)(uintptr_t)dst)->buffer,
        .regionCount = 1,
        .pRegions = &region,
    };
    d->vkCmdCopyBuffer2(d->frames[d->frame].commands, &info);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_resolve(b_lean_obj_arg device, uint64_t src, uint64_t dst,
                                      uint32_t width, uint32_t height, uint32_t format) {
    (void)format;
    vk_device* d = vk_get(device);
    VkCommandBuffer cmd = d->frames[d->frame].commands;
    const VkRenderingAttachmentInfo attachment = {
        .sType = VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO,
        .imageView = ((vk_texture*)(uintptr_t)src)->views[0],
        .imageLayout = VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL,
        .resolveMode = VK_RESOLVE_MODE_AVERAGE_BIT,
        .resolveImageView = ((vk_texture*)(uintptr_t)dst)->views[0],
        .resolveImageLayout = VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL,
        .loadOp = VK_ATTACHMENT_LOAD_OP_LOAD, .storeOp = VK_ATTACHMENT_STORE_OP_STORE,
    };
    const VkRenderingInfo render = {
        .sType = VK_STRUCTURE_TYPE_RENDERING_INFO, .renderArea = {{0, 0}, {width, height}},
        .layerCount = 1, .colorAttachmentCount = 1, .pColorAttachments = &attachment,
    };
    d->vkCmdBeginRendering(cmd, &render);
    d->vkCmdEndRendering(cmd);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_copy_image(b_lean_obj_arg device, b_lean_obj_arg packed) {
    vk_device* d = vk_get(device);
    const lrhi_image_copy c = lrhi_unpack_copy(packed);
    const VkImageCopy2 region = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_COPY_2,
        .srcSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, (uint32_t)c.src_mip, (uint32_t)c.src_layer, 1},
        .srcOffset = {(int32_t)c.src_x, (int32_t)c.src_y, 0},
        .dstSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, (uint32_t)c.dst_mip, (uint32_t)c.dst_layer, 1},
        .dstOffset = {(int32_t)c.dst_x, (int32_t)c.dst_y, 0},
        .extent = {(uint32_t)c.width, (uint32_t)c.height, 1},
    };
    const VkCopyImageInfo2 info = {
        .sType = VK_STRUCTURE_TYPE_COPY_IMAGE_INFO_2,
        .srcImage = ((vk_texture*)(uintptr_t)c.src)->image, .srcImageLayout = VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
        .dstImage = ((vk_texture*)(uintptr_t)c.dst)->image, .dstImageLayout = VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
        .regionCount = 1, .pRegions = &region,
    };
    d->vkCmdCopyImage2(d->frames[d->frame].commands, &info);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_copy_texture(b_lean_obj_arg device, uint8_t to_texture, uint64_t buffer, uint64_t offset,
                                           uint64_t texture, uint32_t row_pitch, uint32_t bytes_per_block,
                                           uint32_t format, uint32_t mip, uint32_t layer, uint32_t width,
                                           uint32_t height, uint32_t x, uint32_t y) {
    (void)format;
    vk_device* d = vk_get(device);
    const VkCommandBuffer commands = d->frames[d->frame].commands;
    const VkBuffer native_buffer = ((vk_buffer*)(uintptr_t)buffer)->buffer;
    const VkImage image = ((vk_texture*)(uintptr_t)texture)->image;
    const uint32_t slices = ((vk_texture*)(uintptr_t)texture)->volume >> mip;
    const VkBufferImageCopy2 region = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_IMAGE_COPY_2,
        .bufferOffset = offset,
        .bufferRowLength = (row_pitch / bytes_per_block) * (format == VK_FORMAT_BC1_RGBA_UNORM_BLOCK ? 4 : 1),
        .imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, mip, layer, 1},
        .imageOffset = {(int32_t)x, (int32_t)y, 0},
        .imageExtent = {width, height, slices ? slices : 1},
    };
    if (to_texture) {
        const VkCopyBufferToImageInfo2 info = {
            .sType = VK_STRUCTURE_TYPE_COPY_BUFFER_TO_IMAGE_INFO_2,
            .srcBuffer = native_buffer,
            .dstImage = image,
            .dstImageLayout = VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
            .regionCount = 1,
            .pRegions = &region,
        };
        d->vkCmdCopyBufferToImage2(commands, &info);
    } else {
        const VkCopyImageToBufferInfo2 info = {
            .sType = VK_STRUCTURE_TYPE_COPY_IMAGE_TO_BUFFER_INFO_2,
            .srcImage = image,
            .srcImageLayout = VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
            .dstBuffer = native_buffer,
            .regionCount = 1,
            .pRegions = &region,
        };
        d->vkCmdCopyImageToBuffer2(commands, &info);
    }
    return lrhi_ok();
}

// Binds a pipeline and its buffers. Returns an error, or NULL.
static lean_obj_res vk_bind(vk_device* d, const vk_pipeline* p, b_lean_obj_arg buffers) {
    const VkCommandBuffer commands = d->frames[d->frame].commands;
    VkDescriptorBufferInfo infos[LRHI_MAX_BINDINGS];
    VkDescriptorImageInfo images[LRHI_MAX_BINDINGS];
    VkWriteDescriptorSet writes[LRHI_MAX_BINDINGS];
    uint32_t spaces[LRHI_MAX_BINDINGS];
    uint32_t descriptors = 0;
    for (uint32_t i = 0; i < p->bindings.count; ++i) {
        const lrhi_binding* b = &p->bindings.at[i];
        if (b->kind == LRHI_BINDING_PUSH) {
            uint32_t words[32];
            if (!lrhi_push_words(buffers, p->bindings.count, b->size, words)) return lrhi_error("Invalid inline data");
            const VkShaderStageFlags stages = p->bind_point == VK_PIPELINE_BIND_POINT_COMPUTE
                ? VK_SHADER_STAGE_COMPUTE_BIT : VK_SHADER_STAGE_VERTEX_BIT | VK_SHADER_STAGE_FRAGMENT_BIT;
            d->vkCmdPushConstants(commands, p->layout, stages, 0, (uint32_t)b->size, words);
            continue;
        }
        spaces[descriptors] = (uint32_t)b->space;
        const uintptr_t ref = (uintptr_t)lrhi_ref_at(buffers, 3 * i);
        if (b->kind == LRHI_BINDING_SAMPLER) {
            if (ref >= LRHI_SAMPLERS) return lrhi_error("Vulkan: invalid sampler");
            if (!d->samplers[ref]) {
                const lrhi_sampler key = lrhi_sampler_at((unsigned)ref);
                if (key.anisotropy > 1 && (!d->anisotropy || key.anisotropy > d->limits.maxSamplerAnisotropy))
                    return lrhi_error("Vulkan: unsupported sampler anisotropy");
                const VkSamplerAddressMode address[] = {VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE,
                    VK_SAMPLER_ADDRESS_MODE_REPEAT, VK_SAMPLER_ADDRESS_MODE_MIRRORED_REPEAT};
                const VkSamplerCreateInfo desc = {
                    .sType = VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO,
                    .minFilter = key.filter & 1 ? VK_FILTER_LINEAR : VK_FILTER_NEAREST,
                    .magFilter = key.filter & 2 ? VK_FILTER_LINEAR : VK_FILTER_NEAREST,
                    .mipmapMode = key.filter & 4 ? VK_SAMPLER_MIPMAP_MODE_LINEAR : VK_SAMPLER_MIPMAP_MODE_NEAREST,
                    .addressModeU = address[key.u], .addressModeV = address[key.v],
                    .addressModeW = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE,
                    .anisotropyEnable = key.anisotropy > 1, .maxAnisotropy = (float)key.anisotropy,
                    .compareEnable = key.compare != 0,
                    .compareOp = key.compare ? (VkCompareOp)(key.compare - 1) : VK_COMPARE_OP_NEVER,
                    .maxLod = VK_LOD_CLAMP_NONE,
                };
                VkResult r = d->vkCreateSampler(d->device, &desc, NULL, &d->samplers[ref]);
                if (r != VK_SUCCESS) return vk_error("vkCreateSampler", r);
            }
            images[i] = (VkDescriptorImageInfo){.sampler = d->samplers[ref]};
            writes[descriptors++] = (VkWriteDescriptorSet){
                .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstBinding = (uint32_t)b->slot,
                .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_SAMPLER, .pImageInfo = &images[i],
            };
            continue;
        }
        if (b->kind == LRHI_BINDING_SAMPLED_IMAGE || b->kind == LRHI_BINDING_STORAGE_IMAGE) {
            vk_texture* t = (vk_texture*)ref;
            const uint64_t layer = lrhi_ref_at(buffers, 3 * i + 2);
            const uint64_t mip = lrhi_ref_at(buffers, 3 * i + 1);
            VkImageView image_view;
            if ((lrhi_view_format(mip) && lrhi_view_format(mip) != (uint32_t)t->format) ||
                ((mip >> 32) && ((mip >> 56) || (layer >> 32) > 1))) {
                VkResult r = vk_range_view(d, t, mip, layer, &image_view);
                if (r != VK_SUCCESS) return vk_error("vkCreateImageView", r);
            } else {
                const uint64_t view = (layer >> 32) > 1 ? t->view_count / (t->mips + 1) * t->mips + (uint32_t)layer
                    : (uint32_t)layer * t->mips + lrhi_view_mip(mip);
                if (view >= t->view_count) return lrhi_error("Vulkan: texture view unavailable");
                image_view = t->views[view];
            }
            images[i] = (VkDescriptorImageInfo) {
                .imageView = image_view,
                .imageLayout = b->kind == LRHI_BINDING_STORAGE_IMAGE ? VK_IMAGE_LAYOUT_GENERAL
                                                                    : VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL,
            };
            writes[descriptors++] = (VkWriteDescriptorSet) {
                .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstBinding = (uint32_t)b->slot,
                .dstArrayElement = (uint32_t)b->array_index,
                .descriptorCount = 1, .descriptorType = vk_descriptor_type(b), .pImageInfo = &images[i],
            };
            continue;
        }
        const vk_buffer* buffer = (const vk_buffer*)ref;
        const bool uniform = b->kind == LRHI_BINDING_UNIFORM;
        const uint64_t offset = lrhi_ref_at(buffers, 3 * i + 1);
        const uint64_t bytes = lrhi_ref_at(buffers, 3 * i + 2);
        const uint64_t range = bytes ? bytes : buffer->size;
        if (offset && offset % d->limits.minStorageBufferOffsetAlignment)
            return lrhi_error("Vulkan: storage range violates minStorageBufferOffsetAlignment");
        if (uniform && b->size > d->limits.maxUniformBufferRange)
            return lrhi_error("Vulkan: uniform buffer exceeds maxUniformBufferRange");
        if (!uniform && range > d->limits.maxStorageBufferRange) {
            return lrhi_error("Vulkan: a shader cannot bind a buffer of %llu bytes; this adapter allows %u",
                              (unsigned long long)range, d->limits.maxStorageBufferRange);
        }
        infos[i] = (VkDescriptorBufferInfo) {
            .buffer = buffer->buffer,
            .offset = offset,
            .range = uniform ? b->size : range,
        };
        writes[descriptors++] = (VkWriteDescriptorSet) {
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstBinding = (uint32_t)b->slot,
            .descriptorCount = 1,
            .descriptorType = vk_descriptor_type(b),
            .pBufferInfo = &infos[i],
        };
    }
    d->vkCmdBindPipeline(commands, p->bind_point, p->pipeline);
    if (p->set_count > 1) {
        VkResult r = vk_bind_sets(d, p, descriptors, writes, spaces);
        if (r != VK_SUCCESS) return vk_error("Vulkan descriptor set allocation", r);
    } else if (descriptors) {
        d->vkCmdPushDescriptorSet(commands, p->bind_point, p->layout, 0, descriptors, writes);
    }
    return NULL;
}

LRHI_API lean_obj_res lrhi_vk_dispatch(b_lean_obj_arg device, uint64_t pipeline, b_lean_obj_arg buffers, uint32_t x,
                                       uint32_t y, uint32_t z, uint32_t threads_x, uint32_t threads_y,
                                       uint32_t threads_z, uint64_t arguments, uint64_t offset) {
    (void)threads_x; // The shader states its own group size.
    (void)threads_y;
    (void)threads_z;
    vk_device* d = vk_get(device);
    lean_obj_res error = vk_bind(d, (const vk_pipeline*)(uintptr_t)pipeline, buffers);
    if (error) {
        return error;
    }
    VkCommandBuffer cmd = d->frames[d->frame].commands;
    if (arguments) d->vkCmdDispatchIndirect(cmd, ((vk_buffer*)(uintptr_t)arguments)->buffer, offset);
    else d->vkCmdDispatch(cmd, x, y, z);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_begin_render(b_lean_obj_arg device, uint32_t width, uint32_t height,
                                           b_lean_obj_arg packed) {
    vk_device* d = vk_get(device);
    const VkCommandBuffer commands = d->frames[d->frame].commands;
    const lrhi_targets targets = lrhi_unpack_targets(packed);
    VkRenderingAttachmentInfo colors[LRHI_MAX_TARGETS + 1];
    const bool stencil = targets.count && targets.at[targets.count - 1].format == VK_FORMAT_D32_SFLOAT_S8_UINT;
    const bool depth = stencil || (targets.count && targets.at[targets.count - 1].format == VK_FORMAT_D32_SFLOAT);
    for (uint32_t i = 0; i < targets.count; ++i) {
        const lrhi_target* t = &targets.at[i];
        vk_texture* texture = (vk_texture*)(uintptr_t)t->texture;
        VkImageView view = texture->views[t->layer * texture->mips + t->mip];
        if (t->format != (uint64_t)texture->format) {
            const uint64_t one = UINT64_C(1) << 32;
            VkResult r = vk_range_view(d, texture, t->mip | (t->format << 16) | one, t->layer | one, &view);
            if (r != VK_SUCCESS) return vk_error("vkCreateImageView", r);
        }
        colors[i] = (VkRenderingAttachmentInfo) {
            .sType = VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO,
            .imageView = view,
            .imageLayout = VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL,
            .loadOp = t->load == LRHI_LOAD_CLEAR  ? VK_ATTACHMENT_LOAD_OP_CLEAR
                      : t->load == LRHI_LOAD_KEEP ? VK_ATTACHMENT_LOAD_OP_LOAD
                                                  : VK_ATTACHMENT_LOAD_OP_DONT_CARE,
            .storeOp = t->discard_after ? VK_ATTACHMENT_STORE_OP_DONT_CARE : VK_ATTACHMENT_STORE_OP_STORE,
        };
        if (texture->depth) {
            colors[i].imageLayout = VK_IMAGE_LAYOUT_DEPTH_STENCIL_ATTACHMENT_OPTIMAL;
            colors[i].clearValue.depthStencil.stencil = (uint32_t)t->clear[1];
            colors[i].clearValue.depthStencil.depth = (float)t->clear[0];
            continue;
        }
        for (int c = 0; c < 4; ++c) {
            colors[i].clearValue.color.float32[c] = (float)t->clear[c];
        }
    }
    const VkRect2D area = {{0, 0}, {width, height}};
    const VkRenderingInfo info = {
        .sType = VK_STRUCTURE_TYPE_RENDERING_INFO,
        .renderArea = area,
        .layerCount = 1,
        .colorAttachmentCount = targets.count - depth,
        .pStencilAttachment = stencil ? &colors[targets.count - 1] : NULL,
        .pDepthAttachment = depth ? &colors[targets.count - 1] : NULL,
        .pColorAttachments = colors,
    };
    d->vkCmdBeginRendering(commands, &info);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_draw(b_lean_obj_arg device, uint64_t pipeline, b_lean_obj_arg buffers, uint32_t vertices,
                                   uint32_t instances, b_lean_obj_arg packed_views, b_lean_obj_arg sources) {
    const lrhi_draw_buffers draw = lrhi_unpack_draw(sources);
    vk_device* d = vk_get(device);
    lrhi_viewport data[16];
    const uint32_t count = lrhi_unpack_viewports(packed_views, data);
    if (!count) return lrhi_error("Invalid viewport count");
    if (count > 1 && !d->multi_view) return lrhi_error("Vulkan: multiViewport unavailable");
    VkViewport views[16];
    VkRect2D scissors[16];
    for (uint32_t i = 0; i < count; ++i) {
        lrhi_viewport v = data[i];
        // Negative height preserves the same upward clip-space y axis as Metal and D3D12.
        views[i] = (VkViewport){(float)v.x, (float)(v.y + v.height), (float)v.width,
                                -(float)v.height, (float)v.min_depth, (float)v.max_depth};
        scissors[i] = (VkRect2D){{(int32_t)v.left, (int32_t)v.top}, {(uint32_t)v.w, (uint32_t)v.h}};
    }
    d->vkCmdSetDepthBias(d->frames[d->frame].commands, draw.bias, 0, draw.slope);
    d->vkCmdSetStencilReference(d->frames[d->frame].commands, VK_STENCIL_FACE_FRONT_AND_BACK, draw.stencil_ref);
    d->vkCmdSetViewportWithCount(d->frames[d->frame].commands, count, views);
    d->vkCmdSetScissorWithCount(d->frames[d->frame].commands, count, scissors);
    lean_obj_res error = vk_bind(d, (const vk_pipeline*)(uintptr_t)pipeline, buffers);
    if (error) {
        return error;
    }
    VkCommandBuffer cmd = d->frames[d->frame].commands;
    lrhi_vertex_buffer streams[LRHI_MAX_STREAMS];
    uint32_t stream_count = lrhi_unpack_streams(sources, streams);
    if (stream_count) {
        VkBuffer handles[LRHI_MAX_STREAMS];
        VkDeviceSize offsets[LRHI_MAX_STREAMS];
        for (uint32_t i = 0; i < stream_count; ++i) {
            handles[i] = ((vk_buffer*)(uintptr_t)streams[i].buffer)->buffer;
            offsets[i] = streams[i].offset;
        }
        d->vkCmdBindVertexBuffers(cmd, 0, stream_count, handles, offsets);
    }
    if (draw.indices) {
        d->vkCmdBindIndexBuffer(cmd, ((vk_buffer*)(uintptr_t)draw.indices)->buffer, draw.index_offset,
                                draw.index_bytes == 2 ? VK_INDEX_TYPE_UINT16 : VK_INDEX_TYPE_UINT32);
    }
    if (draw.arguments) {
        VkBuffer args = ((vk_buffer*)(uintptr_t)draw.arguments)->buffer;
        if (draw.indices) d->vkCmdDrawIndexedIndirect(cmd, args, draw.argument_offset, 1, sizeof(VkDrawIndexedIndirectCommand));
        else d->vkCmdDrawIndirect(cmd, args, draw.argument_offset, 1, sizeof(VkDrawIndirectCommand));
    } else if (draw.indices) {
        d->vkCmdDrawIndexed(cmd, vertices, instances, 0, draw.base_vertex, draw.first_instance);
    } else {
        d->vkCmdDraw(cmd, vertices, instances, (uint32_t)draw.base_vertex, draw.first_instance);
    }
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_end_render(b_lean_obj_arg device) {
    vk_device* d = vk_get(device);
    d->vkCmdEndRendering(d->frames[d->frame].commands);
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_vk_submit(b_lean_obj_arg device, uint64_t swapchain,
                                     uint32_t lane, uint64_t dependency) {
    if (lane > 2 || (lane && swapchain)) return lrhi_error("Vulkan: invalid queue");
    vk_device* d = vk_get(device);
    vk_frame* f = &d->frames[d->frame];
    if (d->times) {
        d->vkCmdWriteTimestamp2(f->commands, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, d->times, 2 * d->frame + 1);
    }
    VkResult r = d->vkEndCommandBuffer(f->commands);
    if (r != VK_SUCCESS) {
        return vk_error("vkEndCommandBuffer", r);
    }
    const uint64_t point = d->submitted + 1;
    const VkCommandBufferSubmitInfo commands = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO,
        .commandBuffer = f->commands,
    };
    const vk_swapchain* s = (const vk_swapchain*)(uintptr_t)swapchain;
    // Every stage waits for the image, so that a barrier from any stage continues the wait.
    const VkSemaphoreSubmitInfo wait = {
        .sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO,
        .semaphore = s ? s->acquired[s->slot] : VK_NULL_HANDLE,
        .stageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
    };
    const VkSemaphoreSubmitInfo signals[] = {
        {
            .sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO,
            .semaphore = d->timeline,
            .value = point,
            .stageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
        },
        {
            .sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO,
            .semaphore = s ? s->rendered[s->image] : VK_NULL_HANDLE,
            .stageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
        },
    };
    VkSemaphoreSubmitInfo waits[2] = {wait, signals[0]};
    waits[1].value = dependency;
    // Let independent command buffers overlap. Publish their serials in order,
    // so observing N also retires every frame and temporary through N.
    VkSemaphoreSubmitInfo previous = signals[0];
    previous.value = d->submitted;
    const VkSubmitInfo2 info[] = {{
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO_2,
        .commandBufferInfoCount = 1,
        .pCommandBufferInfos = &commands,
        .waitSemaphoreInfoCount = (s ? 1 : 0) + (dependency ? 1 : 0),
        .pWaitSemaphoreInfos = s ? waits : waits + 1,
        .signalSemaphoreInfoCount = s ? 1 : 0,
        .pSignalSemaphoreInfos = signals + 1,
    }, {
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO_2,
        .waitSemaphoreInfoCount = previous.value ? 1 : 0,
        .pWaitSemaphoreInfos = &previous,
        .signalSemaphoreInfoCount = 1,
        .pSignalSemaphoreInfos = signals,
    }};
    r = d->vkQueueSubmit2(lane ? d->workers[lane - 1] : d->queue, 2, info, VK_NULL_HANDLE);
    if (r != VK_SUCCESS) {
        return vk_error("vkQueueSubmit2", r);
    }
    d->submitted = point;
    f->point = point;
    d->frame = (d->frame + 1) % LRHI_FRAMES;
    return lrhi_ok_u64(point);
}

LRHI_API lean_obj_res lrhi_vk_completed(b_lean_obj_arg device) {
    vk_device* d = vk_get(device);
    uint64_t value = 0;
    const VkResult r = d->vkGetSemaphoreCounterValue(d->device, d->timeline, &value);
    return r == VK_SUCCESS ? lrhi_ok_u64(value) : vk_error("vkGetSemaphoreCounterValue", r);
}

LRHI_API lean_obj_res lrhi_vk_wait(b_lean_obj_arg device, uint64_t point) {
    const VkResult r = vk_wait(vk_get(device), point);
    return r == VK_SUCCESS ? lrhi_ok() : vk_error("vkWaitSemaphores", r);
}

// Waits for the GPU, and destroys everything but the surface.
static void vk_display_feedback(vk_device* d, vk_swapchain* s) {
    if (!d->display_timing || !s->swapchain) return;
    PFN_vkGetPastPresentationTimingGOOGLE timings = (PFN_vkGetPastPresentationTimingGOOGLE)
        d->vkGetDeviceProcAddr(d->device, "vkGetPastPresentationTimingGOOGLE");
    if (!timings) return;
    VkPastPresentationTimingGOOGLE records[LRHI_HISTORY];
    uint32_t count = LRHI_HISTORY;
    VkResult r = timings(d->device, s->swapchain, &count, records);
    if (r != VK_SUCCESS && r != VK_INCOMPLETE) return;
    for (uint32_t i = 0; i < count; ++i) {
        const uint32_t id = records[i].presentID;
        lrhi_present_record* entry = &s->history[id % LRHI_HISTORY];
        if (entry->id == id && entry->point) entry->time = records[i].actualPresentTime;
    }
}

static void vk_clear_swapchain(vk_device* d, vk_swapchain* s) {
    d->vkDeviceWaitIdle(d->device);
    vk_display_feedback(d, s);
    for (uint32_t i = 0; i < VK_MAX_IMAGES; ++i) {
        if (s->images[i]) {
            vk_free_views(d, s->images[i]);
            free(s->images[i]);
            s->images[i] = NULL;
        }
        d->vkDestroySemaphore(d->device, s->rendered[i], NULL);
        s->rendered[i] = VK_NULL_HANDLE;
    }
    for (uint32_t i = 0; i < LRHI_FRAMES; ++i) {
        d->vkDestroySemaphore(d->device, s->acquired[i], NULL);
        s->acquired[i] = VK_NULL_HANDLE;
    }
    d->vkDestroySwapchainKHR(d->device, s->swapchain, NULL);
    s->swapchain = VK_NULL_HANDLE;
    s->count = 0;
}

static VkResult vk_create_surface(vk_device* d, vk_swapchain* s) {
#ifdef _WIN32
    const VkWin32SurfaceCreateInfoKHR info = {
        .sType = VK_STRUCTURE_TYPE_WIN32_SURFACE_CREATE_INFO_KHR,
        .hinstance = GetModuleHandleW(NULL),
        .hwnd = (HWND)(uintptr_t)s->window.id,
    };
    return ((PFN_vkCreateWin32SurfaceKHR)d->vkGetInstanceProcAddr(d->instance, "vkCreateWin32SurfaceKHR"))(
        d->instance, &info, NULL, &s->surface);
#else
    if (s->window.wayland_window) {
        if (!d->wayland_surface) return VK_ERROR_EXTENSION_NOT_PRESENT;
        const VkWaylandSurfaceCreateInfoKHR info = {
            .sType = VK_STRUCTURE_TYPE_WAYLAND_SURFACE_CREATE_INFO_KHR,
            .display = s->window.connection,
            .surface = (struct wl_surface*)(uintptr_t)s->window.id,
        };
        PFN_vkCreateWaylandSurfaceKHR create =
            (PFN_vkCreateWaylandSurfaceKHR)d->vkGetInstanceProcAddr(d->instance, "vkCreateWaylandSurfaceKHR");
        return create ? create(d->instance, &info, NULL, &s->surface) : VK_ERROR_EXTENSION_NOT_PRESENT;
    }
    if (!d->platform_surface) return VK_ERROR_EXTENSION_NOT_PRESENT;
    const VkXcbSurfaceCreateInfoKHR info = {
        .sType = VK_STRUCTURE_TYPE_XCB_SURFACE_CREATE_INFO_KHR,
        .connection = s->window.connection,
        .window = (xcb_window_t)s->window.id,
    };
    return ((PFN_vkCreateXcbSurfaceKHR)d->vkGetInstanceProcAddr(d->instance, "vkCreateXcbSurfaceKHR"))(
        d->instance, &info, NULL, &s->surface);
#endif
}

// Returns an error, or NULL.
static lean_obj_res vk_check_surface(vk_device* d, const vk_swapchain* s, uint32_t* mask) {
    VkBool32 supported = VK_FALSE;
    VkResult r = d->vkGetPhysicalDeviceSurfaceSupportKHR(d->physical, d->family, s->surface, &supported);
    if (r != VK_SUCCESS) {
        return vk_error("vkGetPhysicalDeviceSurfaceSupportKHR", r);
    }
    if (!supported) {
        return lrhi_error("Vulkan: %s cannot present to this window", d->name);
    }
    VkSurfaceFormatKHR formats[64];
    uint32_t count = 64;
    r = d->vkGetPhysicalDeviceSurfaceFormatsKHR(d->physical, s->surface, &count, formats);
    if (r != VK_SUCCESS && r != VK_INCOMPLETE) {
        return vk_error("vkGetPhysicalDeviceSurfaceFormatsKHR", r);
    }
    for (uint32_t i = 0; i < count; ++i) {
        if (formats[i].format == s->format && formats[i].colorSpace == VK_COLOR_SPACE_SRGB_NONLINEAR_KHR) {
            VkPresentModeKHR modes[16];
            uint32_t n = 16;
            r = d->vkGetPhysicalDeviceSurfacePresentModesKHR(d->physical, s->surface, &n, modes);
            if (r != VK_SUCCESS && r != VK_INCOMPLETE) return vk_error("surface present modes", r);
            for (uint32_t j = 0; j < n; ++j) {
                if (modes[j] == VK_PRESENT_MODE_FIFO_KHR) *mask |= LRHI_FIFO;
                if (modes[j] == VK_PRESENT_MODE_IMMEDIATE_KHR) *mask |= LRHI_IMMEDIATE;
                if (modes[j] == VK_PRESENT_MODE_MAILBOX_KHR) *mask |= LRHI_MAILBOX;
            }
            if (d->display_timing) *mask |= LRHI_FEEDBACK;
            if (d->swapchain_views && vk_color_views(d, s->format)) {
                VkSurfaceCapabilitiesKHR caps;
                r = d->vkGetPhysicalDeviceSurfaceCapabilitiesKHR(d->physical, s->surface, &caps);
                if (r != VK_SUCCESS) return vk_error("vkGetPhysicalDeviceSurfaceCapabilitiesKHR", r);
                const VkImageUsageFlags needed = VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT |
                                                 VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT;
                if ((caps.supportedUsageFlags & needed) == needed) *mask |= LRHI_SURFACE_VIEWS;
            }
            return NULL;
        }
    }
    return NULL;
}

LRHI_API lean_obj_res lrhi_vk_surface_modes(b_lean_obj_arg device, b_lean_obj_arg window, uint32_t format) {
    vk_device* d = vk_get(device);
    if (!d->swapchains) return lrhi_ok_u32(0);
    vk_swapchain s = {.window = lrhi_window_get(window), .format = (VkFormat)format};
    if (!s.window.id) return lrhi_error("Vulkan: the window is closed");
    VkResult r = vk_create_surface(d, &s);
    if (r != VK_SUCCESS) return vk_error("creating a surface", r);
    uint32_t mask = 0;
    lean_obj_res error = vk_check_surface(d, &s, &mask);
    d->vkDestroySurfaceKHR(d->instance, s.surface, NULL);
    return error ? error : lrhi_ok_u32(mask);
}

LRHI_API lean_obj_res lrhi_vk_create_swapchain(b_lean_obj_arg device, b_lean_obj_arg window, uint32_t format, uint32_t mode, uint32_t view_format) {
    vk_device* d = vk_get(device);
    if (!d->swapchains) {
        return lrhi_error("Vulkan: %s cannot present to windows", d->name);
    }
    const lrhi_window native = lrhi_window_get(window);
    if (!native.id) {
        return lrhi_error("Vulkan: the window is closed");
    }
    vk_swapchain* s = calloc(1, sizeof *s);
    if (!s) {
        lean_internal_panic_out_of_memory();
    }
    s->window = native;
    s->format = (VkFormat)format;
    s->view_format = (VkFormat)view_format;
    const VkResult r = vk_create_surface(d, s);
    uint32_t mask = 0;
    lean_obj_res error = r == VK_SUCCESS ? vk_check_surface(d, s, &mask) : vk_error("creating a surface", r);
    if (!error && !mask) error = lrhi_error("Vulkan: this window cannot show the format %u", format);
    if (!error && !(mask & mode)) error = lrhi_error("Vulkan: unsupported present mode");
    if (!error && view_format && !(mask & LRHI_SURFACE_VIEWS))
        error = lrhi_error("Vulkan: unsupported swapchain view format");
    s->mode = mode == LRHI_IMMEDIATE ? VK_PRESENT_MODE_IMMEDIATE_KHR :
              mode == LRHI_MAILBOX ? VK_PRESENT_MODE_MAILBOX_KHR : VK_PRESENT_MODE_FIFO_KHR;
    if (error) {
        d->vkDestroySurfaceKHR(d->instance, s->surface, NULL);
        free(s);
        return error;
    }
    return lrhi_ok_u64((uint64_t)(uintptr_t)s);
}

LRHI_API lean_obj_res lrhi_vk_destroy_swapchain(b_lean_obj_arg device, uint64_t swapchain) {
    vk_device* d = vk_get(device);
    vk_swapchain* s = (vk_swapchain*)(uintptr_t)swapchain;
    vk_clear_swapchain(d, s);
    d->vkDestroySurfaceKHR(d->instance, s->surface, NULL);
    free(s);
    return lrhi_ok();
}

// Takes the images of the new swapchain, and makes a view and a semaphore for each.
static lean_obj_res vk_adopt_images(vk_device* d, vk_swapchain* s) {
    VkImage images[VK_MAX_IMAGES];
    s->count = VK_MAX_IMAGES;
    VkResult r = d->vkGetSwapchainImagesKHR(d->device, s->swapchain, &s->count, images);
    if (r != VK_SUCCESS) {
        return vk_error("vkGetSwapchainImagesKHR", r);
    }
    const VkSemaphoreCreateInfo semaphore = {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO};
    for (uint32_t i = 0; i < s->count; ++i) {
        vk_texture* t = calloc(1, sizeof *t + sizeof(VkImageView));
        if (!t) {
            lean_internal_panic_out_of_memory();
        }
        t->image = images[i];
        t->format = s->format;
        t->volume = 1;
        t->mips = 1;
        t->view_count = 1;
        s->images[i] = t;
        const VkImageViewCreateInfo view = {
            .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO,
            .image = images[i],
            .viewType = VK_IMAGE_VIEW_TYPE_2D,
            .format = s->format,
            .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1},
        };
        r = d->vkCreateImageView(d->device, &view, NULL, &t->views[0]);
        if (r != VK_SUCCESS) {
            return vk_error("vkCreateImageView", r);
        }
        r = d->vkCreateSemaphore(d->device, &semaphore, NULL, &s->rendered[i]);
        if (r != VK_SUCCESS) {
            return vk_error("vkCreateSemaphore", r);
        }
    }
    for (uint32_t i = 0; i < LRHI_FRAMES; ++i) {
        r = d->vkCreateSemaphore(d->device, &semaphore, NULL, &s->acquired[i]);
        if (r != VK_SUCCESS) {
            return vk_error("vkCreateSemaphore", r);
        }
    }
    return NULL;
}

static VkExtent2D vk_window_extent(const lrhi_window* window, const VkSurfaceCapabilitiesKHR* caps) {
    if (caps->currentExtent.width != UINT32_MAX) return caps->currentExtent;
    int width = 0, height = 0;
    if (window->framebuffer_size) window->framebuffer_size(window->wayland_window, &width, &height);
    if (width <= 0 || height <= 0) return (VkExtent2D){0};
    VkExtent2D size = {(uint32_t)width, (uint32_t)height};
    if (size.width < caps->minImageExtent.width) size.width = caps->minImageExtent.width;
    if (size.height < caps->minImageExtent.height) size.height = caps->minImageExtent.height;
    if (size.width > caps->maxImageExtent.width) size.width = caps->maxImageExtent.width;
    if (size.height > caps->maxImageExtent.height) size.height = caps->maxImageExtent.height;
    return size;
}

LRHI_API lean_obj_res lrhi_vk_configure_swapchain(b_lean_obj_arg device, uint64_t swapchain) {
    vk_device* d = vk_get(device);
    vk_swapchain* s = (vk_swapchain*)(uintptr_t)swapchain;
    vk_clear_swapchain(d, s);
    VkSurfaceCapabilitiesKHR surface;
    VkResult r = d->vkGetPhysicalDeviceSurfaceCapabilitiesKHR(d->physical, s->surface, &surface);
    if (r != VK_SUCCESS) {
        return vk_error("vkGetPhysicalDeviceSurfaceCapabilitiesKHR", r);
    }
    const VkExtent2D extent = vk_window_extent(&s->window, &surface);
    if (extent.width == 0 || extent.height == 0) {
        return lrhi_ok_u64(0);
    }
    const VkImageUsageFlags usage =
        VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT |
        (s->view_format ? VK_IMAGE_USAGE_SAMPLED_BIT : 0);
    if ((surface.supportedUsageFlags & usage) != usage) {
        return lrhi_error("Vulkan: %s cannot copy the images of a window", d->name);
    }
    // One more than the system needs, so that acquiring rarely waits for it.
    uint32_t count = surface.minImageCount + 1;
    if (surface.maxImageCount && count > surface.maxImageCount) {
        count = surface.maxImageCount;
    }
    const VkFormat pair[] = {s->format, s->view_format};
    const VkImageFormatListCreateInfo formats = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_FORMAT_LIST_CREATE_INFO, .viewFormatCount = 2, .pViewFormats = pair,
    };
    const VkSwapchainCreateInfoKHR info = {
        .sType = VK_STRUCTURE_TYPE_SWAPCHAIN_CREATE_INFO_KHR,
        .pNext = s->view_format ? &formats : NULL,
        .flags = s->view_format ? VK_SWAPCHAIN_CREATE_MUTABLE_FORMAT_BIT_KHR : 0,
        .surface = s->surface,
        .minImageCount = count,
        .imageFormat = s->format,
        .imageColorSpace = VK_COLOR_SPACE_SRGB_NONLINEAR_KHR,
        .imageExtent = extent,
        .imageArrayLayers = 1,
        .imageUsage = usage,
        .preTransform = surface.currentTransform,
        .compositeAlpha = surface.supportedCompositeAlpha & VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR
                              ? VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR
                              : surface.supportedCompositeAlpha & (0u - surface.supportedCompositeAlpha),
        .presentMode = s->mode,
        .clipped = VK_FALSE,                     // Commands may read the image back.
    };
    r = d->vkCreateSwapchainKHR(d->device, &info, NULL, &s->swapchain);
    if (r != VK_SUCCESS) {
        return vk_error("vkCreateSwapchainKHR", r);
    }
    lean_obj_res error = vk_adopt_images(d, s);
    return error ? error : lrhi_ok_u64(lrhi_pack_size(extent.width, extent.height));
}

LRHI_API lean_obj_res lrhi_vk_acquire_image(b_lean_obj_arg device, uint64_t swapchain, uint32_t slot) {
    vk_device* d = vk_get(device);
    vk_swapchain* s = (vk_swapchain*)(uintptr_t)swapchain;
    const VkResult r =
        d->vkAcquireNextImageKHR(d->device, s->swapchain, UINT64_MAX, s->acquired[slot], VK_NULL_HANDLE, &s->image);
    if (r == VK_ERROR_OUT_OF_DATE_KHR) {
        return lrhi_ok_u64(0);
    }
    if (r != VK_SUCCESS && r != VK_SUBOPTIMAL_KHR) {
        return vk_error("vkAcquireNextImageKHR", r);
    }
    s->slot = slot;
    return lrhi_ok_u64((uint64_t)(uintptr_t)s->images[s->image]);
}

LRHI_API lean_obj_res lrhi_vk_present(b_lean_obj_arg device, uint64_t swapchain, uint64_t point) {
    vk_device* d = vk_get(device);
    vk_swapchain* s = (vk_swapchain*)(uintptr_t)swapchain;
    vk_display_feedback(d, s);
    const uint32_t id = ++s->serial;
    lrhi_present_record* entry = &s->history[id % LRHI_HISTORY];
    *entry = (lrhi_present_record){.point = point, .id = id};
    const VkPresentTimeGOOGLE time = {.presentID = id};
    const VkPresentTimesInfoGOOGLE timing = {
        .sType = VK_STRUCTURE_TYPE_PRESENT_TIMES_INFO_GOOGLE, .swapchainCount = 1, .pTimes = &time,
    };
    const VkPresentInfoKHR info = {
        .pNext = d->display_timing ? &timing : NULL,
        .sType = VK_STRUCTURE_TYPE_PRESENT_INFO_KHR,
        .waitSemaphoreCount = 1,
        .pWaitSemaphores = &s->rendered[s->image],
        .swapchainCount = 1,
        .pSwapchains = &s->swapchain,
        .pImageIndices = &s->image,
    };
    const VkResult r = d->vkQueuePresentKHR(d->queue, &info);
    if (r == VK_ERROR_OUT_OF_DATE_KHR) entry->time = LRHI_DROPPED;
    const bool stale = r == VK_ERROR_OUT_OF_DATE_KHR || r == VK_SUBOPTIMAL_KHR;
    return r == VK_SUCCESS || stale ? lean_io_result_mk_ok(lean_box(stale)) : vk_error("vkQueuePresentKHR", r);
}

LRHI_API lean_obj_res lrhi_vk_presented_time(b_lean_obj_arg device, uint64_t swapchain, uint64_t point) {
    vk_device* d = vk_get(device);
    vk_swapchain* s = (vk_swapchain*)(uintptr_t)swapchain;
    if (!d->display_timing) return lrhi_ok_u64(LRHI_UNSUPPORTED);
    vk_display_feedback(d, s);
    for (unsigned i = 0; i < LRHI_HISTORY; ++i)
        if (s->history[i].point == point) return lrhi_ok_u64(s->history[i].time);
    return lrhi_ok_u64(LRHI_UNKNOWN);
}
