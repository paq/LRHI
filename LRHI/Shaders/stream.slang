// Define StreamVertex and streamVertex(uint vertexID) before including this file.
// Vertices are emitted in input order. Only complete primitives are kept.
struct StreamLimits { uint primitives; uint capacity; uint arity; uint first; };
[[vk::push_constant]] ConstantBuffer<StreamLimits> limits;
RWStructuredBuffer<StreamVertex> captured;
RWByteAddressBuffer statistics;

[shader("compute")]
[numthreads(64, 1, 1)]
void captureStream(uint3 id : SV_DispatchThreadID) {
    uint written = min(limits.primitives, limits.capacity);
    uint vertices = written * limits.arity;
    if (id.x == 0) {
        statistics.Store4(0, uint4(vertices, 1, 0, 0));
        statistics.Store2(16, uint2(written, limits.primitives));
    }
    if (id.x < vertices) captured[id.x] = streamVertex(limits.first + id.x);
}
