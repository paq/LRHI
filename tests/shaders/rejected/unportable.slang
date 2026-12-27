// Must be rejected: Metal gives a float3 16 bytes in a constant buffer.
struct Params {
    float3 direction;
    float scale;
};

ConstantBuffer<Params> params;
RWStructuredBuffer<float> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void unportable() {
    output[0] = params.direction.x * params.scale;
}
