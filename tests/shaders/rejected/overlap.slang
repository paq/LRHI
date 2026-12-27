// Two parameters in one place.
[[vk::binding(0)]] StructuredBuffer<float4> input;
[[vk::binding(0)]] RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void overlap() {
    output[0] = input[0];
}
