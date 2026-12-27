// LRHI has no push constants.
[[vk::push_constant]] ConstantBuffer<float4> params;
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void push() {
    output[0] = params;
}
