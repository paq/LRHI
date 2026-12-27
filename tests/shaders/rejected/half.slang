// `half` has 2 bytes on Vulkan and Metal, and 4 on Direct3D 12.
StructuredBuffer<half4> input;
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void halves() {
    output[0] = input[0];
}
