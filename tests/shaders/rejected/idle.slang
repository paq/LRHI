// Must be rejected: nothing tells whether the sampler compares.
SamplerState smooth;
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void idle() {
    output[0] = 0;
}
