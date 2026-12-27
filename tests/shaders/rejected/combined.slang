// Must be rejected: Direct3D 12 has no texture that comes with its sampler.
Sampler2D<float4> image;
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void combined() {
    output[0] = image.SampleLevel(float2(0.5, 0.5), 0);
}
