// Reads depth, with a comparison and without.
Texture2D<float> depth;
SamplerComparisonState nearer;
SamplerState smooth;
RWStructuredBuffer<float4> output;

// The reads are in a function of their own, to see that the compiler's output tells what is compared.
float compare(Texture2D<float> texture, float2 at) {
    return texture.SampleCmpLevelZero(nearer, at, 0.4);
}

[shader("compute")]
[numthreads(1, 1, 1)]
void readDepth() {
    output[0] = float4(depth.Load(int3(0, 0, 0)), depth.Load(int3(63, 0, 0)), depth.Load(int3(0, 63, 0)),
                       depth.Load(int3(63, 63, 0)));
    output[1] = float4(compare(depth, float2(0.25, 0.25)), compare(depth, float2(0.75, 0.25)),
                       compare(depth, float2(0.25, 0.75)), compare(depth, float2(0.75, 0.75)));
    output[2] = float4(compare(depth, float2(0.5, 0.5)), depth.SampleLevel(smooth, float2(0.5, 0.5), 0), 0, 0);
}
