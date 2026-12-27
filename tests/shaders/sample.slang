// Reads textures in every way that a compute shader can.
struct Params {
    float2 at;
    float level;
    float padding;
};

ConstantBuffer<Params> params;
Texture2D<float4> image;
Texture2DArray<float> layers;
Texture2D<float> level;
SamplerState smooth;
SamplerState sharp;
SamplerState repeating;
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void sampleAll() {
    output[0] = image.SampleLevel(smooth, params.at, 0);
    output[1] = image.SampleLevel(sharp, float2(0.25, 0.75), 0);
    output[2] = image.SampleLevel(smooth, params.at, params.level);
    output[3] = image.SampleLevel(smooth, float2(1.0, 0.25), 0);
    output[4] = image.SampleLevel(repeating, float2(1.0, 0.25), 0);
    // One layer, a mip level of another, and the same level as a texture of its own.
    output[5] = float4(layers.Load(int4(3, 2, 1, 0)), layers.SampleLevel(sharp, float3(0.75, 0.25, 2), 1),
                       level.Load(int3(1, 0, 0)), level.SampleLevel(sharp, float2(0.25, 0.75), 0));
}
