Texture2DArray<float4> layers;
Texture3D<float4> volume;
TextureCube<float4> cube;
SamplerState nearest;
RWStructuredBuffer<float4> output;
[shader("compute")]
[numthreads(1, 1, 1)]
void viewRanges() {
    output[0] = layers.Load(int4(0, 0, 1, 0));
    output[1] = volume.Load(int4(0, 0, 1, 0));
    output[2] = cube.SampleLevel(nearest, float3(1, 0, 0), 0);
}
