// Packs each texel of a 64x64 image into a number, red first.
Texture2D<float4> image;
RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(8, 8, 1)]
void texels(uint3 id : SV_DispatchThreadID) {
    const uint4 c = uint4(round(image.Load(int3(id.xy, 0)) * 255));
    output[64 * id.y + id.x] = c.r | c.g << 8 | c.b << 16 | c.a << 24;
}
