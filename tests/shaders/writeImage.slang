[vk::image_format("r32f")]
RWTexture2D<float> target;

[shader("compute")]
[numthreads(8, 8, 1)]
void writeImage(uint3 id : SV_DispatchThreadID) {
    target[id.xy] = float(id.x + 8 * id.y);
}
