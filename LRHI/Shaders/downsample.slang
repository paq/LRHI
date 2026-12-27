Texture2D<float> source;
[vk::image_format("r32f")]
RWTexture2D<float> target;

// Partition the source into nonempty rectangles. Odd edges contribute to the last cell.
[shader("compute")]
[numthreads(8, 8, 1)]
void downsample(uint3 id : SV_DispatchThreadID) {
    uint2 src, dst;
    source.GetDimensions(src.x, src.y);
    target.GetDimensions(dst.x, dst.y);
    if (any(id.xy >= dst)) return;
    uint2 lo = id.xy * src / dst;
    uint2 hi = (id.xy + 1) * src / dst;
    float sum = 0;
    for (uint y = lo.y; y < hi.y; ++y)
        for (uint x = lo.x; x < hi.x; ++x)
            sum += source.Load(int3(x, y, 0));
    target[id.xy] = sum / float((hi.x - lo.x) * (hi.y - lo.y));
}
