// One word per base-level tile. Record the mip actually read by nearest-clamp sampling.
float4 lrhiSampleNearest(Texture2D<float4> image, SamplerState pointClamp,
                         RWStructuredBuffer<uint> usage, uint tileSize, float2 uv, uint lod) {
    uint width, height, levels;
    image.GetDimensions(0, width, height, levels);
    uint mip = min(lod, levels - 1);
    uint2 extent = uint2(width, height);
    uint2 pixel = min(uint2(saturate(uv) * float2(extent)), extent - 1);
    uint2 tile = pixel / tileSize;
    uint index = tile.y * ((width + tileSize - 1) / tileSize) + tile.x;
    uint previous;
    InterlockedOr(usage[index], 1u << mip, previous);
    return image.SampleLevel(pointClamp, uv, float(mip));
}
