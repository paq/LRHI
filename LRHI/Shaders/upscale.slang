struct Params { uint reset; };
[[vk::push_constant]] ConstantBuffer<Params> params;
Texture2D<float> source;
Texture2D<float> history;
[vk::image_format("r32f")]
RWTexture2D<float> target;

[shader("compute")]
[numthreads(8, 8, 1)]
void upscaleScalar(uint3 id : SV_DispatchThreadID) {
    uint2 src, dst;
    source.GetDimensions(src.x, src.y);
    target.GetDimensions(dst.x, dst.y);
    if (any(id.xy >= dst)) return;
    float2 pos = (float2(id.xy) + 0.5) * float2(src) / float2(dst) - 0.5;
    int2 lo = int2(floor(pos));
    int2 hi = min(lo + 1, int2(src) - 1);
    lo = max(lo, int2(0));
    float2 t = frac(pos);
    float a = lerp(source.Load(int3(lo, 0)), source.Load(int3(hi.x, lo.y, 0)), t.x);
    float b = lerp(source.Load(int3(lo.x, hi.y, 0)), source.Load(int3(hi, 0)), t.x);
    float value = lerp(a, b, t.y);
    if (!params.reset) value = lerp(value, history.Load(int3(id.xy, 0)), 0.5);
    target[id.xy] = value;
}
