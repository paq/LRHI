Texture2D<float4> encoded;
Texture2D<float4> decoded;

[shader("vertex")]
float4 viewVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3 : -1, id == 2 ? 3 : -1, 0, 1);
}

[shader("fragment")]
float4 viewFragment(float4 p : SV_Position) : SV_Target {
    int3 texel = int3(int2(p.xy), 0);
    float4 raw = encoded.Load(texel);
    return float4(raw.r, decoded.Load(texel).r, raw.b, raw.a);
}
