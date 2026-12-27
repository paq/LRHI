Texture2D<float> shadow;
SamplerState nearest;

[shader("vertex")]
float4 shadowVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3 : -1, id == 2 ? 3 : -1, 0, 1);
}

[shader("fragment")]
float4 shadowFragment(float4 pos : SV_Position) : SV_Target {
    uint w, h;
    shadow.GetDimensions(w, h);
    float value = shadow.SampleLevel(nearest, pos.xy / float2(w, h), 0);
    float loaded = shadow.Load(int3(int2(pos.xy), 0));
    return float4(value == loaded ? value : -1, 0, 0, 1);
}
