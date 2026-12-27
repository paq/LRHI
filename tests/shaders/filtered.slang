Texture2D<float4> atlas;
SamplerState filtering;

[shader("vertex")]
float4 filterVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0, 1);
}

[shader("fragment")]
float4 filterFragment() : SV_Target {
    float value = atlas.SampleLevel(filtering, float2(0.5, 0.5), 0.5).r;
    return float4(value, atlas.Sample(filtering, float2(0.5, 0.5)).r, atlas.Load(int3(0)).r, 1);
}
