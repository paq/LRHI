Texture2D<float> shadow;
SamplerComparisonState nearer;

[shader("vertex")]
float4 shadowVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3 : -1, id == 2 ? 3 : -1, 0, 1);
}

[shader("fragment")]
float4 shadowFragment(float4 pos : SV_Position) : SV_Target {
    float value = shadow.SampleCmpLevelZero(nearer, float2(0.5), 0.4);
    return float4(value, 0, 0, 1);
}
