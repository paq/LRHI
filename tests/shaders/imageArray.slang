Texture2D<float> sources[2];

[shader("vertex")]
float4 arrayVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0.0, 1.0);
}

[shader("fragment")]
float4 arrayFragment() : SV_Target {
    return float4(sources[0].Load(int3(0)), sources[1].Load(int3(0)), 0, 1);
}
