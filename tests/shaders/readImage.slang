Texture2D<float> source;

[shader("vertex")]
float4 imageVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0.0, 1.0);
}

[shader("fragment")]
float4 imageFragment(float4 pos : SV_Position) : SV_Target {
    return float4(source.Load(int3(int2(pos.xy), 0)) / 255.0, 0, 0, 1);
}
