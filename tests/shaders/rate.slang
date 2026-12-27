[shader("vertex")]
float4 rateVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0.0, 1.0);
}

[shader("fragment")]
float4 rateFragment(float4 pos : SV_Position) : SV_Target {
    uint2 pixel = uint2(pos.xy);
    return float4(float((pixel.x ^ pixel.y) & 1u), 0, 0, 1);
}
