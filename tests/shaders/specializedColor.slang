[shader("vertex")]
float4 specVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0.0, 1.0);
}

[shader("fragment")]
float4 specFragment() : SV_Target {
    return float4(LRHI_SPEC_3, LRHI_SPEC_4 ? 1.0 : 0.0, LRHI_SPEC_5 < 0 ? 1.0 : 0.0, 1.0);
}
