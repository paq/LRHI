// Covers the whole target and writes two colors.
struct Colors {
    float4 first : SV_Target0;
    float4 second : SV_Target1;
};

[shader("vertex")]
float4 pairVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0.0, 1.0);
}

[shader("fragment")]
Colors pairFragment() {
    Colors colors;
    colors.first = float4(1.0, 0.0, 0.0, 1.0);
    colors.second = float4(0.0, 1.0, 0.0, 1.0);
    return colors;
}
