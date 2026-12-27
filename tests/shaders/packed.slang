StructuredBuffer<float4> leftTable;
StructuredBuffer<float4> rightTable;

[shader("vertex")]
float4 packedVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0, 1);
}

[shader("fragment")]
float4 packedFragment() : SV_Target {
    return float4(leftTable[0].x, rightTable[0].y, rightTable[0].x, 1);
}
