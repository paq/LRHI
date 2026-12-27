struct Output {
    float4 position : SV_Position;
#ifndef LRHI_DXIL
    float size : SV_PointSize;
#endif
};

[shader("vertex")]
float4 primitiveVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 0.515625 : -0.484375,
                             id == 2 ? 0.484375 : -0.515625, 0, 1);
}

[shader("vertex")]
Output pointVertex(uint id : SV_VertexID) {
    Output result;
    result.position = primitiveVertex(id);
#ifndef LRHI_DXIL
    result.size = 1;
#endif
    return result;
}

[shader("fragment")]
float4 primitiveFragment() : SV_Target {
    return float4(1, 0, 0, 1);
}
