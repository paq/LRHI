// Writes its own depth, which LRHI does not support so far.
struct Output {
    float4 color : SV_Target0;
    float depth : SV_Depth;
};

[shader("vertex")]
float4 depthOutVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3 : -1, id == 2 ? 3 : -1, 0, 1);
}

[shader("fragment")]
Output depthOutFragment() {
    Output output;
    output.color = float4(1, 1, 1, 1);
    output.depth = 0.5;
    return output;
}
