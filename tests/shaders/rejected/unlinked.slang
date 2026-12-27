// Must be rejected: the fragment shader reads what the vertex shader does not write.
[shader("vertex")]
float4 unlinkedVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id, 0.0, 0.0, 1.0);
}

[shader("fragment")]
float4 unlinkedFragment(float4 color : COLOR) : SV_Target {
    return color;
}
