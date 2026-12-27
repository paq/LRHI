[shader("vertex")]
float4 faceVertex(uint id : SV_VertexID, uint instance : SV_InstanceID) : SV_Position {
    uint triangleIndex = id / 3;
    uint corner = id % 3;
    float center = -0.75 + 0.5 * (instance * 2 + triangleIndex);
    float x = corner == 2 ? 0 : (corner == 0 ? -0.22 : 0.22);
    if (triangleIndex != instance) x = -x;
    return float4(center + x, corner == 2 ? 0.9 : -0.9, 0.5, 1);
}

[shader("fragment")]
float4 faceFragment() : SV_Target { return float4(1, 0, 0, 1); }
