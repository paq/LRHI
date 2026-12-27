struct Tint { float4 color; };
[[vk::push_constant]] ConstantBuffer<Tint> tint;

[shader("vertex")]
float4 pushVertex(uint id : SV_VertexID) : SV_Position {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0.0, 1.0);
}

[shader("vertex")]
float4 quadVertex(uint id : SV_VertexID) : SV_Position {
    return float4((id & 1) != 0 ? 1 : -1, (id & 2) != 0 ? 1 : -1, 0, 1);
}

[shader("fragment")]
float4 pushFragment() : SV_Target { return tint.color; }
