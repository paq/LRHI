struct Tint { float4 value; };

#ifdef FLAT_REFERENCE
ConstantBuffer<Tint> frame;
ConstantBuffer<Tint> material;
Texture2D<float4> albedo;
SamplerState nearest;
#elif defined(REGISTER_ONLY)
ConstantBuffer<Tint> frame : register(b0, space0);
ConstantBuffer<Tint> material : register(b0, space1);
Texture2D<float4> albedo : register(t1, space1);
SamplerState nearest : register(s0, space2);
#else
[[vk::binding(0, 0)]] ConstantBuffer<Tint> frame : register(b0, space0);
[[vk::binding(0, 1)]] ConstantBuffer<Tint> material : register(b0, space1);
[[vk::binding(1, 1)]] Texture2D<float4> albedo : register(t1, space1);
[[vk::binding(0, 2)]] SamplerState nearest : register(s0, space2);
#endif

[shader("vertex")]
float4 setVertex(uint id : SV_VertexID) : SV_Position {
    return float4((id == 1 ? 3.0 : -1.0) + frame.value.w, id == 2 ? 3.0 : -1.0, 0, 1);
}

[shader("fragment")]
float4 setFragment() : SV_Target {
    return albedo.SampleLevel(nearest, float2(0.5), 0) * float4(frame.value.x, material.value.y, 0.5, 1);
}
