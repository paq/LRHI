struct MeshInput {
    [[vk::location(0)]] float3 pos : POSITION;
    [[vk::location(5)]] float2 uv : TEXCOORD0;
    [[vk::location(2)]] float4 transform : TEXCOORD1;
    [[vk::location(3)]] float4 tint : COLOR0;
};

struct MeshOutput {
    float4 pos : SV_Position;
    float2 uv : TEXCOORD0;
    float4 tint : COLOR0;
};

Texture2D<float4> albedo;
SamplerState nearest;

#ifdef PULL_REFERENCE
ByteAddressBuffer packedMesh;
ByteAddressBuffer packedInstances;
[shader("vertex")]
MeshOutput meshVertex(uint id : SV_VertexID, uint instance : SV_InstanceID) {
    uint vertexByte = 4 + 20 * id;
    uint instanceByte = 20 + 20 * instance;
    MeshInput v;
    v.pos = asfloat(packedMesh.Load3(vertexByte));
    v.uv = asfloat(packedMesh.Load2(vertexByte + 12));
    v.transform = asfloat(packedInstances.Load4(instanceByte));
    uint rgba = packedInstances.Load(instanceByte + 16);
    v.tint = float4(rgba & 255, (rgba >> 8) & 255, (rgba >> 16) & 255, rgba >> 24) / 255.0;
#else
[shader("vertex")]
MeshOutput meshVertex(MeshInput v) {
#endif
    MeshOutput o;
    o.pos = float4(v.pos.xy * v.transform.xy + v.transform.zw, v.pos.z, 1);
    o.uv = v.uv;
    o.tint = v.tint;
    return o;
}

[shader("fragment")]
float4 meshFragment(MeshOutput i) : SV_Target {
    return albedo.SampleLevel(nearest, i.uv, 0) * i.tint;
}
