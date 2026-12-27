// Reads its vertices from a buffer and multiplies their colors by a tint.
struct Vertex {
    float4 position;
    float4 color;
};

struct Params {
    float4 tint;
};

struct Varyings {
    float4 position : SV_Position;
    float4 color : COLOR;
};

StructuredBuffer<Vertex> vertices;
ConstantBuffer<Params> params;

[shader("vertex")]
Varyings triangleVertex(uint id : SV_VertexID) {
    Varyings output;
    output.position = vertices[id].position;
    output.color = vertices[id].color;
    return output;
}

[shader("fragment")]
float4 triangleFragment(Varyings input) : SV_Target {
    return input.color * params.tint;
}
