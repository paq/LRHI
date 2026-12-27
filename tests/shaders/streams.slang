struct Vertex { float2 position; };
struct Instance { float4 offset; float4 color; };
StructuredBuffer<Vertex> vertex_positions;
StructuredBuffer<Instance> instance_data;
struct Output { float4 position : SV_Position; float4 color : COLOR; };

[shader("vertex")]
Output streamVertex(uint v : SV_VertexID, uint i : SV_InstanceID) {
    Output result;
    result.position = float4(vertex_positions[v].position + instance_data[i].offset.xy, 0, 1);
    result.color = instance_data[i].color;
    return result;
}
[shader("fragment")]
float4 streamFragment(Output input) : SV_Target { return input.color; }
