#include "../../LRHI/Shaders/draw.slang"

struct Vertex { float2 position; };
struct Instance { float4 offset; float4 color; };
StructuredBuffer<Vertex> vertex_positions;
StructuredBuffer<Instance> instance_data;
struct Output { float4 position : SV_Position; float4 color : COLOR; };

[shader("vertex")]
Output offsetVertex(LRHIDrawID id) {
    Instance transform = instance_data[id.instanceIndex()];
    Output result;
    result.position = float4(vertex_positions[id.vertexIndex()].position + transform.offset.xy, 0, 1);
    result.color = transform.color;
    return result;
}

[shader("fragment")]
float4 offsetFragment(Output input) : SV_Target { return input.color; }
