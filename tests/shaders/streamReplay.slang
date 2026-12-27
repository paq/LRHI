struct StreamVertex { float4 position; float4 color; };
StructuredBuffer<StreamVertex> captured;
struct Output { float4 position : SV_Position; float4 color : COLOR; };
[shader("vertex")]
Output replay(uint id : SV_VertexID) {
    Output o;
    o.position = captured[id].position;
    o.color = captured[id].color;
    return o;
}
[shader("fragment")]
float4 pixel(Output input) : SV_Target { return input.color; }
