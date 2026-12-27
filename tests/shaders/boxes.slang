// Draws one box for each instance.
struct Box {
    float4 color;
    float4 corners; // Left, bottom, right and top, from -1 to 1.
    float depth;
    float padding[3];
};

struct Varyings {
    float4 position : SV_Position;
    float4 color : COLOR;
};

StructuredBuffer<Box> boxes;

[shader("vertex")]
Varyings boxVertex(uint id : SV_VertexID, uint box : SV_InstanceID) {
    const Box b = boxes[box];
    const bool right = id == 1 || id == 2 || id == 4;
    const bool top = id == 2 || id == 4 || id == 5;
    Varyings output;
    output.position = float4(right ? b.corners.z : b.corners.x, top ? b.corners.w : b.corners.y, b.depth, 1);
    output.color = b.color;
    return output;
}

[shader("fragment")]
float4 boxFragment(Varyings input) : SV_Target {
    return input.color;
}

// Leaves out the left half of a target that is 64 texels wide.
[shader("fragment")]
float4 rightFragment(Varyings input) : SV_Target {
    if (input.position.x < 32) discard;
    return input.color;
}

// For a pass that only draws depth.
[shader("fragment")]
void emptyFragment(Varyings input) {}
