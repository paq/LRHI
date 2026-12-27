// Pairs of entry points that must be rejected. `fullVertex` is fine.
struct Values {
    float4 position : SV_Position;
    float4 color : COLOR;
};

[shader("vertex")]
Values fullVertex(uint id : SV_VertexID) {
    Values values;
    values.position = float4(id == 1 ? 3 : -1, id == 2 ? 3 : -1, 0, 1);
    values.color = values.position;
    return values;
}

// No backend gives a vertex shader attributes.
[shader("vertex")]
Values attributeVertex(float4 position : POSITION, float4 color : COLOR) {
    Values values;
    values.position = position;
    values.color = color;
    return values;
}

[shader("vertex")]
float4 nowhereVertex(uint id : SV_VertexID) : COLOR {
    return id;
}

[shader("vertex")]
void outVertex(uint id : SV_VertexID, out float4 position : SV_Position) {
    position = id;
}

[shader("fragment")]
float4 fullFragment(Values values) : SV_Target {
    return values.color;
}

// On Direct3D 12 `color` is in the second register for the vertex shader, and in the first one here.
[shader("fragment")]
float4 shiftedFragment(float4 color : COLOR) : SV_Target {
    return color;
}

// The same, because of a value that the vertex shader does not write.
[shader("fragment")]
float4 frontFragment(bool front : SV_IsFrontFace, Values values) : SV_Target {
    return front ? values.color : 0;
}

struct Greater {
    float4 color : SV_Target;
    float depth : SV_DepthGreaterEqual;
};

[shader("fragment")]
Greater greaterFragment(Values values) {
    return { values.color, 0.5 };
}

[shader("fragment")]
float4 outDepthFragment(Values values, out float depth : SV_Depth) : SV_Target {
    depth = 0.5;
    return values.color;
}

[shader("fragment")]
void outColorFragment(Values values, out float4 color : SV_Target) {
    color = values.color;
}

// Not every adapter has these.
[shader("fragment")]
float4 primitiveFragment(Values values, uint primitive : SV_PrimitiveID) : SV_Target {
    return primitive;
}

// A word of Metal's language.
[shader("fragment")]
float4 fragment(Values values) : SV_Target {
    return values.color;
}
