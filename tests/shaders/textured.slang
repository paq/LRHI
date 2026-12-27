// Covers the whole target with a texture.
Texture2D<float4> image;
SamplerState smooth;

struct Varyings {
    float4 position : SV_Position;
    float2 at : TEXCOORD0;
};

[shader("vertex")]
Varyings texturedVertex(uint id : SV_VertexID) {
    Varyings output;
    output.at = float2(id == 1 ? 2.0 : 0.0, id == 2 ? 2.0 : 0.0);
    output.position = float4(output.at.x * 2.0 - 1.0, 1.0 - output.at.y * 2.0, 0.0, 1.0);
    return output;
}

[shader("fragment")]
float4 texturedFragment(Varyings input) : SV_Target {
    return image.Sample(smooth, input.at);
}
