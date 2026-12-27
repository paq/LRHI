// output[0] and output[1] = transform * vector, from a constant and from a structured buffer.
// Memory holds the columns of a matrix one after the other.
struct Params {
    float4x4 transform;
    float4 vector;
};

ConstantBuffer<Params> params;
StructuredBuffer<float4x4> transforms;
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void matrixProduct() {
    output[0] = mul(params.transform, params.vector);
    output[1] = mul(transforms[0], params.vector);
}
