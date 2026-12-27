// output[i] = input[i] * factor + bias
struct Params {
    uint factor;
    uint bias;
};

ConstantBuffer<Params> params;
StructuredBuffer<uint> input;
RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(64, 1, 1)]
void scale(uint3 id : SV_DispatchThreadID) {
    output[id.x] = input[id.x] * params.factor + params.bias;
}
