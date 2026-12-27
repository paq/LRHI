// Metal gives a `bool` 1 byte, and the others 4. The offsets are the same.
struct Params {
    bool2 flags;
    float2 values;
};

ConstantBuffer<Params> params;
RWStructuredBuffer<float> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void flags() {
    output[0] = params.flags.y ? params.values.x : params.values.y;
}
