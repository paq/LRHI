// The arguments of a dispatch go by the names of the parameters.
namespace first { StructuredBuffer<float4> input; }
namespace second { StructuredBuffer<float4> input; }
RWStructuredBuffer<float4> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void twins() {
    output[0] = first::input[0] + second::input[0];
}
