[[vk::binding(0, 0)]] StructuredBuffer<uint> input;
[[vk::binding(0, 2)]] RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void setsCompute() { output[0] = input[0] + 1; }
