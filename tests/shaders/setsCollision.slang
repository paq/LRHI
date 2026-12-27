[[vk::binding(3, 1)]] StructuredBuffer<uint> input;
[[vk::binding(3, 1)]] RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void setsCollision() { output[0] = input[0] + 1; }
