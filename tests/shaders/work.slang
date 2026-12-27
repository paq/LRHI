// output[i] = input[i], hashed `rounds` times. The rounds set how long a thread takes.
struct Params {
    uint rounds;
};

ConstantBuffer<Params> params;
StructuredBuffer<uint> input;
RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(64, 1, 1)]
void work(uint3 id : SV_DispatchThreadID) {
    uint x = input[id.x];
    for (uint i = 0; i < params.rounds; ++i) {
        x = (x ^ (x >> 15)) * 0x2c1b3c6d + i;
    }
    output[id.x] = x;
}
