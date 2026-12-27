// output[i] = input[i], but only after `rounds` rounds of work. `zero` is zero, which the compiler
// does not know, so it cannot drop the work.
struct Params {
    uint rounds;
    uint zero;
};

ConstantBuffer<Params> params;
StructuredBuffer<uint> input;
RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(64, 1, 1)]
void late(uint3 id : SV_DispatchThreadID) {
    uint x = id.x;
    for (uint i = 0; i < params.rounds; ++i) {
        x = (x ^ (x >> 15)) * 0x2c1b3c6d + i;
    }
    output[id.x] = input[id.x] + (x & params.zero);
}
