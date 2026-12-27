// Not every adapter has 64-bit integers.
RWStructuredBuffer<uint64_t> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void wide() {
    output[0] += 1;
}
