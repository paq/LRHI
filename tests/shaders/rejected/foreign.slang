// Metal has no SPIR-V.
RWStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void foreign() {
    output[0] = spirv_asm { result:$$uint = OpBitReverse $(1u); };
}
