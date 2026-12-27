RWByteAddressBuffer output;
[shader("compute")]
[numthreads(1, 1, 1)]
void specialized() {
    output.Store(0, LRHI_SPEC_7);
}
