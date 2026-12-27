// Each record uses the shared native layout, with first instance zero.
RWByteAddressBuffer records;
[shader("compute")]
[numthreads(1, 1, 1)]
void makeArgs() {
    records.Store4(0, uint4(3, 1, 0, 0));
    records.Store4(16, uint4(3, 1, 0, 0));
    records.Store(32, 0);
    records.Store3(48, uint3(1, 1, 1));
    records.Store4(64, uint4(0, 1, 0, 0));
    records.Store3(80, uint3(0, 1, 1));
}
