struct Params { uint offset; uint count; uint instances; uint invert; };
[[vk::push_constant]] ConstantBuffer<Params> params;
ByteAddressBuffer condition;
RWByteAddressBuffer records;

[shader("compute")]
[numthreads(1, 1, 1)]
void predicateDraw() {
    bool enabled = (condition.Load(params.offset) != 0) != (params.invert != 0);
    // First vertex/index, base vertex and first instance are all zero.
    records.Store4(0, uint4(enabled ? params.count : 0, params.instances, 0, 0));
    records.Store(16, 0);
}
