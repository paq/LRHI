struct Params { uint index; uint value; };
[[vk::push_constant]] ConstantBuffer<Params> params;
RWByteAddressBuffer output;

[shader("compute")]
[numthreads(1, 1, 1)]
void pushCompute() {
    output.Store(4 * params.index, params.value);
}
