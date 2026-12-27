// Adds one to every element, so the result counts the dispatches.
RWByteAddressBuffer values;

[shader("compute")]
[numthreads(8, 8, 1)]
void accumulate(uint3 id : SV_DispatchThreadID) {
    const uint offset = 4 * (id.x + 8 * id.y);
    values.Store(offset, values.Load(offset) + 1);
}
