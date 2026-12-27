// The planner would have to know of the write, and Vulkan of a counter.
AppendStructuredBuffer<uint> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void append() {
    output.Append(1);
}
