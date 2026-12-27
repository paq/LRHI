#include "../../LRHI/Shaders/feedback.slang"
Texture2D<float4> source;
SamplerState nearest;
RWStructuredBuffer<uint> feedback;
RWStructuredBuffer<float4> output;
[shader("compute")]
[numthreads(3, 1, 1)]
void sampleFeedback(uint3 id : SV_DispatchThreadID) {
    float2 uv = id.x < 2 ? float2(0.125, 0.125) : float2(0.875, 0.875);
    output[id.x] = lrhiSampleNearest(source, nearest, feedback, 4, uv, id.x == 1 ? 0 : 2);
}
