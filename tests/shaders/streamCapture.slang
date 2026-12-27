struct StreamVertex { float4 position; float4 color; };
StreamVertex streamVertex(uint v) {
    uint i = v % 3;
    StreamVertex result;
    result.position = float4(i == 1 ? 3.0 : -1.0, i == 2 ? 3.0 : -1.0, 0.0, 1.0);
    result.color = v < 3 ? float4(1, 0, 0, 1) : float4(0, 1, 0, 1);
    return result;
}
#include "../../LRHI/Shaders/stream.slang"
