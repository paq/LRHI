#include <metal_stdlib>
using namespace metal;

vertex float4 offlineVertex(uint id [[vertex_id]]) {
    return float4(id == 1 ? 3.0 : -1.0, id == 2 ? 3.0 : -1.0, 0, 1);
}

fragment float4 offlineFragment() {
    return float4(0, 1, 1, 1);
}
