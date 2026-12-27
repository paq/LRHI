#ifndef LRHI_DRAW_SLANG
#define LRHI_DRAW_SLANG

// Absolute indices for vertex pulling, including the offsets of direct and indexed draws.
struct LRHIDrawID {
#ifdef LRHI_DXIL
    uint index : SV_VertexID;
    uint instance : SV_InstanceID;
    int baseVertex : SV_StartVertexLocation;
    uint firstInstance : SV_StartInstanceLocation;
    uint vertexIndex() { return index + uint(baseVertex); }
    uint instanceIndex() { return firstInstance + instance; }
#else
    uint index : SV_VulkanVertexID;
    uint instance : SV_VulkanInstanceID;
    uint vertexIndex() { return index; }
    uint instanceIndex() { return instance; }
#endif
};

#endif
