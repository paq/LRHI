// Exercise native vertex format lowering without an adapter or loader.
#include "../native/vulkan.c"
#include <assert.h>

static bool reject_rgb32;
static void VKAPI_CALL format(VkPhysicalDevice gpu, VkFormat fmt, VkFormatProperties* props) {
    (void)gpu;
    props->bufferFeatures = reject_rgb32 && fmt == VK_FORMAT_R32G32B32_SFLOAT ? 0 : VK_FORMAT_FEATURE_VERTEX_BUFFER_BIT;
}

int main(void) {
    _Static_assert(sizeof(lrhi_vertex_element) == 7 * 8 + 64, "encodeVertexElements");
    _Static_assert(sizeof(lrhi_draw_buffers) == 10 * 8, "DrawBuffers.encode header");
    _Static_assert(sizeof(lrhi_vertex_buffer) == 4 * 8, "DrawBuffers.encode stream");
    vk_device d = {.vkGetPhysicalDeviceFormatProperties = format};
    const lrhi_vertex_element elements[] = {
        {.location = 1, .offset = 12, .format = 1, .stride = 20},
        {.location = 0, .offset = 0, .format = 2, .stride = 20},
        {.stream = 1, .location = 2, .format = 3, .stride = 20, .per_instance = 1},
        {.stream = 1, .location = 3, .offset = 16, .format = 14, .stride = 20, .per_instance = 1},
    };
    VkVertexInputAttributeDescription attrs[4];
    VkVertexInputBindingDescription streams[2];
    VkPipelineVertexInputStateCreateInfo info;
    assert(vk_vertex_layout(&d, elements, 4, streams, attrs, &info));
    assert(info.vertexBindingDescriptionCount == 2 && info.vertexAttributeDescriptionCount == 4);
    assert(info.pVertexBindingDescriptions == streams && info.pVertexAttributeDescriptions == attrs);
    assert(streams[0].stride == 20 && streams[0].inputRate == VK_VERTEX_INPUT_RATE_VERTEX);
    assert(streams[1].binding == 1 && streams[1].inputRate == VK_VERTEX_INPUT_RATE_INSTANCE);
    assert(attrs[0].location == 1 && attrs[0].format == VK_FORMAT_R32G32_SFLOAT && attrs[0].offset == 12);
    assert(attrs[1].location == 0 && attrs[1].format == VK_FORMAT_R32G32B32_SFLOAT && attrs[1].offset == 0);
    assert(attrs[2].binding == 1 && attrs[2].format == VK_FORMAT_R32G32B32A32_SFLOAT);
    assert(attrs[3].binding == 1 && attrs[3].format == VK_FORMAT_R8G8B8A8_UNORM && attrs[3].offset == 16);
    assert(vk_vertex_layout(&d, NULL, 0, streams, attrs, &info));
    assert(!info.vertexBindingDescriptionCount && !info.vertexAttributeDescriptionCount);
    reject_rgb32 = true;
    assert(!vk_vertex_layout(&d, elements, 4, streams, attrs, &info));
    return 0;
}
