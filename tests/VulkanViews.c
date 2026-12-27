// Check mutable format queries and cached view lifetimes without a display or Vulkan loader.
#include "../native/vulkan.c"
#include <assert.h>

static unsigned created, destroyed;
static VkFormat expected;
static VkResult VKAPI_CALL format_properties(VkPhysicalDevice gpu, VkFormat format, VkImageType type,
        VkImageTiling tiling, VkImageUsageFlags usage, VkImageCreateFlags flags, VkImageFormatProperties* props) {
    (void)gpu;
    assert(type == VK_IMAGE_TYPE_2D && tiling == VK_IMAGE_TILING_OPTIMAL);
    assert(usage & VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT);
    assert(usage & VK_IMAGE_USAGE_SAMPLED_BIT);
    assert(flags == VK_IMAGE_CREATE_MUTABLE_FORMAT_BIT);
    if (format == VK_FORMAT_B8G8R8A8_SRGB) return VK_ERROR_FORMAT_NOT_SUPPORTED;
    props->sampleCounts = VK_SAMPLE_COUNT_1_BIT;
    return VK_SUCCESS;
}

static VkResult VKAPI_CALL create_view(VkDevice device, const VkImageViewCreateInfo* info,
                                        const VkAllocationCallbacks* allocator, VkImageView* view) {
    (void)device;
    (void)allocator;
    assert(info->format == expected);
    assert(info->subresourceRange.baseMipLevel == 2 && info->subresourceRange.levelCount == 1);
    assert(info->subresourceRange.baseArrayLayer == 3 && info->subresourceRange.layerCount == 1);
    *view = (VkImageView)(uintptr_t)++created;
    return VK_SUCCESS;
}

static void VKAPI_CALL destroy_view(VkDevice device, VkImageView view, const VkAllocationCallbacks* allocator) {
    (void)device;
    (void)allocator;
    assert(view);
    ++destroyed;
}

int main(void) {
    vk_device d = {0};
    d.vkGetPhysicalDeviceImageFormatProperties = format_properties;
    assert(vk_color_views(&d, VK_FORMAT_R8G8B8A8_SRGB));
    assert(!vk_color_views(&d, VK_FORMAT_B8G8R8A8_UNORM));
    assert(!vk_color_views(&d, VK_FORMAT_D32_SFLOAT));
    d.vkCreateImageView = create_view;
    d.vkDestroyImageView = destroy_view;
    vk_texture t = {.format = VK_FORMAT_R8G8B8A8_UNORM};
    const uint64_t one = UINT64_C(1) << 32, layer = one | 3;
    VkImageView first, cached, other;
    expected = t.format;
    assert(vk_range_view(&d, &t, one | 2, layer, &first) == VK_SUCCESS);
    expected = VK_FORMAT_R8G8B8A8_SRGB;
    const uint64_t alternate = one | ((uint64_t)expected << 16) | 2;
    assert(vk_range_view(&d, &t, alternate, layer, &other) == VK_SUCCESS);
    assert(vk_range_view(&d, &t, alternate, layer, &cached) == VK_SUCCESS);
    assert(created == 2 && cached == other && other != first);
    vk_free_views(&d, &t);
    assert(destroyed == 2 && !t.ranges);
    return 0;
}
