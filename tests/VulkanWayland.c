// Run like VulkanMappedRange.c on a Unix host. No display or Vulkan loader needed.
#include "../native/vulkan.c"
#include <assert.h>

static int display, surface;
static VkExtent2D pixels;
static void framebuffer(void* window, int* width, int* height) {
    assert(window == &pixels);
    *width = pixels.width;
    *height = pixels.height;
}

static VKAPI_ATTR VkResult VKAPI_CALL create(VkInstance instance, const VkWaylandSurfaceCreateInfoKHR* info,
                                             const VkAllocationCallbacks* alloc, VkSurfaceKHR* result) {
    assert(!instance && !alloc && result);
    assert(info->sType == VK_STRUCTURE_TYPE_WAYLAND_SURFACE_CREATE_INFO_KHR);
    assert((void*)info->display == &display && (void*)info->surface == &surface);
    return VK_SUCCESS;
}

static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL lookup(VkInstance instance, const char* name) {
    assert(!instance && !strcmp(name, "vkCreateWaylandSurfaceKHR"));
    return (PFN_vkVoidFunction)create;
}

int main(void) {
    vk_device d = {0};
    d.vkGetInstanceProcAddr = lookup;
    vk_swapchain s = {.window = {.connection = &display, .id = (uintptr_t)&surface,
                                 .wayland_window = &pixels, .framebuffer_size = framebuffer}};
    assert(vk_create_surface(&d, &s) == VK_ERROR_EXTENSION_NOT_PRESENT);
    d.wayland_surface = true;
    assert(vk_create_surface(&d, &s) == VK_SUCCESS);
    VkSurfaceCapabilitiesKHR caps = {.currentExtent = {UINT32_MAX, UINT32_MAX},
                                     .minImageExtent = {16, 16}, .maxImageExtent = {1024, 768}};
    assert(!vk_window_extent(&s.window, &caps).width);
    pixels = (VkExtent2D){640, 480};
    VkExtent2D extent = vk_window_extent(&s.window, &caps);
    assert(extent.width == 640 && extent.height == 480);
    pixels = (VkExtent2D){2048, 1};
    extent = vk_window_extent(&s.window, &caps);
    assert(extent.width == 1024 && extent.height == 16);
    pixels.height = 0;
    assert(!vk_window_extent(&s.window, &caps).width);
    pixels.height = 720;
    assert(vk_window_extent(&s.window, &caps).height == 720);
    caps.currentExtent = (VkExtent2D){800, 600};
    assert(vk_window_extent(&s.window, &caps).width == 800);
}
