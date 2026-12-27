#include "../native/vulkan.c"
#include <assert.h>

int main(void) {
    VkPhysicalDeviceMemoryProperties props = {.memoryHeapCount = 3};
    props.memoryHeaps[0].flags = VK_MEMORY_HEAP_DEVICE_LOCAL_BIT;
    props.memoryHeaps[2].flags = VK_MEMORY_HEAP_DEVICE_LOCAL_BIT | VK_MEMORY_HEAP_MULTI_INSTANCE_BIT;
    VkDeviceSize usage[] = {7, 100, 5};
    VkDeviceSize budget[] = {UINT64_C(1) << 34, UINT64_C(1) << 35, 4000};
    assert(vk_local_total(&props, usage) == 12);
    assert(vk_local_total(&props, budget) == (UINT64_C(1) << 34) + 4000);
    props.memoryHeapCount = 0;
    assert(vk_local_total(&props, budget) == 0);
    return 0;
}
