// Descriptor layout and frame retirement tests. No Vulkan driver is required.
#include "../native/vulkan.c"
#include <assert.h>

static unsigned layouts, pools, updates, binds, resets, destroyed;
static bool full[4];

static VkResult VKAPI_CALL layout(VkDevice device, const VkDescriptorSetLayoutCreateInfo* info,
                                  const VkAllocationCallbacks* allocator, VkDescriptorSetLayout* out) {
    (void)device;
    (void)allocator;
    const VkDescriptorSetLayoutBinding* b = info->pBindings;
    if (layouts == 3) {
        assert(info->flags == VK_DESCRIPTOR_SET_LAYOUT_CREATE_PUSH_DESCRIPTOR_BIT);
    } else {
        assert(info->flags == 0);
    }
    if (layouts == 1) {
        assert(info->bindingCount == 0);
    } else {
        assert(info->bindingCount == 1 && b->binding == 0 && b->stageFlags == VK_SHADER_STAGE_COMPUTE_BIT);
        if (layouts == 2) {
            assert(b->descriptorType == VK_DESCRIPTOR_TYPE_SAMPLED_IMAGE && b->descriptorCount == 2);
        } else {
            assert(b->descriptorType == VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER && b->descriptorCount == 1);
        }
    }
    *out = (VkDescriptorSetLayout)(uintptr_t)++layouts;
    return VK_SUCCESS;
}

static VkResult VKAPI_CALL create(VkDevice device, const VkDescriptorPoolCreateInfo* info,
                                  const VkAllocationCallbacks* allocator, VkDescriptorPool* out) {
    (void)device;
    (void)allocator;
    assert(info->maxSets >= 3 && info->poolSizeCount == 5);
    *out = (VkDescriptorPool)(uintptr_t)++pools;
    assert(pools <= 3);
    return VK_SUCCESS;
}

static VkResult VKAPI_CALL allocate(VkDevice device, const VkDescriptorSetAllocateInfo* info, VkDescriptorSet* out) {
    (void)device;
    assert(info->descriptorSetCount == 3);
    const uintptr_t pool = (uintptr_t)info->descriptorPool;
    if (full[pool]) return pool == 1 ? VK_ERROR_OUT_OF_POOL_MEMORY : VK_ERROR_FRAGMENTED_POOL;
    for (uintptr_t i = 0; i < 3; ++i) {
        assert(info->pSetLayouts[i] == (VkDescriptorSetLayout)(i + 1));
        out[i] = (VkDescriptorSet)(10 * pool + i);
    }
    full[pool] = true; // Make each pool hold exactly one draw.
    return VK_SUCCESS;
}

static void VKAPI_CALL update(VkDevice device, uint32_t count, const VkWriteDescriptorSet* writes,
                               uint32_t copies, const VkCopyDescriptorSet* copy) {
    (void)device;
    (void)copy;
    assert(count == 3 && !copies);
    const uintptr_t base = 10 * (updates % 3 + 1);
    assert((uintptr_t)writes[0].dstSet == base);
    assert((uintptr_t)writes[1].dstSet == base + 2 && writes[2].dstSet == writes[1].dstSet);
    ++updates;
}

static void VKAPI_CALL bindSets(VkCommandBuffer commands, VkPipelineBindPoint point, VkPipelineLayout pipeline,
                             uint32_t first, uint32_t count, const VkDescriptorSet* sets,
                             uint32_t dynamic, const uint32_t* offsets) {
    (void)commands;
    (void)pipeline;
    (void)offsets;
    assert(point == VK_PIPELINE_BIND_POINT_COMPUTE && first == 0 && count == 3 && !dynamic);
    assert((uintptr_t)sets[0] == 10 * (binds % 3 + 1) && (uintptr_t)sets[2] == (uintptr_t)sets[0] + 2);
    ++binds;
}

static VkResult VKAPI_CALL reset(VkDevice device, VkDescriptorPool pool, VkDescriptorPoolResetFlags flags) {
    (void)device;
    assert(!flags && full[(uintptr_t)pool]);
    full[(uintptr_t)pool] = false;
    ++resets;
    return VK_SUCCESS;
}

static void VKAPI_CALL destroy(VkDevice device, VkDescriptorPool pool, const VkAllocationCallbacks* allocator) {
    (void)device;
    (void)allocator;
    assert(pool);
    ++destroyed;
}

int main(void) {
    vk_device d = {
        .vkCreateDescriptorSetLayout = layout, .vkCreateDescriptorPool = create,
        .vkAllocateDescriptorSets = allocate, .vkUpdateDescriptorSets = update, .vkCmdBindDescriptorSets = bindSets,
        .vkResetDescriptorPool = reset, .vkDestroyDescriptorPool = destroy,
    };
    vk_pipeline p = {.bind_point = VK_PIPELINE_BIND_POINT_COMPUTE, .set_count = 3,
        .bindings = {.count = 4, .at = {
            {.kind = LRHI_BINDING_UNIFORM}, {.kind = LRHI_BINDING_PUSH, .size = 16},
            {.kind = LRHI_BINDING_SAMPLED_IMAGE, .space = 2},
            {.kind = LRHI_BINDING_SAMPLED_IMAGE, .array_index = 1, .space = 2},
        }}};
    assert(vk_create_set_layouts(&d, &p, VK_SHADER_STAGE_COMPUTE_BIT) == VK_SUCCESS && layouts == 3);
    VkWriteDescriptorSet writes[3] = {0};
    const uint32_t spaces[] = {0, 2, 2};
    for (unsigned frame = 0; frame < 2; ++frame) {
        if (frame) assert(vk_reset_sets(&d, &d.frames[0]) == VK_SUCCESS);
        for (unsigned i = 0; i < 3; ++i) assert(vk_bind_sets(&d, &p, 3, writes, spaces) == VK_SUCCESS);
    }
    vk_free_pools(&d, &d.frames[0]);
    assert(pools == 3 && resets == 3 && destroyed == 3 && binds == 6 && updates == 6);
    free(p.sets);
    p.set_count = p.bindings.count = 1;
    assert(vk_create_set_layouts(&d, &p, VK_SHADER_STAGE_COMPUTE_BIT) == VK_SUCCESS && layouts == 4);
    free(p.sets);
    return 0;
}
