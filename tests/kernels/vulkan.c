/* Smoke test only. Keep the host-visible buffers out of performance claims. */
#include "vectors.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vulkan/vulkan.h>

#define VK(call) do {                                                       \
    VkResult r = (call);                                                     \
    if (r != VK_SUCCESS) {                                                   \
        fprintf(stderr, "%s failed: VkResult %d\n", #call, r);               \
        exit(1);                                                             \
    }                                                                        \
} while (0)

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "%s\n", why);
        exit(1);
    }
}

static VkShaderModule load_shader(VkDevice device, const char *path) {
    FILE *file = fopen(path, "rb");
    require(file && !fseek(file, 0, SEEK_END), "Cannot open SPIR-V module");
    long size = ftell(file);
    require(size > 0 && size % 4 == 0, "Invalid SPIR-V length");
    rewind(file);
    uint32_t *code = malloc(size);
    require(code && fread(code, size, 1, file) == 1, "Cannot read shader");
    fclose(file);
    VkShaderModule shader;
    VkShaderModuleCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = size, .pCode = code,
    };
    VK(vkCreateShaderModule(device, &info, NULL, &shader));
    free(code);
    return shader;
}

static VkPhysicalDevice choose_device(VkInstance instance, int software, uint32_t *family) {
    uint32_t count;
    VK(vkEnumeratePhysicalDevices(instance, &count, NULL));
    require(count > 0, "Vulkan reported no devices");
    VkPhysicalDevice devices[count];
    VK(vkEnumeratePhysicalDevices(instance, &count, devices));
    for (uint32_t i = 0; i < count; i++) {
        VkPhysicalDeviceProperties p;
        vkGetPhysicalDeviceProperties(devices[i], &p);
        int gpu = p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU ||
                  p.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU;
        if (software ? p.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU : !gpu) continue;
        if (p.apiVersion < VK_API_VERSION_1_1) continue;
        uint32_t n;
        vkGetPhysicalDeviceQueueFamilyProperties(devices[i], &n, NULL);
        VkQueueFamilyProperties queues[n];
        vkGetPhysicalDeviceQueueFamilyProperties(devices[i], &n, queues);
        for (uint32_t j = 0; j < n; j++) {
            if (!(queues[j].queueFlags & VK_QUEUE_COMPUTE_BIT)) continue;
            *family = j;
            printf("%s: %s (PCI %04x:%04x)\n", software ? "Software" : "GPU",
                   p.deviceName, p.vendorID, p.deviceID);
            return devices[i];
        }
    }
    fprintf(stderr, "No matching Vulkan 1.1 %s compute device\n", software ? "CPU" : "GPU");
    exit(1);
}

int main(int argc, char **argv) {
    int software = argc == 3 && !strcmp(argv[2], "--software");
    require(argc == 2 || software, "usage: test-vulkan FILE.spv [--software]");
    VkInstance instance;
    VkInstanceCreateInfo ic = {
        .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
        .pApplicationInfo = &(VkApplicationInfo){
            .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1,
        },
    };
    VK(vkCreateInstance(&ic, NULL, &instance));
    uint32_t family;
    VkPhysicalDevice physical = choose_device(instance, software, &family);
    VkDevice device;
    VkDeviceCreateInfo dc = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .queueCreateInfoCount = 1,
        .pQueueCreateInfos = &(VkDeviceQueueCreateInfo){
            .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = family,
            .queueCount = 1, .pQueuePriorities = &(float){1.0f},
        },
    };
    VK(vkCreateDevice(physical, &dc, NULL, &device));
    VkQueue queue;
    vkGetDeviceQueue(device, family, 0, &queue);

    /* A 256-byte aligned offset, with 63 canary words for excess invocations. */
    enum { groups = (vector_count + 63) / 64, stride = groups * 64 };
    VkBuffer buffer;
    VkBufferCreateInfo bc = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = 2 * stride * sizeof(uint32_t),
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, .sharingMode = VK_SHARING_MODE_EXCLUSIVE,
    };
    VK(vkCreateBuffer(device, &bc, NULL, &buffer));
    VkMemoryRequirements req;
    vkGetBufferMemoryRequirements(device, buffer, &req);
    VkPhysicalDeviceMemoryProperties mem;
    vkGetPhysicalDeviceMemoryProperties(physical, &mem);
    VkMemoryPropertyFlags flags = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                  VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    uint32_t index = 0;
    while (index < mem.memoryTypeCount && (!(req.memoryTypeBits & (1u << index)) ||
           (mem.memoryTypes[index].propertyFlags & flags) != flags)) index++;
    require(index < mem.memoryTypeCount, "This test needs host-coherent storage");
    VkDeviceMemory memory;
    VkMemoryAllocateInfo alloc = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = req.size, .memoryTypeIndex = index,
    };
    VK(vkAllocateMemory(device, &alloc, NULL, &memory));
    VK(vkBindBufferMemory(device, buffer, memory, 0));
    void *mapped;
    VK(vkMapMemory(device, memory, 0, VK_WHOLE_SIZE, 0, &mapped));
    uint32_t *src = mapped, *dst = src + stride;
    for (uint32_t i = 0; i < stride; i++) {
        src[i] = i < vector_count ? vector_word(i) : 0;
        dst[i] = 0xdeadbeef;
    }

    VkDescriptorSetLayoutBinding bindings[2];
    for (unsigned i = 0; i < 2; i++)
        bindings[i] = (VkDescriptorSetLayoutBinding){
            .binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT,
        };
    VkDescriptorSetLayout layout;
    VkDescriptorSetLayoutCreateInfo lc = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = 2, .pBindings = bindings,
    };
    VK(vkCreateDescriptorSetLayout(device, &lc, NULL, &layout));
    VkDescriptorPool pool;
    VkDescriptorPoolCreateInfo pc = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 1,
        .poolSizeCount = 1, .pPoolSizes = &(VkDescriptorPoolSize){VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 2},
    };
    VK(vkCreateDescriptorPool(device, &pc, NULL, &pool));
    VkDescriptorSet set;
    VkDescriptorSetAllocateInfo sa = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = pool,
        .descriptorSetCount = 1, .pSetLayouts = &layout,
    };
    VK(vkAllocateDescriptorSets(device, &sa, &set));
    VkDescriptorBufferInfo regions[2] = {
        {buffer, 0, vector_count * sizeof(uint32_t)},
        {buffer, stride * sizeof(uint32_t), stride * sizeof(uint32_t)},
    };
    for (unsigned i = 0; i < 2; i++) {
        VkWriteDescriptorSet write = {
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = set,
            .dstBinding = i, .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .pBufferInfo = &regions[i],
        };
        vkUpdateDescriptorSets(device, 1, &write, 0, NULL);
    }
    VkPipelineLayout pipeline_layout;
    VkPipelineLayoutCreateInfo plc = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &layout,
    };
    VK(vkCreatePipelineLayout(device, &plc, NULL, &pipeline_layout));
    VkShaderModule shader = load_shader(device, argv[1]);
    VkPipeline pipeline;
    VkComputePipelineCreateInfo cc = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .layout = pipeline_layout,
        .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                  .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = shader, .pName = "main"},
    };
    VK(vkCreateComputePipelines(device, VK_NULL_HANDLE, 1, &cc, NULL, &pipeline));

    VkCommandPool commands;
    VkCommandPoolCreateInfo ci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = family,
    };
    VK(vkCreateCommandPool(device, &ci, NULL, &commands));
    VkCommandBuffer cmd;
    VkCommandBufferAllocateInfo ca = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = commands,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1,
    };
    VK(vkAllocateCommandBuffers(device, &ca, &cmd));
    VkCommandBufferBeginInfo start = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
    VK(vkBeginCommandBuffer(cmd, &start));
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline_layout, 0, 1, &set, 0, NULL);
    vkCmdDispatch(cmd, groups, 1, 1);
    VkMemoryBarrier barrier = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
        .dstAccessMask = VK_ACCESS_HOST_READ_BIT,
    };
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
                         0, 1, &barrier, 0, NULL, 0, NULL);
    VK(vkEndCommandBuffer(cmd));
    VkSubmitInfo submit = {
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmd,
    };
    VK(vkQueueSubmit(queue, 1, &submit, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(queue));
    int failed = 0;
    for (uint32_t i = 0; i < stride; i++) {
        uint32_t x = i < vector_count ? vector_word(i) : 0;
        uint32_t want = i < vector_count ? expected_bf16(x) : 0xdeadbeef;
        if (src[i] != x || dst[i] != want) {
            fprintf(stderr, "lane=%u input=%08x source=%08x result=%08x expected=%08x\n",
                    i, x, src[i], dst[i], want);
            failed = 1;
            break;
        }
    }
    if (!failed) printf("Vulkan: %d encodings matched; %d canaries intact\n",
                        vector_count, stride - vector_count);
    vkDestroyCommandPool(device, commands, NULL);
    vkDestroyPipeline(device, pipeline, NULL);
    vkDestroyShaderModule(device, shader, NULL);
    vkDestroyPipelineLayout(device, pipeline_layout, NULL);
    vkDestroyDescriptorPool(device, pool, NULL);
    vkDestroyDescriptorSetLayout(device, layout, NULL);
    vkUnmapMemory(device, memory);
    vkDestroyBuffer(device, buffer, NULL);
    vkFreeMemory(device, memory, NULL);
    vkDestroyDevice(device, NULL);
    vkDestroyInstance(instance, NULL);
    return failed;
}
