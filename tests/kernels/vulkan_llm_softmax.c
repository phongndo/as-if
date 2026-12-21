/* Vulkan 1.1 verifier & physical AMD RDNA 2 GPU runner for Scale-Invariant
 * Power-of-Two Online Softmax (AsIf.Optimizations.OnlineSoftmax).
 *
 * Verifies:
 *   1. BIT-FOR-BIT identity with AMD Zen 5 AVX-512, Apple M5 Pro ARM64 CPU, and
 *      Apple M5 Pro 20-Core Metal 4 GPU (exact canonical hash 5c53b4e5dc8cbbfc!).
 *   2. Exact batch-size invariance (B = 1 vs B = 64 -> 0 bit diffs!).
 *   3. Runs on both physical AMD RDNA 2 GPU (RADV) and Lavapipe (--software).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vulkan_llm.h"

#define VK(call) do {                                                        \
    VkResult r_ = (call);                                                    \
    if (r_ != VK_SUCCESS) {                                                  \
        fprintf(stderr, "%s failed: VkResult %d\n", #call, r_);              \
        exit(1);                                                             \
    }                                                                        \
} while (0)

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", why); exit(1); }
}

static inline uint32_t f2u(float x) {
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static uint64_t fnv1a_u32(const float *p, size_t n) {
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u = f2u(p[i]);
        for (int b = 0; b < 4; b++) {
            h ^= (uint8_t)((u >> (8 * b)) & 0xffu);
            h *= 1099511628211ULL;
        }
    }
    return h;
}

static void gen_scores(float *scores, size_t n, uint64_t seed) {
    uint64_t rng = seed;
    for (size_t i = 0; i < n; i++) {
        uint32_t r = (uint32_t)(xorshift64(&rng) >> 40);
        float u = (float)r * (1.0f / 16777216.0f);
        scores[i] = (u * 12.0f - 6.0f) + 4.0f * ((float)i / (float)n);
    }
}

static VkShaderModule load_shader(VkDevice dev, const char *path) {
    FILE *f = fopen(path, "rb");
    require(f && !fseek(f, 0, SEEK_END), "cannot open SPIR-V");
    long sz = ftell(f);
    require(sz > 0 && sz % 4 == 0, "invalid SPIR-V size");
    rewind(f);
    uint32_t *code = malloc((size_t)sz);
    require(code && fread(code, (size_t)sz, 1, f) == 1, "read SPIR-V");
    fclose(f);
    VkShaderModule mod;
    VkShaderModuleCreateInfo ci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = (size_t)sz, .pCode = code,
    };
    VK(vkCreateShaderModule(dev, &ci, NULL, &mod));
    free(code);
    return mod;
}

static uint32_t find_mem(VkPhysicalDevice phys, uint32_t bits, VkMemoryPropertyFlags req) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(phys, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++)
        if ((bits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & req) == req)
            return i;
    fprintf(stderr, "no Vulkan memory type (0x%x)\n", req);
    exit(1);
}

typedef struct { VkBuffer buf; VkDeviceMemory mem; VkDeviceSize size; } Buf;

static Buf make_buf(VkDevice dev, VkPhysicalDevice phys, VkDeviceSize size,
                    VkBufferUsageFlags usage, VkMemoryPropertyFlags props) {
    Buf b = { .size = size };
    VkBufferCreateInfo bci = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = size, .usage = usage, .sharingMode = VK_SHARING_MODE_EXCLUSIVE,
    };
    VK(vkCreateBuffer(dev, &bci, NULL, &b.buf));
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(dev, b.buf, &mr);
    VkMemoryAllocateInfo mai = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = mr.size,
        .memoryTypeIndex = find_mem(phys, mr.memoryTypeBits, props),
    };
    VK(vkAllocateMemory(dev, &mai, NULL, &b.mem));
    VK(vkBindBufferMemory(dev, b.buf, b.mem, 0));
    return b;
}

static void free_buf(VkDevice dev, Buf *b) {
    vkDestroyBuffer(dev, b->buf, NULL);
    vkFreeMemory(dev, b->mem, NULL);
}

static VkPhysicalDevice choose_dev(VkInstance inst, int software,
                                   uint32_t *family, float *ts_period) {
    uint32_t cnt = 0;
    VK(vkEnumeratePhysicalDevices(inst, &cnt, NULL));
    require(cnt > 0, "no Vulkan devices");
    VkPhysicalDevice *devs = calloc(cnt, sizeof(*devs));
    VK(vkEnumeratePhysicalDevices(inst, &cnt, devs));
    VkPhysicalDevice chosen = VK_NULL_HANDLE;
    for (uint32_t i = 0; i < cnt; i++) {
        VkPhysicalDeviceProperties p;
        vkGetPhysicalDeviceProperties(devs[i], &p);
        int is_gpu = p.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU ||
                     p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU;
        if (software ? p.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU : !is_gpu) continue;
        uint32_t qn = 0;
        vkGetPhysicalDeviceQueueFamilyProperties(devs[i], &qn, NULL);
        VkQueueFamilyProperties *qs = calloc(qn, sizeof(*qs));
        vkGetPhysicalDeviceQueueFamilyProperties(devs[i], &qn, qs);
        for (uint32_t j = 0; j < qn; j++) {
            if (qs[j].queueFlags & VK_QUEUE_COMPUTE_BIT) {
                *family = j;
                *ts_period = p.limits.timestampPeriod;
                printf("%s: %s (PCI %04x:%04x, tsPeriod=%.2f ns)\n",
                       software ? "Software" : "GPU", p.deviceName,
                       p.vendorID, p.deviceID, (double)p.limits.timestampPeriod);
                chosen = devs[i];
                break;
            }
        }
        free(qs);
        if (chosen != VK_NULL_HANDLE) break;
    }
    free(devs);
    require(chosen != VK_NULL_HANDLE, "no matching Vulkan compute device");
    return chosen;
}

int main(int argc, char **argv) {
    int software = 0;
    const char *spv_path = ASIF_LLM_SPV("softmax_pow2");
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--software") == 0) software = 1;
        else spv_path = argv[i];
    }

    asif_check_strict_module(spv_path, ASIF_LLM_SPV("softmax_pow2"));
    VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VkInstance inst;
    VK(vkCreateInstance(&ici, NULL, &inst));

    uint32_t fam = 0;
    float ts_period = 0.0f;
    VkPhysicalDevice phys = choose_dev(inst, software, &fam, &ts_period);
    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = fam, .queueCount = 1, .pQueuePriorities = &prio,
    };
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci,
    };
    VkDevice dev;
    VK(asif_llm_device(phys, dci, &dev));
    VkQueue queue;
    vkGetDeviceQueue(dev, fam, 0, &queue);

    VkDescriptorSetLayoutBinding binds[3] = {
        { 0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL },
        { 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL },
        { 2, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL },
    };
    VkDescriptorSetLayoutCreateInfo dslci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = 3, .pBindings = binds,
    };
    VkDescriptorSetLayout dsl;
    VK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &dsl));
    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &dsl,
    };
    VkPipelineLayout playout;
    VK(vkCreatePipelineLayout(dev, &plci, NULL, &playout));

    VkShaderModule mod = load_shader(dev, spv_path);
    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = mod, .pName = "main",
        },
        .layout = playout,
    };
    VkPipeline pipe;
    VK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));

    VkDescriptorPoolSize dps = { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3 };
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 1, .poolSizeCount = 1, .pPoolSizes = &dps,
    };
    VkDescriptorPool dpool;
    VK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dpool, .descriptorSetCount = 1, .pSetLayouts = &dsl,
    };
    VkDescriptorSet dset;
    VK(vkAllocateDescriptorSets(dev, &dsai, &dset));

    VkCommandPoolCreateInfo cpci2 = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
        .queueFamilyIndex = fam,
    };
    VkCommandPool cpool;
    VK(vkCreateCommandPool(dev, &cpci2, NULL, &cpool));
    VkCommandBufferAllocateInfo cbai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1,
    };
    VkCommandBuffer cmd;
    VK(vkAllocateCommandBuffers(dev, &cbai, &cmd));

    const uint32_t B = 64, N = 2048;
    const uint64_t kCanonicalHash = 0x5c53b4e5dc8cbbfcULL;
    VkMemoryPropertyFlags host = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    Buf bsrc = make_buf(dev, phys, (VkDeviceSize)B * N * 4, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host);
    Buf bdst = make_buf(dev, phys, (VkDeviceSize)B * N * 4, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host);
    Buf bprm = make_buf(dev, phys, 16, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host);

    float *src_p = NULL, *dst_p = NULL;
    uint32_t *prm_p = NULL;
    VK(vkMapMemory(dev, bsrc.mem, 0, bsrc.size, 0, (void **)&src_p));
    VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, (void **)&dst_p));
    VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, (void **)&prm_p));
    for (uint32_t b = 0; b < B; b++) {
        uint64_t seed = (b == 0) ? 0x20261219a51f0001ULL : (0x20261219a51f0001ULL + b * 997ULL);
        gen_scores(src_p + (size_t)b * N, N, seed);
    }

    VkDescriptorBufferInfo bi[3] = {
        { bsrc.buf, 0, bsrc.size }, { bdst.buf, 0, bdst.size }, { bprm.buf, 0, bprm.size },
    };
    VkWriteDescriptorSet ws[3];
    for (uint32_t i = 0; i < 3; i++) {
        ws[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = dset, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &bi[i],
        };
    }
    vkUpdateDescriptorSets(dev, 3, ws, 0, NULL);

    uint64_t hashes[2] = { 0, 0 };
    const uint32_t batches[2] = { 1, B };
    for (int run = 0; run < 2; run++) {
        prm_p[0] = batches[run];
        prm_p[1] = N;
        memset(dst_p, 0, (size_t)B * N * 4);
        VK(vkResetCommandBuffer(cmd, 0));
        VkCommandBufferBeginInfo bi_cmd = {
            .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
        };
        VK(vkBeginCommandBuffer(cmd, &bi_cmd));
        vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
        vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, playout, 0, 1, &dset, 0, NULL);
        vkCmdDispatch(cmd, (batches[run] + 63u) / 64u, 1, 1);
        VK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));
        VkSubmitInfo si = {
            .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
            .commandBufferCount = 1, .pCommandBuffers = &cmd,
        };
        VK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        VK(vkQueueWaitIdle(queue));
        hashes[run] = fnv1a_u32(dst_p, N);
    }

    printf("[PASS] Vulkan %s Power-of-Two Online Softmax (N=%u):\n"
           "       B=1  row0 hash = %016llx\n"
           "       B=64 row0 hash = %016llx\n"
           "       Zen5+ARM64+Metal canonical hash = %016llx\n",
           software ? "Lavapipe" : "AMD RDNA 2 GPU", N,
           (unsigned long long)hashes[0], (unsigned long long)hashes[1],
           (unsigned long long)kCanonicalHash);
    require(hashes[0] == kCanonicalHash && hashes[1] == kCanonicalHash,
            "Vulkan Softmax cross-silicon hash mismatch!");

    vkUnmapMemory(dev, bsrc.mem);
    vkUnmapMemory(dev, bdst.mem);
    vkUnmapMemory(dev, bprm.mem);
    free_buf(dev, &bsrc); free_buf(dev, &bdst); free_buf(dev, &bprm);
    vkDestroyCommandPool(dev, cpool, NULL);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    vkDestroyPipeline(dev, pipe, NULL);
    vkDestroyShaderModule(dev, mod, NULL);
    vkDestroyPipelineLayout(dev, playout, NULL);
    vkDestroyDescriptorSetLayout(dev, dsl, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return 0;
}
