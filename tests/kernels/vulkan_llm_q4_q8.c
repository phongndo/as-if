/* Vulkan 1.1 host harness for Bit-Exact Q4_0 x Q8_0 Quantized LLM Linear Layer.
 * Runs kernels/vulkan/llm_q4_q8.spvasm on real AMD RDNA 2 GPU (or Lavapipe
 * software control) at BOTH B=1 and B=16 (M=1024, K=4096) and verifies
 * 0/16384 bit diffs against Zen 5 AVX-512 VNNI (hash 88f781674f057025). */
#define _POSIX_C_SOURCE 200809L
#include "../../kernels/x86_64/llm_quantdot.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "vulkan_llm.h"

#define VK_CHECK(x) do { VkResult _r = (x); if (_r != VK_SUCCESS) { \
    fprintf(stderr, "Vulkan error %d at %s:%d\n", (int)_r, __FILE__, __LINE__); exit(1); \
} } while (0)

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static uint64_t fnv1a_word32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)f32_bits(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

static void gen_q4_weights(AsIfQ4Block *W, size_t M, size_t NB) {
    for (size_t m = 0; m < M; m++) {
        for (size_t b = 0; b < NB; b++) {
            size_t idx = m * NB + b;
            uint32_t s = hash32((uint32_t)(idx * 2654435761u + 0x1234567u));
            W[idx].scale = 0.005f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.03f;
            for (int j = 0; j < 16; j++) {
                uint32_t r = hash32((uint32_t)(idx * 31u + (uint32_t)j + 0x9e3779b9u));
                W[idx].qs[j] = (uint8_t)(r & 0xFFu);
            }
        }
    }
}

static void gen_q8_token(AsIfQ8Block *X, size_t NB, uint32_t tok_seed) {
    for (size_t b = 0; b < NB; b++) {
        uint32_t s = hash32((uint32_t)(b * 2246822519u + tok_seed));
        X[b].scale = 0.004f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.025f;
        int32_t sum = 0;
        for (int i = 0; i < 32; i++) {
            uint32_t r = hash32((uint32_t)(b * 67u + (uint32_t)i + tok_seed * 131u));
            int8_t v = (int8_t)((int32_t)(r & 0xFFu) - 128);
            X[b].qs[i] = v;
            sum += (int32_t)v;
        }
        X[b].sum_q = sum;
    }
}

static uint32_t find_mem_type(VkPhysicalDevice pd, uint32_t bits, VkMemoryPropertyFlags props) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(pd, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++)
        if ((bits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & props) == props)
            return i;
    fprintf(stderr, "No matching Vulkan memory type\n");
    exit(1);
}

typedef struct {
    VkBuffer buf;
    VkDeviceMemory mem;
    void *mapped;
    VkDeviceSize size;
} Buf;

static Buf make_buf(VkDevice dev, VkPhysicalDevice pd, VkDeviceSize sz) {
    Buf b = {0};
    b.size = sz;
    VkBufferCreateInfo bci = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = sz,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
        .sharingMode = VK_SHARING_MODE_EXCLUSIVE
    };
    VK_CHECK(vkCreateBuffer(dev, &bci, NULL, &b.buf));
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(dev, b.buf, &mr);
    VkMemoryAllocateInfo mai = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = mr.size,
        .memoryTypeIndex = find_mem_type(pd, mr.memoryTypeBits,
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)
    };
    VK_CHECK(vkAllocateMemory(dev, &mai, NULL, &b.mem));
    VK_CHECK(vkBindBufferMemory(dev, b.buf, b.mem, 0));
    VK_CHECK(vkMapMemory(dev, b.mem, 0, sz, 0, &b.mapped));
    return b;
}

static void free_buf(VkDevice dev, Buf *b) {
    vkUnmapMemory(dev, b->mem);
    vkDestroyBuffer(dev, b->buf, NULL);
    vkFreeMemory(dev, b->mem, NULL);
}

static uint32_t *load_spv(const char *path, size_t *out_bytes) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0 || (sz & 3) != 0) { fprintf(stderr, "Invalid SPIR-V: %s\n", path); exit(1); }
    uint32_t *buf = malloc((size_t)sz);
    if (!buf || fread(buf, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(1); }
    fclose(f);
    *out_bytes = (size_t)sz;
    return buf;
}

typedef struct { uint32_t M, NB, batch, pad; } Params;

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <llm_q4_q8.spv>\n", argv[0]); return 2; }
    enum { M = 1024, K = 4096, NB = K / 32, BATCH = 16 };

    AsIfQ4Block *W = malloc(M * NB * sizeof(AsIfQ4Block));
    AsIfQ8Block *X = malloc(BATCH * NB * sizeof(AsIfQ8Block));
    float *y_cpu = malloc(BATCH * M * sizeof(float));
    if (!W || !X || !y_cpu) return 1;

    gen_q4_weights(W, M, NB);
    for (int t = 0; t < BATCH; t++) {
        gen_q8_token(X + (size_t)t * NB, NB, (t == 0) ? 0xCAFEBABEu : (0xCAFEBABEu + (uint32_t)t * 97u));
        as_if_q4_q8_gemv_fast(W, X + (size_t)t * NB, y_cpu + (size_t)t * M, M, NB);
    }
    uint64_t cpu_hash = fnv1a_word32(y_cpu, M);

    asif_check_strict_module(argv[1], ASIF_LLM_SPV("q4_q8"));
    VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VkInstance inst;
    VK_CHECK(vkCreateInstance(&ici, NULL, &inst));

    uint32_t pcnt = 0;
    VK_CHECK(vkEnumeratePhysicalDevices(inst, &pcnt, NULL));
    if (pcnt == 0) { fprintf(stderr, "No Vulkan physical devices\n"); return 1; }
    VkPhysicalDevice *pds = malloc(pcnt * sizeof(*pds));
    VK_CHECK(vkEnumeratePhysicalDevices(inst, &pcnt, pds));
    VkPhysicalDevice pd = pds[0];
    VkPhysicalDeviceProperties props;
    vkGetPhysicalDeviceProperties(pd, &props);
    free(pds);

    uint32_t qcnt = 0;
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &qcnt, NULL);
    VkQueueFamilyProperties *qprops = malloc(qcnt * sizeof(*qprops));
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &qcnt, qprops);
    uint32_t qfam = UINT32_MAX;
    for (uint32_t i = 0; i < qcnt; i++)
        if (qprops[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qfam = i; break; }
    free(qprops);
    if (qfam == UINT32_MAX) { fprintf(stderr, "No compute queue\n"); return 1; }

    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = qfam, .queueCount = 1, .pQueuePriorities = &prio
    };
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci
    };
    VkDevice dev;
    VK_CHECK(asif_llm_device(pd, dci, &dev));
    VkQueue queue;
    vkGetDeviceQueue(dev, qfam, 0, &queue);

    size_t spv_sz = 0;
    uint32_t *spv = load_spv(argv[1], &spv_sz);
    VkShaderModuleCreateInfo smci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = spv_sz, .pCode = spv
    };
    VkShaderModule mod;
    VK_CHECK(vkCreateShaderModule(dev, &smci, NULL, &mod));
    free(spv);

    VkDescriptorSetLayoutBinding binds[6];
    for (uint32_t i = 0; i < 6; i++) {
        binds[i] = (VkDescriptorSetLayoutBinding){
            .binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT
        };
    }
    VkDescriptorSetLayoutCreateInfo dslci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = 6, .pBindings = binds
    };
    VkDescriptorSetLayout dsl;
    VK_CHECK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &dsl));
    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &dsl
    };
    VkPipelineLayout playout;
    VK_CHECK(vkCreatePipelineLayout(dev, &plci, NULL, &playout));
    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = mod, .pName = "main"
        },
        .layout = playout
    };
    VkPipeline pipe;
    VK_CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));

    Buf b_wsc = make_buf(dev, pd, M * NB * sizeof(float));
    Buf b_wqs = make_buf(dev, pd, M * NB * 4 * sizeof(uint32_t));
    Buf b_xsc = make_buf(dev, pd, BATCH * NB * sizeof(float));
    Buf b_xqs = make_buf(dev, pd, BATCH * NB * 8 * sizeof(uint32_t));
    Buf b_y   = make_buf(dev, pd, BATCH * M * sizeof(float));
    Buf b_par = make_buf(dev, pd, sizeof(Params));

    /* Pack SoA storage buffers (exact little-endian byte match to AsIfQ4Block / AsIfQ8Block) */
    float *wsc = (float *)b_wsc.mapped;
    uint32_t *wqs = (uint32_t *)b_wqs.mapped;
    for (size_t i = 0; i < M * NB; i++) {
        wsc[i] = W[i].scale;
        memcpy(wqs + i * 4, W[i].qs, 16);
    }
    float *xsc = (float *)b_xsc.mapped;
    uint32_t *xqs = (uint32_t *)b_xqs.mapped;
    for (size_t i = 0; i < BATCH * NB; i++) {
        xsc[i] = X[i].scale;
        memcpy(xqs + i * 8, X[i].qs, 32);
    }

    VkDescriptorPoolSize dps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 6 };
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 1, .poolSizeCount = 1, .pPoolSizes = &dps
    };
    VkDescriptorPool dpool;
    VK_CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dpool, .descriptorSetCount = 1, .pSetLayouts = &dsl
    };
    VkDescriptorSet dset;
    VK_CHECK(vkAllocateDescriptorSets(dev, &dsai, &dset));

    Buf *bufs[6] = { &b_wsc, &b_wqs, &b_xsc, &b_xqs, &b_y, &b_par };
    VkDescriptorBufferInfo dbis[6];
    VkWriteDescriptorSet writes[6];
    for (uint32_t i = 0; i < 6; i++) {
        dbis[i] = (VkDescriptorBufferInfo){ .buffer = bufs[i]->buf, .offset = 0, .range = bufs[i]->size };
        writes[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = dset, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &dbis[i]
        };
    }
    vkUpdateDescriptorSets(dev, 6, writes, 0, NULL);

    VkCommandPoolCreateInfo cplci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
        .queueFamilyIndex = qfam
    };
    VkCommandPool cpool;
    VK_CHECK(vkCreateCommandPool(dev, &cplci, NULL, &cpool));
    VkCommandBufferAllocateInfo cbai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1
    };
    VkCommandBuffer cmd;
    VK_CHECK(vkAllocateCommandBuffers(dev, &cbai, &cmd));

    const uint32_t batches[2] = { 1, BATCH };
    double b1_ms = 0.0, b16_ms = 0.0;
    for (int bi = 0; bi < 2; bi++) {
        uint32_t cur_b = batches[bi];
        Params p = { M, NB, cur_b, 0 };
        memcpy(b_par.mapped, &p, sizeof(p));
        memset(b_y.mapped, 0, BATCH * M * sizeof(float));

        VkCommandBufferBeginInfo cbbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
        VK_CHECK(vkBeginCommandBuffer(cmd, &cbbi));
        vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
        vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, playout, 0, 1, &dset, 0, NULL);
        vkCmdDispatch(cmd, M / 32, cur_b, 1);
        VK_CHECK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));

        VkSubmitInfo si = {
            .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
            .commandBufferCount = 1, .pCommandBuffers = &cmd
        };
        /* Warmup + timed run */
        VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        VK_CHECK(vkQueueWaitIdle(queue));
        uint64_t t0 = now_ns();
        VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        VK_CHECK(vkQueueWaitIdle(queue));
        double ms = (double)(now_ns() - t0) * 1e-6;
        if (bi == 0) b1_ms = ms; else b16_ms = ms;

        const float *gpu_out = (const float *)b_y.mapped;
        size_t diffs = 0;
        for (size_t i = 0; i < (size_t)cur_b * M; i++)
            if (f32_bits(gpu_out[i]) != f32_bits(y_cpu[i])) diffs++;
        uint64_t gpu_hash = fnv1a_word32(gpu_out, M);
        printf("Vulkan Q4_0 x Q8_0 [%s] B=%-2u (M=%d, K=%d): hash=%016llx cpu=%016llx diffs=%zu/%u (%.3f ms)\n",
               props.deviceName, cur_b, M, K,
               (unsigned long long)gpu_hash, (unsigned long long)cpu_hash,
               diffs, cur_b * M, ms);
        if (diffs != 0 || gpu_hash != cpu_hash) {
            fprintf(stderr, "FATAL: Vulkan Q4_0 x Q8_0 bit mismatch on %s (B=%u)!\n",
                    props.deviceName, cur_b);
            return 1;
        }
    }
    double gmacs_b16 = ((double)BATCH * M * K * 1e-6) / b16_ms;
    printf("PASS: Vulkan Q4_0 x Q8_0 [%s] bit-exact at B=1 (%.3f ms) & B=%d (%.3f ms, %.1f GMAC/s)!\n",
           props.deviceName, b1_ms, BATCH, b16_ms, gmacs_b16);

    vkDestroyCommandPool(dev, cpool, NULL);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_buf(dev, &b_wsc); free_buf(dev, &b_wqs);
    free_buf(dev, &b_xsc); free_buf(dev, &b_xqs);
    free_buf(dev, &b_y); free_buf(dev, &b_par);
    vkDestroyPipeline(dev, pipe, NULL);
    vkDestroyPipelineLayout(dev, playout, NULL);
    vkDestroyDescriptorSetLayout(dev, dsl, NULL);
    vkDestroyShaderModule(dev, mod, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    free(W); free(X); free(y_cpu);
    return 0;
}
