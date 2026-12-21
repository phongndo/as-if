/* Vulkan RMSNorm. Repeated rows compare directly with the C model.
 * --sparse writes every output word to stdout for the integer oracle. */
#define _POSIX_C_SOURCE 200809L
#include "../../kernels/x86_64/llm_rmsnorm.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "vulkan_llm.h"
#include "../cross/rms_rows.h"

#define VK_CHECK(x) do { VkResult _r = (x); if (_r != VK_SUCCESS) { \
    fprintf(stderr, "Vulkan error %d at %s:%d\n", (int)_r, __FILE__, __LINE__); exit(1); \
} } while (0)

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static uint64_t fnv1a_f32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)f32_bits(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static void gen_rmsnorm_data(float *x, float *w, size_t d) {
    for (size_t i = 0; i < d; i++) {
        uint32_t s = (uint32_t)((i * 2654435761u) ^ 0x517cc1b7u);
        s ^= s >> 13; s *= 1274126177u; s ^= s >> 16;
        float v = ((float)(s & 0xffffu) / 32768.0f - 1.0f) * 3.0f;
        if ((i & 127) == 7) v *= 12.0f;
        x[i] = v;

        uint32_t sw = (uint32_t)((i * 2246822519u) ^ 0x9e3779b9u);
        sw ^= sw >> 15; sw *= 3266489917u; sw ^= sw >> 13;
        w[i] = 0.5f + ((float)(sw & 0xffffu) / 65536.0f) * 1.5f;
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

typedef struct {
    uint32_t n_blocks;
    uint32_t batch;
    float inv_d;
    float eps;
} RmsParams;

int main(int argc, char **argv) {
    const char *spv_path = (argc > 1) ? argv[1] : ASIF_LLM_SPV("rmsnorm_32");
    int want_soft = (argc > 2 && strcmp(argv[2], "--soft") == 0);
    int sparse = rms_width(argc, argv);

    FILE *fp = fopen(spv_path, "rb");
    if (!fp) { perror(spv_path); return 1; }
    fseek(fp, 0, SEEK_END);
    long spv_len = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    uint32_t *spv = malloc((size_t)spv_len);
    if (!spv || fread(spv, 1, (size_t)spv_len, fp) != (size_t)spv_len) return 1;
    fclose(fp);

    asif_check_strict_module(spv_path, ASIF_LLM_SPV("rmsnorm_32"));
    VkApplicationInfo ai = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &ai };
    VkInstance inst;
    VK_CHECK(vkCreateInstance(&ici, NULL, &inst));

    uint32_t ndev = 0;
    VK_CHECK(vkEnumeratePhysicalDevices(inst, &ndev, NULL));
    VkPhysicalDevice *devs = malloc(ndev * sizeof(VkPhysicalDevice));
    VK_CHECK(vkEnumeratePhysicalDevices(inst, &ndev, devs));

    VkPhysicalDevice pd = VK_NULL_HANDLE;
    VkPhysicalDeviceProperties props = {0};
    for (uint32_t i = 0; i < ndev; i++) {
        vkGetPhysicalDeviceProperties(devs[i], &props);
        int is_cpu = (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_CPU);
        if ((want_soft && is_cpu) || (!want_soft && !is_cpu)) { pd = devs[i]; break; }
    }
    if (pd == VK_NULL_HANDLE) {
        fprintf(stderr, "no matching Vulkan RMSNorm device\n");
        return 1;
    }
    fprintf(stderr, "Vulkan RMSNorm device: %s (type=%d)\n", props.deviceName, (int)props.deviceType);

    uint32_t nqf = 0;
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &nqf, NULL);
    VkQueueFamilyProperties *qfp = malloc(nqf * sizeof(VkQueueFamilyProperties));
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &nqf, qfp);
    uint32_t qfi = 0;
    for (uint32_t i = 0; i < nqf; i++) if (qfp[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qfi = i; break; }

    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = qfi, .queueCount = 1, .pQueuePriorities = &prio
    };
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci
    };
    VkDevice dev;
    VK_CHECK(asif_llm_device(pd, dci, &dev));
    VkQueue q;
    vkGetDeviceQueue(dev, qfi, 0, &q);

    VkShaderModuleCreateInfo smci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = (size_t)spv_len, .pCode = spv
    };
    VkShaderModule sm;
    VK_CHECK(vkCreateShaderModule(dev, &smci, NULL, &sm));

    VkDescriptorSetLayoutBinding bnd[4];
    for (uint32_t i = 0; i < 4; i++) {
        bnd[i] = (VkDescriptorSetLayoutBinding){
            .binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT
        };
    }
    VkDescriptorSetLayoutCreateInfo dslci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = 4, .pBindings = bnd
    };
    VkDescriptorSetLayout dsl;
    VK_CHECK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &dsl));

    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &dsl
    };
    VkPipelineLayout pl;
    VK_CHECK(vkCreatePipelineLayout(dev, &plci, NULL, &pl));

    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                   .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = sm, .pName = "main" },
        .layout = pl
    };
    VkPipeline pipe;
    VK_CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));

    const int D = sparse ? sparse : 4096, MAX_B = sparse ? RMS_ROWS : 64;
    const float eps = 1e-5f;
    float *x_row = malloc(D * sizeof(float));
    float *w_row = malloc(D * sizeof(float));
    float *y_ref = malloc(D * sizeof(float));
    uint64_t ref_hash = 0;

    Buf bx = make_buf(dev, pd, (VkDeviceSize)MAX_B * D * sizeof(float));
    Buf bw = make_buf(dev, pd, (VkDeviceSize)D * sizeof(float));
    Buf bo = make_buf(dev, pd, (VkDeviceSize)MAX_B * D * sizeof(float));
    Buf bp = make_buf(dev, pd, sizeof(RmsParams));

    if (sparse) {
        rms_inputs(bx.mapped, w_row, D);
    } else {
        gen_rmsnorm_data(x_row, w_row, D);
        as_if_rmsnorm32_scalar_row(y_ref, x_row, w_row, D, eps);
        ref_hash = fnv1a_f32(y_ref, D);
        for (int b = 0; b < MAX_B; b++)
            memcpy((float *)bx.mapped + (size_t)b * D, x_row, D * sizeof(float));
    }
    memcpy(bw.mapped, w_row, D * sizeof(float));

    VkDescriptorPoolSize dps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 4 };
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 1, .poolSizeCount = 1, .pPoolSizes = &dps
    };
    VkDescriptorPool dp;
    VK_CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dp));
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dp, .descriptorSetCount = 1, .pSetLayouts = &dsl
    };
    VkDescriptorSet ds;
    VK_CHECK(vkAllocateDescriptorSets(dev, &dsai, &ds));

    VkDescriptorBufferInfo bi[4] = {
        { bx.buf, 0, bx.size }, { bw.buf, 0, bw.size },
        { bo.buf, 0, bo.size }, { bp.buf, 0, bp.size }
    };
    VkWriteDescriptorSet wds[4];
    for (uint32_t i = 0; i < 4; i++) {
        wds[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = ds, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &bi[i]
        };
    }
    vkUpdateDescriptorSets(dev, 4, wds, 0, NULL);

    VkCommandPoolCreateInfo cmdpci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
        .queueFamilyIndex = qfi
    };
    VkCommandPool cmdp;
    VK_CHECK(vkCreateCommandPool(dev, &cmdpci, NULL, &cmdp));
    VkCommandBufferAllocateInfo cbai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = cmdp, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1
    };
    VkCommandBuffer cb;
    VK_CHECK(vkAllocateCommandBuffers(dev, &cbai, &cb));

    uint32_t batches[2] = { 1, (uint32_t)MAX_B };
    for (int bi_idx = sparse ? 1 : 0; bi_idx < 2; bi_idx++) {
        uint32_t B = batches[bi_idx];
        RmsParams prm = { D / 32, B, 1.0f / (float)D, eps };
        memcpy(bp.mapped, &prm, sizeof(prm));
        memset(bo.mapped, 0xff, (size_t)B * D * sizeof(float));

        VkCommandBufferBeginInfo cbbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
        VK_CHECK(vkBeginCommandBuffer(cb, &cbbi));
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &ds, 0, NULL);
        vkCmdDispatch(cb, B, 1, 1);
        VK_CHECK(asif_end_storage_commands(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));

        VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cb };
        uint64_t t0 = now_ns();
        VK_CHECK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE));
        VK_CHECK(vkQueueWaitIdle(q));
        uint64_t dt = now_ns() - t0;

        const float *out = (const float *)bo.mapped;
        if (sparse) {
            if (fwrite(out, 1, bo.size, stdout) != bo.size || fflush(stdout)) return 1;
            continue;
        }
        size_t diffs = 0;
        for (uint32_t b = 0; b < B; b++) {
            for (int i = 0; i < D; i++) {
                if (f32_bits(out[(size_t)b * D + (size_t)i]) != f32_bits(y_ref[i]))
                    diffs++;
            }
        }
        uint64_t h0 = fnv1a_f32(out, D);
        printf("  B=%-2u d=%d: hash=%016llx (ref=%016llx) diffs=%zu/%u  wall=%.3f ms\n",
               B, D, (unsigned long long)h0, (unsigned long long)ref_hash,
               diffs, B * (uint32_t)D, (double)dt * 1e-6);
        if (diffs != 0 || h0 != ref_hash) {
            fprintf(stderr, "FATAL: Vulkan RMSNorm mismatch!\n");
            return 1;
        }
    }

    vkDestroyCommandPool(dev, cmdp, NULL);
    vkDestroyDescriptorPool(dev, dp, NULL);
    free_buf(dev, &bx); free_buf(dev, &bw); free_buf(dev, &bo); free_buf(dev, &bp);
    vkDestroyPipeline(dev, pipe, NULL);
    vkDestroyPipelineLayout(dev, pl, NULL);
    vkDestroyDescriptorSetLayout(dev, dsl, NULL);
    vkDestroyShaderModule(dev, sm, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    free(x_row); free(w_row); free(y_ref); free(devs); free(qfp); free(spv);
    return 0;
}
