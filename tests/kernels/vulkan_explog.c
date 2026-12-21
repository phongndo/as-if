/* Vulkan 1.1 verifier & physical AMD RDNA 2 GPU benchmark for As-If exact
 * monotone preimage elimination of expf(v) > 0.5f and logf(v) > -1.0f
 * (AsIf.MonotoneCompare) vs standard GLSL.std.450 Exp / Log SFU instructions.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vulkan_sync.h"

#define VK(call) do {                                                        \
    VkResult r_ = (call);                                                    \
    if (r_ != VK_SUCCESS) {                                                  \
        fprintf(stderr, "%s failed: VkResult %d\n", #call, r_);              \
        exit(1);                                                             \
    }                                                                        \
} while (0)

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "error: %s\n", why); exit(1); }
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

typedef struct {
    VkDescriptorSetLayout dsl;
    VkPipelineLayout pl;
    VkPipeline pipe;
    VkShaderModule mod;
} Pipe;

static Pipe make_pipe(VkDevice dev, const char *path) {
    Pipe p = {0};
    VkDescriptorSetLayoutBinding bs[3];
    for (uint32_t i = 0; i < 3; i++) {
        bs[i] = (VkDescriptorSetLayoutBinding){
            .binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT,
        };
    }
    VkDescriptorSetLayoutCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = 3, .pBindings = bs,
    };
    VK(vkCreateDescriptorSetLayout(dev, &dci, NULL, &p.dsl));
    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &p.dsl,
    };
    VK(vkCreatePipelineLayout(dev, &plci, NULL, &p.pl));
    p.mod = load_shader(dev, path);
    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = p.mod, .pName = "main",
        },
        .layout = p.pl,
    };
    VK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &p.pipe));
    return p;
}

static void free_pipe(VkDevice dev, Pipe *p) {
    vkDestroyPipeline(dev, p->pipe, NULL);
    vkDestroyShaderModule(dev, p->mod, NULL);
    vkDestroyPipelineLayout(dev, p->pl, NULL);
    vkDestroyDescriptorSetLayout(dev, p->dsl, NULL);
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void run_cmd(VkDevice dev, VkQueue q, VkCommandPool pool,
                    Pipe *pipe, VkDescriptorSet dset, uint32_t groups,
                    VkQueryPool qp, uint32_t reps, uint64_t *ts) {
    VkCommandBuffer cmd;
    VkCommandBufferAllocateInfo ai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = pool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
        .commandBufferCount = 1,
    };
    VK(vkAllocateCommandBuffers(dev, &ai, &cmd));
    VkCommandBufferBeginInfo bi = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
    };
    VK(vkBeginCommandBuffer(cmd, &bi));
    if (qp) vkCmdResetQueryPool(cmd, qp, 0, 2);
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe->pipe);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe->pl, 0, 1, &dset, 0, NULL);
    if (qp) vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, qp, 0);
    for (uint32_t r = 0; r < reps; r++) {
        vkCmdDispatch(cmd, groups, 1, 1);
        if (r + 1 < reps) {
            VkMemoryBarrier mb = {
                .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            };
            vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                 VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                 0, 1, &mb, 0, NULL, 0, NULL);
        }
    }
    if (qp) vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, qp, 1);
    VK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));
    VkSubmitInfo si = {
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
        .commandBufferCount = 1, .pCommandBuffers = &cmd,
    };
    VK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(q));
    if (qp && ts) {
        VK(vkGetQueryPoolResults(dev, qp, 0, 2, 2 * sizeof(uint64_t), ts,
                                 sizeof(uint64_t),
                                 VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
    }
    vkFreeCommandBuffers(dev, pool, 1, &cmd);
}

static float u2f(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static uint32_t cpu_oracle(const float *src, uint32_t i) {
    float x0 = src[i];
    uint32_t acc = 0;
    for (uint32_t j = 0; j < 64u; j++) {
        float v = x0 - src[j];
        float ex = (float)exp((double)v);
        float lg = (v > 0.0f) ? (float)log((double)v) : ((v == 0.0f) ? -INFINITY : NAN);
        if (ex > 0.5f) acc++;
        if (lg > -1.0f) acc++;
    }
    return acc;
}

int main(int argc, char **argv) {
    int software = 0, do_bench = 0;
    const char *dir = "build";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--software")) software = 1;
        else if (!strcmp(argv[i], "--bench")) do_bench = 1;
        else dir = argv[i];
    }

    VkInstance inst;
    VkInstanceCreateInfo ici = {
        .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
        .pApplicationInfo = &(VkApplicationInfo){
            .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1,
        },
    };
    VK(vkCreateInstance(&ici, NULL, &inst));

    uint32_t dcount = 0;
    VK(vkEnumeratePhysicalDevices(inst, &dcount, NULL));
    VkPhysicalDevice *devs = calloc(dcount, sizeof(*devs));
    VK(vkEnumeratePhysicalDevices(inst, &dcount, devs));
    VkPhysicalDevice phys = VK_NULL_HANDLE;
    uint32_t family = 0;
    float ts_period = 1.0f;
    for (uint32_t i = 0; i < dcount; i++) {
        VkPhysicalDeviceProperties p;
        vkGetPhysicalDeviceProperties(devs[i], &p);
        int gpu = p.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU ||
                  p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU;
        if (software ? p.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU : !gpu) continue;
        uint32_t qn = 0;
        vkGetPhysicalDeviceQueueFamilyProperties(devs[i], &qn, NULL);
        VkQueueFamilyProperties *qs = calloc(qn, sizeof(*qs));
        vkGetPhysicalDeviceQueueFamilyProperties(devs[i], &qn, qs);
        for (uint32_t j = 0; j < qn; j++) {
            if (qs[j].queueFlags & VK_QUEUE_COMPUTE_BIT) {
                phys = devs[i]; family = j; ts_period = p.limits.timestampPeriod;
                printf("%s: %s (PCI %04x:%04x, tsPeriod=%.2f ns)\n",
                       software ? "Software" : "GPU", p.deviceName,
                       p.vendorID, p.deviceID, (double)ts_period);
                break;
            }
        }
        free(qs);
        if (phys != VK_NULL_HANDLE) break;
    }
    free(devs);
    require(phys != VK_NULL_HANDLE, "no matching compute device");

    VkDevice dev;
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .queueCreateInfoCount = 1,
        .pQueueCreateInfos = &(VkDeviceQueueCreateInfo){
            .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
            .queueFamilyIndex = family, .queueCount = 1,
            .pQueuePriorities = &(float){1.0f},
        },
    };
    VK(vkCreateDevice(phys, &dci, NULL, &dev));
    VkQueue queue;
    vkGetDeviceQueue(dev, family, 0, &queue);

    VkCommandPool pool;
    VkCommandPoolCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = family,
    };
    VK(vkCreateCommandPool(dev, &cpci, NULL, &pool));

    char p_asif[256], p_base[256];
    snprintf(p_asif, sizeof(p_asif), "%s/explog_gpu_asif.spv", dir);
    snprintf(p_base, sizeof(p_base), "%s/explog_gpu_base.spv", dir);
    Pipe pipe_asif = make_pipe(dev, p_asif);
    Pipe pipe_base = make_pipe(dev, p_base);

    VkDescriptorPoolSize ps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 16 };
    VkDescriptorPool dpool;
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 4, .poolSizeCount = 1, .pPoolSizes = &ps,
    };
    VK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));

    VkMemoryPropertyFlags host_vis = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;

    const uint32_t N = 65536u;
    Buf bsrc = make_buf(dev, phys, N * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf bdst = make_buf(dev, phys, N * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf bprm = make_buf(dev, phys, 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);

    VkDescriptorSet dset;
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dpool, .descriptorSetCount = 1, .pSetLayouts = &pipe_asif.dsl,
    };
    VK(vkAllocateDescriptorSets(dev, &dsai, &dset));
    VkDescriptorBufferInfo bi[3] = {
        {bsrc.buf, 0, bsrc.size}, {bdst.buf, 0, bdst.size}, {bprm.buf, 0, bprm.size},
    };
    VkWriteDescriptorSet w[3] = {0};
    for (uint32_t i = 0; i < 3; i++) {
        w[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = dset, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &bi[i],
        };
    }
    vkUpdateDescriptorSets(dev, 3, w, 0, NULL);

    float *hin = malloc(N * sizeof(float));
    uint32_t *href = malloc(N * sizeof(uint32_t));
    uint32_t *hgot = malloc(N * sizeof(uint32_t));
    require(hin && href && hgot, "oom");

    /* First 64 entries include 0.0f so x0 - 0.0f hits exact boundary ULPs cleanly! */
    hin[0] = 0.0f;
    hin[1] = -0.0f;
    for (uint32_t i = 2; i < 64u; i++) {
        hin[i] = ((float)i - 32.0f) * 0.125f;
    }
    uint32_t idx = 64u;
    /* Adversarial boundary ULPs around expcut (0xbf317217) and logcut (0x3ebc5ab2) */
    for (int d = -64; d <= 64; d++) {
        hin[idx++] = u2f((uint32_t)(0xbf317217 + d));
        hin[idx++] = u2f((uint32_t)(0x3ebc5ab2 + d));
    }
    /* Special values */
    const uint32_t edges[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x3f800000u,
        0xbf800000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u,
        0x7fc00001u, 0x7f800005u
    };
    for (size_t k = 0; k < sizeof(edges) / sizeof(edges[0]); k++)
        hin[idx++] = u2f(edges[k]);
    /* Deterministic pseudo-random distribution covering [-4, 4] */
    uint32_t rng = 0x12345678u;
    while (idx < N) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        hin[idx++] = ((float)(rng & 0xffffu) / 65535.0f) * 8.0f - 4.0f;
    }

    for (uint32_t i = 0; i < N; i++) href[i] = cpu_oracle(hin, i);

    void *ptr;
    VK(vkMapMemory(dev, bsrc.mem, 0, bsrc.size, 0, &ptr));
    memcpy(ptr, hin, N * sizeof(float));
    vkUnmapMemory(dev, bsrc.mem);
    VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
    memcpy(ptr, &N, sizeof(N));
    vkUnmapMemory(dev, bprm.mem);

    run_cmd(dev, queue, pool, &pipe_asif, dset, N / 64u, VK_NULL_HANDLE, 1, NULL);
    VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
    memcpy(hgot, ptr, N * sizeof(uint32_t));
    vkUnmapMemory(dev, bdst.mem);
    uint32_t asif_errs = 0, base_errs = 0;
    for (uint32_t i = 0; i < N; i++) {
        if (hgot[i] != href[i]) {
            if (asif_errs < 5)
                fprintf(stderr, "ASIF MISMATCH i=%u x0=%g: gpu=%u ref=%u\n",
                        i, (double)hin[i], hgot[i], href[i]);
            asif_errs++;
        }
    }

    run_cmd(dev, queue, pool, &pipe_base, dset, N / 64u, VK_NULL_HANDLE, 1, NULL);
    VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
    memcpy(hgot, ptr, N * sizeof(uint32_t));
    vkUnmapMemory(dev, bdst.mem);
    for (uint32_t i = 0; i < N; i++) {
        if (hgot[i] != href[i]) base_errs++;
    }
    printf("explog_gpu_asif (single-fcmp preimage): %u / %u rows mismatched\n", asif_errs, N);
    printf("explog_gpu_base (GLSL Exp/Log SFU)    : %u / %u rows mismatched\n", base_errs, N);
    require(asif_errs == 0, "explog_gpu_asif had mismatches!");

    if (do_bench) {
        const uint32_t BN = 262144u; /* 262,144 * 64 = 16,777,216 (exp+log) pairs */
        const uint32_t REPS = 4u;
        const int TRIALS = 15;
        VkQueryPool qp;
        VkQueryPoolCreateInfo qpci = {
            .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
            .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 2,
        };
        VK(vkCreateQueryPool(dev, &qpci, NULL, &qp));
        Buf dsrc = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                            VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                            VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
        Buf ddst = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                            VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
        Buf stg = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_vis);
        VK(vkMapMemory(dev, stg.mem, 0, stg.size, 0, &ptr));
        float *sp = ptr;
        uint32_t r2 = 0x9e3779b9u;
        for (uint32_t i = 0; i < BN; i++) {
            r2 ^= r2 << 13; r2 ^= r2 >> 17; r2 ^= r2 << 5;
            sp[i] = ((float)(r2 & 0xffffu) / 65535.0f) * 8.0f - 4.0f;
        }
        vkUnmapMemory(dev, stg.mem);

        /* Copy stg -> dsrc */
        VkCommandBuffer cmd;
        VkCommandBufferAllocateInfo cai = {
            .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            .commandPool = pool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
            .commandBufferCount = 1,
        };
        VK(vkAllocateCommandBuffers(dev, &cai, &cmd));
        VkCommandBufferBeginInfo cbi = {
            .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
        };
        VK(vkBeginCommandBuffer(cmd, &cbi));
        VkBufferCopy cp = { 0, 0, BN * 4u };
        vkCmdCopyBuffer(cmd, stg.buf, dsrc.buf, 1, &cp);
        VK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_TRANSFER_BIT));
        VkSubmitInfo csi = {
            .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
            .commandBufferCount = 1, .pCommandBuffers = &cmd,
        };
        VK(vkQueueSubmit(queue, 1, &csi, VK_NULL_HANDLE));
        VK(vkQueueWaitIdle(queue));
        vkFreeCommandBuffers(dev, pool, 1, &cmd);

        VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
        memcpy(ptr, &BN, sizeof(BN));
        vkUnmapMemory(dev, bprm.mem);

        VkDescriptorSet bdset;
        VK(vkAllocateDescriptorSets(dev, &dsai, &bdset));
        VkDescriptorBufferInfo bbi[3] = {
            {dsrc.buf, 0, dsrc.size}, {ddst.buf, 0, ddst.size}, {bprm.buf, 0, bprm.size},
        };
        VkWriteDescriptorSet bw[3] = {0};
        for (uint32_t i = 0; i < 3; i++) {
            bw[i] = (VkWriteDescriptorSet){
                .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                .dstSet = bdset, .dstBinding = i, .descriptorCount = 1,
                .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &bbi[i],
            };
        }
        vkUpdateDescriptorSets(dev, 3, bw, 0, NULL);

        Pipe *ps2[2] = { &pipe_asif, &pipe_base };
        const char *ns[2] = { "explog_gpu_asif (fcmp)", "explog_gpu_base (Exp/Log)" };
        double med[2];
        double pairs = (double)BN * 64.0 * (double)REPS;
        printf("\nGPU Benchmark (N=%u x 64 = %.2fM exp+log pairs, reps=%u, trials=%d, device-local):\n",
               BN, (double)BN * 64.0 / 1e6, REPS, TRIALS);
        for (int k = 0; k < 2; k++) {
            double s[15];
            uint64_t ts[2];
            run_cmd(dev, queue, pool, ps2[k], bdset, BN / 64u, qp, 2, ts);
            for (int t = 0; t < TRIALS; t++) {
                run_cmd(dev, queue, pool, ps2[k], bdset, BN / 64u, qp, REPS, ts);
                s[t] = (double)(ts[1] - ts[0]) * (double)ts_period / pairs;
            }
            qsort(s, (size_t)TRIALS, sizeof(double), cmp_d);
            med[k] = s[TRIALS / 2];
            printf("  shader=%-26s median=%.4f ns/pair (p25=%.4f p75=%.4f)\n",
                   ns[k], med[k], s[TRIALS / 4], s[3 * TRIALS / 4]);
        }
        printf("  --> speedup asif vs GPU hardware Exp/Log SFU: %.2fx (0 vs %u boundary-row errors)\n",
               med[1] / med[0], base_errs);

        vkDestroyQueryPool(dev, qp, NULL);
        free_buf(dev, &dsrc); free_buf(dev, &ddst); free_buf(dev, &stg);
    }

    free(hin); free(href); free(hgot);
    free_buf(dev, &bsrc); free_buf(dev, &bdst); free_buf(dev, &bprm);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &pipe_asif); free_pipe(dev, &pipe_base);
    vkDestroyCommandPool(dev, pool, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return 0;
}
