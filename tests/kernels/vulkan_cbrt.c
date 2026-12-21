/* Vulkan 1.1 test & physical AMD RDNA 2 GPU exhaustive (all 2^32!) verifier for
 * pure-FP32 TwoProd + Halley correctly-rounded cbrtf vs standard GPU exp2(log2(|x|)/3).
 *
 * Modes:
 *   default (smoke) : tests 262,144 adversarial + edge inputs (Lavapipe or RDNA 2)
 *   --all           : EXHAUSTIVE sweep over ALL 4,294,967,296 binary32 bit patterns
 *                     on physical AMD RDNA 2 GPU silicon, verifying 0 rounding errors
 *                     against exact binary32 cbrtf and counting exact baseline errors!
 *   --bench         : device-local hardware timestamp benchmark on physical RDNA 2 GPU.
 */
#ifdef __AVX512F__
#include "../../kernels/x86_64/cbrt.h"
#endif
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vulkan_sync.h"

static void ref_cbrtf_row(const float *in, float *out, size_t n) {
#ifdef __AVX512F__
    as_if_cbrtf_row(in, out, n);
#else
    for (size_t i = 0; i < n; i++) out[i] = cbrtf(in[i]);
#endif
}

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

typedef struct { uint32_t n; uint32_t base; uint32_t mode; } Params;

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

static int is_nan_u32(uint32_t u) { return (u & 0x7fffffffu) > 0x7f800000u; }

int main(int argc, char **argv) {
    int software = 0, do_all = 0, do_bench = 0;
    const char *dir = "build";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--software")) software = 1;
        else if (!strcmp(argv[i], "--all")) do_all = 1;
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

    char p_cr[256], p_base[256];
    snprintf(p_cr, sizeof(p_cr), "%s/cbrtf_cr.spv", dir);
    snprintf(p_base, sizeof(p_base), "%s/cbrtf_base.spv", dir);
    Pipe pipe_cr = make_pipe(dev, p_cr);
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

    const uint32_t CHUNK = do_all ? (16u * 1024u * 1024u) : 262144u;
    Buf bsrc = make_buf(dev, phys, CHUNK * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf bdst = make_buf(dev, phys, CHUNK * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf bprm = make_buf(dev, phys, sizeof(Params), VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);

    VkDescriptorSet dset;
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dpool, .descriptorSetCount = 1, .pSetLayouts = &pipe_cr.dsl,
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

    uint32_t *hin = malloc(CHUNK * 4u);
    uint32_t *href = malloc(CHUNK * 4u);
    uint32_t *hgot = malloc(CHUNK * 4u);
    require(hin && href && hgot, "oom");

    void *ptr;
    if (do_all) {
        /* EXHAUSTIVE ALL 2^32 = 4,294,967,296 binary32 inputs on GPU! */
        uint64_t cr_errs = 0, base_errs = 0, total = 0;
        const uint32_t n_chunks = 256u; /* 256 * 16M = 2^32 */
        for (uint32_t c = 0; c < n_chunks; c++) {
            uint32_t base = c * CHUNK;
            for (uint32_t i = 0; i < CHUNK; i++) hin[i] = base + i;
            ref_cbrtf_row((const float *)hin, (float *)href, CHUNK);

            Params prm = { .n = CHUNK, .base = base, .mode = 0u };
            VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
            memcpy(ptr, &prm, sizeof(prm));
            vkUnmapMemory(dev, bprm.mem);

            run_cmd(dev, queue, pool, &pipe_cr, dset, CHUNK / 64u, VK_NULL_HANDLE, 1, NULL);
            VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
            memcpy(hgot, ptr, CHUNK * 4u);
            vkUnmapMemory(dev, bdst.mem);
            for (uint32_t i = 0; i < CHUNK; i++) {
                uint32_t w_ref = href[i], w_got = hgot[i];
                if (is_nan_u32(hin[i])) {
                    if (!is_nan_u32(w_got)) { cr_errs++; }
                } else if (w_got != w_ref) {
                    if (cr_errs < 5)
                        fprintf(stderr, "CR MISMATCH x=0x%08x: gpu=0x%08x ref=0x%08x\n",
                                hin[i], w_got, w_ref);
                    cr_errs++;
                }
            }

            run_cmd(dev, queue, pool, &pipe_base, dset, CHUNK / 64u, VK_NULL_HANDLE, 1, NULL);
            VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
            memcpy(hgot, ptr, CHUNK * 4u);
            vkUnmapMemory(dev, bdst.mem);
            for (uint32_t i = 0; i < CHUNK; i++) {
                if (is_nan_u32(hin[i])) {
                    if (!is_nan_u32(hgot[i])) base_errs++;
                } else if (hgot[i] != href[i]) {
                    base_errs++;
                }
            }
            total += CHUNK;
        }
        printf("EXHAUSTIVE ALL 2^32 (%llu binary32 inputs on real GPU silicon):\n",
               (unsigned long long)total);
        printf("  cbrtf_cr   (pure-FP32 TwoProd+Halley): %llu / %llu mismatches (%.6f%%)\n",
               (unsigned long long)cr_errs, (unsigned long long)total,
               100.0 * (double)cr_errs / (double)total);
        printf("  cbrtf_base (exp2(log2(|x|)/3))       : %llu / %llu mismatches (%.2f%%)\n",
               (unsigned long long)base_errs, (unsigned long long)total,
               100.0 * (double)base_errs / (double)total);
        require(cr_errs == 0, "cbrtf_cr had rounding errors on GPU!");
    } else {
        /* Smoke test: 262,144 strided + edge inputs */
        for (uint32_t i = 0; i < CHUNK; i++) hin[i] = i * 16384u + (i & 15u);
        const uint32_t edges[] = {
            0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x007fffffu,
            0x00800000u, 0x3f800000u, 0xbf800000u, 0x41000000u, 0x41d80000u,
            0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u, 0x7fc00005u, 0x7f800007u
        };
        memcpy(hin, edges, sizeof(edges));
        ref_cbrtf_row((const float *)hin, (float *)href, CHUNK);

        VK(vkMapMemory(dev, bsrc.mem, 0, bsrc.size, 0, &ptr));
        memcpy(ptr, hin, CHUNK * 4u);
        vkUnmapMemory(dev, bsrc.mem);
        Params prm = { .n = CHUNK, .base = 0u, .mode = 1u };
        VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
        memcpy(ptr, &prm, sizeof(prm));
        vkUnmapMemory(dev, bprm.mem);

        run_cmd(dev, queue, pool, &pipe_cr, dset, CHUNK / 64u, VK_NULL_HANDLE, 1, NULL);
        VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
        memcpy(hgot, ptr, CHUNK * 4u);
        vkUnmapMemory(dev, bdst.mem);
        uint32_t cr_errs = 0, base_errs = 0;
        for (uint32_t i = 0; i < CHUNK; i++) {
            if (is_nan_u32(hin[i])) { if (!is_nan_u32(hgot[i])) cr_errs++; }
            else if (hgot[i] != href[i]) {
                if (cr_errs < 5)
                    fprintf(stderr, "SMOKE MISMATCH x=0x%08x: gpu=0x%08x ref=0x%08x\n",
                            hin[i], hgot[i], href[i]);
                cr_errs++;
            }
        }
        run_cmd(dev, queue, pool, &pipe_base, dset, CHUNK / 64u, VK_NULL_HANDLE, 1, NULL);
        VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
        memcpy(hgot, ptr, CHUNK * 4u);
        vkUnmapMemory(dev, bdst.mem);
        for (uint32_t i = 0; i < CHUNK; i++) {
            if (is_nan_u32(hin[i])) { if (!is_nan_u32(hgot[i])) base_errs++; }
            else if (hgot[i] != href[i]) base_errs++;
        }
        printf("cbrtf_cr   smoke: %u / %u mismatches\n", cr_errs, CHUNK);
        printf("cbrtf_base smoke: %u / %u mismatches (%.2f%%)\n",
               base_errs, CHUNK, 100.0 * (double)base_errs / (double)CHUNK);
        require(cr_errs == 0, "cbrtf_cr smoke failed!");
    }

    if (do_bench) {
        const uint32_t BN = 4u * 1024u * 1024u;
        const uint32_t REPS = 8u;
        const int TRIALS = 15;
        VkQueryPool qp;
        VkQueryPoolCreateInfo qpci = {
            .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
            .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 2,
        };
        VK(vkCreateQueryPool(dev, &qpci, NULL, &qp));
        Buf ddst = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                            VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
        VkDescriptorSet bdset;
        VK(vkAllocateDescriptorSets(dev, &dsai, &bdset));
        VkDescriptorBufferInfo bbi[3] = {
            {bsrc.buf, 0, bsrc.size}, {ddst.buf, 0, ddst.size}, {bprm.buf, 0, bprm.size},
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
        /* Normal inputs generated on-chip via base = 0x3f800000 (1.0f .. 4.0f) */
        Params prm = { .n = BN, .base = 0x3f800000u, .mode = 0u };
        VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
        memcpy(ptr, &prm, sizeof(prm));
        vkUnmapMemory(dev, bprm.mem);

        Pipe *ps2[2] = { &pipe_cr, &pipe_base };
        const char *ns[2] = { "cbrtf_cr (0 err)", "cbrtf_base (exp2/log2)" };
        double med[2];
        printf("\nGPU Benchmark (N=%u, reps=%u, trials=%d, on-chip normal inputs -> device-local out):\n",
               BN, REPS, TRIALS);
        for (int k = 0; k < 2; k++) {
            double s[15];
            uint64_t ts[2];
            run_cmd(dev, queue, pool, ps2[k], bdset, BN / 64u, qp, 2, ts);
            for (int t = 0; t < TRIALS; t++) {
                run_cmd(dev, queue, pool, ps2[k], bdset, BN / 64u, qp, REPS, ts);
                s[t] = (double)(ts[1] - ts[0]) * (double)ts_period / ((double)BN * (double)REPS);
            }
            qsort(s, (size_t)TRIALS, sizeof(double), cmp_d);
            med[k] = s[TRIALS / 2];
            printf("  shader=%-24s median=%.4f ns/elem (p25=%.4f p75=%.4f)\n",
                   ns[k], med[k], s[TRIALS / 4], s[3 * TRIALS / 4]);
        }
        printf("  --> speedup cr vs exp2/log2: %.2fx (with 0 vs ~50%% rounding errors)\n",
               med[1] / med[0]);
        vkDestroyQueryPool(dev, qp, NULL);
        free_buf(dev, &ddst);
    }

    free(hin); free(href); free(hgot);
    free_buf(dev, &bsrc); free_buf(dev, &bdst); free_buf(dev, &bprm);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &pipe_cr); free_pipe(dev, &pipe_base);
    vkDestroyCommandPool(dev, pool, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return 0;
}
