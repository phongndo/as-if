/* Each row returns the sum of two predicate counts over the first 64 inputs.
 * Both workloads run untimed on Vulkan 1.1. --software selects a CPU device,
 * --bench adds timestamps on the full workload on a physical GPU. */
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vulkan_queue.h"
#include "vulkan_sync.h"

_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128 && FLT_EVAL_METHOD == 0, "binary32 arithmetic required");

enum Arm { ASIF, BASE, ARM_COUNT };
static const char *names[ARM_COUNT] = { "asif", "base" };
enum { SMOKE_ROWS = 65536, FULL_ROWS = 262144 };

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

static VkCommandBuffer begin_cmd(VkDevice dev, VkCommandPool pool) {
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
    return cmd;
}

static void submit_cmd(VkDevice dev, VkQueue q, VkCommandPool pool, VkCommandBuffer cmd,
                       VkPipelineStageFlagBits producer) {
    VK(asif_end_storage_commands(cmd, producer));
    VkSubmitInfo si = {
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
        .commandBufferCount = 1, .pCommandBuffers = &cmd,
    };
    VK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(q));
    vkFreeCommandBuffers(dev, pool, 1, &cmd);
}

static void copy_buf(VkDevice dev, VkQueue q, VkCommandPool pool, Buf src, Buf dst) {
    require(src.size == dst.size, "transfer size mismatch");
    VkCommandBuffer cmd = begin_cmd(dev, pool);
    VkBufferCopy region = { .size = src.size };
    vkCmdCopyBuffer(cmd, src.buf, dst.buf, 1, &region);
    submit_cmd(dev, q, pool, cmd, VK_PIPELINE_STAGE_TRANSFER_BIT);
}

static void run_cmd(VkDevice dev, VkQueue q, VkCommandPool pool,
                    Pipe *pipe, VkDescriptorSet dset, uint32_t groups,
                    VkQueryPool qp, uint32_t reps, uint64_t *ts) {
    VkCommandBuffer cmd = begin_cmd(dev, pool);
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
    submit_cmd(dev, q, pool, cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT);
    if (qp && ts) {
        VK(vkGetQueryPoolResults(dev, qp, 0, 2, 2 * sizeof(uint64_t), ts,
                                 sizeof(uint64_t),
                                 VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
    }
}

static float u2f(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static uint32_t f2u(float f) {
    uint32_t u;
    memcpy(&u, &f, sizeof u);
    return u;
}

static void fill_dataset(float *src, uint32_t n) {
    uint32_t i = 0, rng = 0x9e3779b9u;
    if (n == SMOKE_ROWS) {
        rng = 0x12345678u;
        /* Signed zero offsets expose both exact endpoints and their neighbors. */
        src[i++] = 0.0f;
        src[i++] = -0.0f;
        for (; i < 64; ++i) src[i] = ((float)i - 32.0f) * 0.125f;
        for (int d = -64; d <= 64; ++d) {
            src[i++] = u2f(0xbf317217u + d);
            src[i++] = u2f(0x3ebc5ab2u + d);
        }
        const uint32_t edges[] = {
            0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x3f800000u,
            0xbf800000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u,
            0x7fc00001u, 0x7f800005u
        };
        for (size_t k = 0; k < sizeof edges / sizeof edges[0]; ++k)
            src[i++] = u2f(edges[k]);
    }
    while (i < n) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        src[i++] = ((float)(rng & 0xffffu) / 65535.0f) * 8.0f - 4.0f;
    }
    uint64_t hash = 14695981039346656037ULL;
    for (i = 0; i < n; ++i) hash = (hash ^ f2u(src[i])) * 1099511628211ULL;
    require(hash == (n == SMOKE_ROWS ? 0x38b1c6595902d913ULL : 0xc6ddca2359e00a95ULL),
            "explog host fixture changed");
    printf("explog rows=%u input_word_hash=%016" PRIx64 "\n", n, hash);
}

/* tests/oracle/shifted.c checks the last false inputs and their successors
 * independently with MPFR. Round the subtraction to binary32 before applying
 * the ordered cuts. NaNs contribute zero. No shader or rank-table code here. */
static void reference(const float *src, uint32_t n, uint32_t *counts) {
    const float exp_cut = u2f(0xbf317217u), log_cut = u2f(0x3ebc5ab2u);
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t total = 0;
        for (uint32_t j = 0; j < 64; ++j) {
            float v = src[i] - src[j];
            total += (v > exp_cut) + (v > log_cut);
        }
        counts[i] = total;
    }
}

static void check_output(VkDevice dev, Buf staging, enum Arm arm, const float *src,
                         const uint32_t *counts, uint32_t n) {
    const char *kind = n == SMOKE_ROWS ? "smoke" : "full";
    void *ptr;
    VK(vkMapMemory(dev, staging.mem, 0, staging.size, 0, &ptr));
    const uint32_t *got = ptr;
    uint32_t errors = 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (got[i] == counts[i]) continue;
        /* On both pinned inputs these control rows have every difference
         * more than 2^-12 from either cutoff. Other in-range GLSL Exp/Log
         * disagreements are diagnostic, including the boundary probes. */
        int control = i < 64 || i + 1 == n;
        if (got[i] > 128 || arm != BASE || control) {
            const char *why = got[i] == UINT32_MAX ? "output sentinel" :
                              got[i] > 128 ? "invalid result" : "mismatch";
            fprintf(stderr, "FAIL explog %s %s index=%u %s x=0x%08x got=%u expected=%u\n",
                    kind, names[arm], i, why, f2u(src[i]), got[i], counts[i]);
            exit(1);
        }
        if (errors++ == 0)
            printf("diagnostic explog %s %s first=%u x=0x%08x got=%u expected=%u\n",
                   kind, names[arm], i, f2u(src[i]), got[i], counts[i]);
    }
    vkUnmapMemory(dev, staging.mem);
    printf("explog %s %s checked=%u mismatches=%u\n", kind, names[arm], n, errors);
}

int main(int argc, char **argv) {
    int software = 0, do_bench = 0;
    const char *dir = "build";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--software")) software = 1;
        else if (!strcmp(argv[i], "--bench")) do_bench = 1;
        else dir = argv[i];
    }

    require(!software || !do_bench, "--bench requires a physical GPU");
    require(fegetround() == FE_TONEAREST, "expected round to nearest");

    VkInstance inst;
    VkInstanceCreateInfo ici = {
        .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
        .pApplicationInfo = &(VkApplicationInfo){
            .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1,
        },
    };
    VK(vkCreateInstance(&ici, NULL, &inst));

    VkPhysicalDevice phys;
    VkPhysicalDeviceProperties props;
    uint32_t family;
    VK(asif_compute_queue(inst, software ? ASIF_SOFTWARE : ASIF_HARDWARE, &phys, &props, &family));
    float ts_period = props.limits.timestampPeriod;
    printf("%s: %s (PCI %04x:%04x)\n", software ? "Software" : "GPU", props.deviceName,
           props.vendorID, props.deviceID);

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

    Pipe pipes[ARM_COUNT];
    for (int k = 0; k < ARM_COUNT; ++k) {
        char path[512];
        int len = snprintf(path, sizeof path, "%s/explog_gpu_%s.spv", dir, names[k]);
        require(len > 0 && (size_t)len < sizeof path, "invalid shader path");
        pipes[k] = make_pipe(dev, path);
    }

    VkDescriptorPoolSize ps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 16 };
    VkDescriptorPool dpool;
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 4, .poolSizeCount = 1, .pPoolSizes = &ps,
    };
    VK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));

    VkMemoryPropertyFlags host_vis = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;

    const uint32_t workloads[] = { SMOKE_ROWS, FULL_ROWS };
    for (size_t run = 0; run < sizeof workloads / sizeof workloads[0]; ++run) {
        const uint32_t n = workloads[run];
        const VkDeviceSize bytes = n * sizeof(uint32_t);
        float *hin = malloc(bytes);
        uint32_t *counts = malloc(bytes);
        require(hin && counts, "oom");
        fill_dataset(hin, n);
        reference(hin, n, counts);

        VkMemoryPropertyFlags local = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
        Buf bsrc = make_buf(dev, phys, bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                            VK_BUFFER_USAGE_TRANSFER_DST_BIT, local);
        Buf bdst = make_buf(dev, phys, bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                            VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, local);
        Buf bprm = make_buf(dev, phys, sizeof n, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
        Buf staging = make_buf(dev, phys, bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                               VK_BUFFER_USAGE_TRANSFER_DST_BIT, host_vis);
        void *ptr;
        VK(vkMapMemory(dev, staging.mem, 0, bytes, 0, &ptr));
        memcpy(ptr, hin, bytes);
        vkUnmapMemory(dev, staging.mem);
        copy_buf(dev, queue, pool, staging, bsrc);
        VK(vkMapMemory(dev, bprm.mem, 0, sizeof n, 0, &ptr));
        memcpy(ptr, &n, sizeof n);
        vkUnmapMemory(dev, bprm.mem);

        VkDescriptorSet dset;
        VkDescriptorSetAllocateInfo dsai = {
            .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
            .descriptorPool = dpool, .descriptorSetCount = 1, .pSetLayouts = &pipes[ASIF].dsl,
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

        /* Poison the device destination and its readback before every arm.
         * The full check uses the same buffers and descriptor set as --bench. */
        for (int k = 0; k < ARM_COUNT; ++k) {
            VK(vkMapMemory(dev, staging.mem, 0, bytes, 0, &ptr));
            memset(ptr, 0xff, bytes);
            vkUnmapMemory(dev, staging.mem);
            copy_buf(dev, queue, pool, staging, bdst);
            run_cmd(dev, queue, pool, &pipes[k], dset, n / 64u, VK_NULL_HANDLE, 1, NULL);
            copy_buf(dev, queue, pool, bdst, staging);
            check_output(dev, staging, k, hin, counts, n);
        }

        if (do_bench && n == FULL_ROWS) {
            const uint32_t REPS = 4u;
            const int TRIALS = 15;
            VkQueryPool qp;
            VkQueryPoolCreateInfo qpci = {
                .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 2,
            };
            VK(vkCreateQueryPool(dev, &qpci, NULL, &qp));
            double med[ARM_COUNT];
            double pairs = (double)n * 64.0 * (double)REPS;
            printf("\nGPU Benchmark (N=%u x 64 = %.2fM exp+log pairs, reps=%u, trials=%d, device-local):\n",
                   n, (double)n * 64.0 / 1e6, REPS, TRIALS);
            for (int k = 0; k < ARM_COUNT; k++) {
                double s[15];
                uint64_t ts[2];
                run_cmd(dev, queue, pool, &pipes[k], dset, n / 64u, qp, 2, ts);
                for (int t = 0; t < TRIALS; t++) {
                    run_cmd(dev, queue, pool, &pipes[k], dset, n / 64u, qp, REPS, ts);
                    s[t] = (double)(ts[1] - ts[0]) * (double)ts_period / pairs;
                }
                qsort(s, (size_t)TRIALS, sizeof(double), cmp_d);
                med[k] = s[TRIALS / 2];
                printf("  shader=%-26s median=%.4f ns/pair (p25=%.4f p75=%.4f)\n",
                       names[k], med[k], s[TRIALS / 4], s[3 * TRIALS / 4]);
            }
            printf("  --> speedup asif vs guarded GLSL Exp/Log: %.2fx\n", med[BASE] / med[ASIF]);
            vkDestroyQueryPool(dev, qp, NULL);
        }
        free(hin);
        free(counts);
        free_buf(dev, &staging);
        free_buf(dev, &bsrc);
        free_buf(dev, &bdst);
        free_buf(dev, &bprm);
    }

    vkDestroyDescriptorPool(dev, dpool, NULL);
    for (int k = 0; k < ARM_COUNT; ++k) free_pipe(dev, &pipes[k]);
    vkDestroyCommandPool(dev, pool, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    puts("PASS Vulkan explog");
    return 0;
}
