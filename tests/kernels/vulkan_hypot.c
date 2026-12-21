/* Vulkan 1.1 tests of rounded hypot(x, y) < r and 64-neighbor counts.
 * Both run without timestamps on physical GPUs or Lavapipe (--software).
 * --bench adds the scalar benchmark, --bench --pair adds both benchmarks. */
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "hypot_exact.h"
#include "vulkan_sync.h"

_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128, "binary32 floats required");

#define VK(call) do {                                                        \
    VkResult r_ = (call);                                                    \
    if (r_ != VK_SUCCESS) {                                                  \
        fprintf(stderr, "%s failed: VkResult %d\n", #call, r_);              \
        exit(1);                                                             \
    }                                                                        \
} while (0)

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "error: %s\n", why);
        exit(1);
    }
}

static uint32_t f32_bits(float v) {
    uint32_t u;
    memcpy(&u, &v, 4);
    return u;
}

static float bits_f32(uint32_t u) {
    float v;
    memcpy(&v, &u, 4);
    return v;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static VkShaderModule load_shader(VkDevice device, const char *path) {
    FILE *f = fopen(path, "rb");
    require(f && !fseek(f, 0, SEEK_END), "cannot open SPIR-V file");
    long sz = ftell(f);
    require(sz > 0 && sz % 4 == 0, "invalid SPIR-V size");
    rewind(f);
    uint32_t *code = malloc((size_t)sz);
    require(code && fread(code, (size_t)sz, 1, f) == 1, "cannot read SPIR-V");
    fclose(f);
    VkShaderModule mod;
    VkShaderModuleCreateInfo ci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = (size_t)sz,
        .pCode = code,
    };
    VK(vkCreateShaderModule(device, &ci, NULL, &mod));
    free(code);
    return mod;
}

static uint32_t find_mem_type(VkPhysicalDevice phys, uint32_t bits, VkMemoryPropertyFlags req) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(phys, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++) {
        if ((bits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & req) == req)
            return i;
    }
    fprintf(stderr, "no suitable Vulkan memory type (req=0x%x)\n", req);
    exit(1);
}

typedef struct {
    VkBuffer buf;
    VkDeviceMemory mem;
    VkDeviceSize size;
} Buf;

static Buf make_buf(VkDevice dev, VkPhysicalDevice phys, VkDeviceSize size,
                    VkBufferUsageFlags usage, VkMemoryPropertyFlags props) {
    Buf b = {0};
    b.size = size;
    VkBufferCreateInfo bci = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
        .size = size,
        .usage = usage,
        .sharingMode = VK_SHARING_MODE_EXCLUSIVE,
    };
    VK(vkCreateBuffer(dev, &bci, NULL, &b.buf));
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(dev, b.buf, &mr);
    VkMemoryAllocateInfo mai = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
        .allocationSize = mr.size,
        .memoryTypeIndex = find_mem_type(phys, mr.memoryTypeBits, props),
    };
    VK(vkAllocateMemory(dev, &mai, NULL, &b.mem));
    VK(vkBindBufferMemory(dev, b.buf, b.mem, 0));
    return b;
}

static void free_buf(VkDevice dev, Buf *b) {
    vkDestroyBuffer(dev, b->buf, NULL);
    vkFreeMemory(dev, b->mem, NULL);
}

static void poison_output(VkDevice dev, Buf output) {
    void *ptr;
    VK(vkMapMemory(dev, output.mem, 0, output.size, 0, &ptr));
    memset(ptr, 0xff, output.size); /* UINT32_MAX is neither a tag nor a count */
    vkUnmapMemory(dev, output.mem);
}

enum Arm { ASIF, SCALED, WIDENED, CORE };
static const char *names[] = { "asif", "fp32-scaled-base", "fp64-sqrt-base", "asif-core-f32" };

static void check_output(VkDevice dev, Buf output, enum Arm arm, const float *x, const float *y,
                         uint32_t n, uint32_t radius, const uint32_t *counts) {
    void *ptr;
    VK(vkMapMemory(dev, output.mem, 0, output.size, 0, &ptr));
    const uint32_t *got = ptr;
    const char *kind = counts ? "pair" : "lt";
    uint32_t limit = counts ? 64 : (arm == CORE ? 2 : 1);
    uint32_t errors = 0, amb = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t want = counts ? counts[i] : hypot_lt_bits(f32_bits(x[i]), f32_bits(y[i]), radius);
        /* Require even approximate arms to pass simple controls. The first
         * two scalar inputs are (0,0) and (2,0). For the pinned first 64
         * queries and the final one, every distance differs from 1 by > 2^-13. */
        int control = counts ? (i < 64 || i + 1 == n) : i < 2;
        if (arm == CORE && got[i] == 2 && !control) {
            amb++;
            continue;
        }
        if (got[i] == want) continue;
        if (got[i] > limit || arm == ASIF || arm == CORE || control) {
            const char *why = got[i] == UINT32_MAX ? "output sentinel" :
                              got[i] > limit ? "invalid result" : "mismatch";
            fprintf(stderr, "FAIL hypot %s %s r=0x%08x index=%u %s"
                            " x=0x%08x y=0x%08x got=%u expected=%u\n",
                    kind, names[arm], radius, i, why, f32_bits(x[i]), f32_bits(y[i]), got[i], want);
            exit(1);
        }
        if (errors++ == 0)
            printf("diagnostic %s %s r=0x%08x first=%u x=0x%08x y=0x%08x got=%u expected=%u\n",
                   kind, names[arm], radius, i, f32_bits(x[i]), f32_bits(y[i]), got[i], want);
    }
    vkUnmapMemory(dev, output.mem);
    printf("hypot %s %s r=0x%08x checked=%u mismatches=%u ambiguous=%u\n",
           kind, names[arm], radius, n, errors, amb);
}

/* Each query sees the first 64 rows, including itself for i < 64.
 * Match the two binary32 OpFSub operations before the integer comparison. */
static void pair_reference(uint32_t *counts, const float *x, const float *y, uint32_t n) {
    uint64_t hash = 14695981039346656037ULL;
    for (uint32_t i = 0; i < n; i++) {
        hash = (hash ^ f32_bits(x[i])) * 1099511628211ULL;
        hash = (hash ^ f32_bits(y[i])) * 1099511628211ULL;
    }
    require(hash == 0x1312064a355a11caULL, "hypot pair host fixture changed");
    for (uint32_t i = 0; i < n; i++) {
        uint32_t count = 0;
        for (uint32_t j = 0; j < 64; j++) {
            float dx = x[i] - x[j], dy = y[i] - y[j];
            count += hypot_lt_bits(f32_bits(dx), f32_bits(dy), 0x3f800000u);
        }
        counts[i] = count;
    }
}

static VkPhysicalDevice choose_device(VkInstance inst, int software,
                                      uint32_t *family, float *ts_period) {
    uint32_t count = 0;
    VK(vkEnumeratePhysicalDevices(inst, &count, NULL));
    require(count > 0, "no Vulkan devices");
    VkPhysicalDevice *devs = calloc(count, sizeof(*devs));
    require(devs != NULL, "oom");
    VK(vkEnumeratePhysicalDevices(inst, &count, devs));
    VkPhysicalDevice chosen = VK_NULL_HANDLE;
    for (uint32_t i = 0; i < count; i++) {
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
    require(chosen != VK_NULL_HANDLE, "no matching compute device");
    return chosen;
}

typedef struct {
    VkDescriptorSetLayout dsl;
    VkPipelineLayout pl;
    VkPipeline pipe;
    VkShaderModule mod;
} Pipe;

static Pipe make_pipe(VkDevice dev, const char *spv_path, uint32_t n_bindings) {
    Pipe p = {0};
    VkDescriptorSetLayoutBinding bindings[4];
    for (uint32_t i = 0; i < n_bindings; i++) {
        bindings[i] = (VkDescriptorSetLayoutBinding){
            .binding = i,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1,
            .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT,
        };
    }
    VkDescriptorSetLayoutCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = n_bindings,
        .pBindings = bindings,
    };
    VK(vkCreateDescriptorSetLayout(dev, &dci, NULL, &p.dsl));
    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1,
        .pSetLayouts = &p.dsl,
    };
    VK(vkCreatePipelineLayout(dev, &plci, NULL, &p.pl));
    p.mod = load_shader(dev, spv_path);
    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT,
            .module = p.mod,
            .pName = "main",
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

typedef struct {
    float r;
    float neg_r2;
    float guard;
    uint32_t n;
} Params;

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static void fill_dataset(float *x, float *y, uint32_t n, int mode, float r, uint64_t seed) {
    uint64_t st = seed;
    for (uint32_t i = 0; i < n; i++) {
        if (mode == 0) {
            /* Uniform in [-1.5r, 1.5r]^2 */
            double u = (double)(xorshift64(&st) >> 11) * (1.0 / (double)(1ULL << 53));
            double v = (double)(xorshift64(&st) >> 11) * (1.0 / (double)(1ULL << 53));
            x[i] = (float)((3.0 * u - 1.5) * (double)r);
            y[i] = (float)((3.0 * v - 1.5) * (double)r);
        } else if (mode == 1) {
            /* Adversarial near-circle: 50% within +-5 ULPs of radius r */
            double ang = (double)(xorshift64(&st) >> 11) * (6.2831853071795864769 / (double)(1ULL << 53));
            double scale = (i & 1u) ? 1.0 : ((double)(xorshift64(&st) >> 11) * (1.5 / (double)(1ULL << 53)));
            float fx = (float)((double)r * scale * cos(ang));
            float fy = (float)((double)r * scale * sin(ang));
            if (i & 1u) {
                int delta = (int)(xorshift64(&st) % 11u) - 5;
                uint32_t ux = f32_bits(fx);
                if ((ux & 0x7fffffffu) > 10u) fx = bits_f32((uint32_t)((int32_t)ux + delta));
            }
            x[i] = fx;
            y[i] = fy;
        } else {
            /* Tight inside-circle (0.2r .. 0.8r): 100% fast-path true */
            double u = (double)(xorshift64(&st) >> 11) * (0.6 / (double)(1ULL << 53)) + 0.1;
            double v = (double)(xorshift64(&st) >> 11) * (0.6 / (double)(1ULL << 53)) + 0.1;
            x[i] = (float)(u * (double)r);
            y[i] = (float)(v * (double)r);
        }
    }
}

static void run_dispatch(VkDevice dev, VkQueue q, VkCommandPool pool,
                         Pipe *pipe, VkDescriptorSet dset, uint32_t groups,
                         VkQueryPool qp, uint32_t reps, uint64_t *ts_out) {
    VkCommandBuffer cmd;
    VkCommandBufferAllocateInfo cbai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = pool,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
        .commandBufferCount = 1,
    };
    VK(vkAllocateCommandBuffers(dev, &cbai, &cmd));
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
        .commandBufferCount = 1,
        .pCommandBuffers = &cmd,
    };
    VK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(q));
    if (qp && ts_out) {
        VK(vkGetQueryPoolResults(dev, qp, 0, 2, 2 * sizeof(uint64_t), ts_out,
                                 sizeof(uint64_t),
                                 VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
    }
    vkFreeCommandBuffers(dev, pool, 1, &cmd);
}

static void copy_buf(VkDevice dev, VkQueue q, VkCommandPool pool,
                     VkBuffer src, VkBuffer dst, VkDeviceSize size) {
    VkCommandBuffer cmd;
    VkCommandBufferAllocateInfo cbai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = pool,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
        .commandBufferCount = 1,
    };
    VK(vkAllocateCommandBuffers(dev, &cbai, &cmd));
    VkCommandBufferBeginInfo bi = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
    };
    VK(vkBeginCommandBuffer(cmd, &bi));
    VkBufferCopy c = { .srcOffset = 0, .dstOffset = 0, .size = size };
    vkCmdCopyBuffer(cmd, src, dst, 1, &c);
    VK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_TRANSFER_BIT));
    VkSubmitInfo si = {
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
        .commandBufferCount = 1,
        .pCommandBuffers = &cmd,
    };
    VK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(q));
    vkFreeCommandBuffers(dev, pool, 1, &cmd);
}

int main(int argc, char **argv) {
    int software = 0;
    int bench = 0;
    int pair_bench = 0;
    const char *dir = "build";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--software")) software = 1;
        else if (!strcmp(argv[i], "--bench")) bench = 1;
        else if (!strcmp(argv[i], "--pair")) pair_bench = 1;
        else dir = argv[i];
    }

    VkInstance inst;
    VkInstanceCreateInfo ici = {
        .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
        .pApplicationInfo = &(VkApplicationInfo){
            .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
            .apiVersion = VK_API_VERSION_1_1,
        },
    };
    VK(vkCreateInstance(&ici, NULL, &inst));
    uint32_t family = 0;
    float ts_period = 1.0f;
    VkPhysicalDevice phys = choose_device(inst, software, &family, &ts_period);

    VkPhysicalDeviceFeatures feats = {0};
    VkPhysicalDeviceFeatures avail = {0};
    vkGetPhysicalDeviceFeatures(phys, &avail);
    require(avail.shaderFloat64, "device lacks shaderFloat64");
    feats.shaderFloat64 = VK_TRUE;

    VkDevice dev;
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1,
        .pQueueCreateInfos = &(VkDeviceQueueCreateInfo){
            .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
            .queueFamilyIndex = family,
            .queueCount = 1,
            .pQueuePriorities = &(float){1.0f},
        },
        .pEnabledFeatures = &feats,
    };
    VK(vkCreateDevice(phys, &dci, NULL, &dev));
    VkQueue queue;
    vkGetDeviceQueue(dev, family, 0, &queue);

    VkCommandPool pool;
    VkCommandPoolCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .queueFamilyIndex = family,
    };
    VK(vkCreateCommandPool(dev, &cpci, NULL, &pool));

    char p_asif[256], p_base[256], p_f64[256], p_core[256];
    snprintf(p_asif, sizeof(p_asif), "%s/hypot_lt_asif.spv", dir);
    snprintf(p_base, sizeof(p_base), "%s/hypot_lt_base.spv", dir);
    snprintf(p_f64,  sizeof(p_f64),  "%s/hypot_lt_f64.spv",  dir);
    snprintf(p_core, sizeof(p_core), "%s/hypot_lt_core.spv", dir);

    Pipe pipe_asif = make_pipe(dev, p_asif, 4);
    Pipe pipe_base = make_pipe(dev, p_base, 4);
    Pipe pipe_f64  = make_pipe(dev, p_f64,  4);
    Pipe pipe_core = make_pipe(dev, p_core, 3);

    VkDescriptorPoolSize ps = {
        .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
        .descriptorCount = 32,
    };
    VkDescriptorPool dpool;
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 8,
        .poolSizeCount = 1,
        .pPoolSizes = &ps,
    };
    VK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));

    /* 1. Sampled edge cases and near-boundary comparisons at two radii. */
    const uint32_t N = 65536u;
    float *hx = calloc(N, sizeof(float));
    float *hy = calloc(N, sizeof(float));
    require(hx && hy, "oom");

    const float r = 1.0f;
    fill_dataset(hx, hy, N, 1, r, 0x123456789abcdefULL);

    /* Inject mandatory IEEE-754 edge cases & exact Pythagorean ties */
    const uint32_t specials[][2] = {
        {0x00000000u, 0x00000000u}, /* (+0, +0) */
        {0x40000000u, 0x00000000u}, /* (2, 0) */
        {0x80000000u, 0x80000000u}, /* (-0, -0) */
        {0x3f800000u, 0x00000000u}, /* (1.0, 0.0) -> exact boundary */
        {0x3f7fffffu, 0x00000001u}, /* (1-ulp, min subnormal) -> < 1 */
        {0x3f7fffffu, 0x39b504f3u}, /* near circle boundary */
        {0x3f19999fu, 0x3f4cccd4u}, /* Pythagorean tie */
        {0x3f19999au, 0x3f4ccccdu}, /* 0.6, 0.8 (f32 rounded) */
        {0xbf19999au, 0xbf4ccccdu}, /* -0.6, -0.8 */
        {0x7f7fffffu, 0x7f7fffffu}, /* (FLT_MAX, FLT_MAX) */
        {0x00000001u, 0x00000001u}, /* (min subnormal, min subnormal) */
        {0x7f800000u, 0x7fc00005u}, /* (+Inf, qNaN) -> hypot=+Inf -> < 1 is false */
        {0x7fc00005u, 0xff800000u}, /* (qNaN, -Inf) -> hypot=+Inf -> < 1 is false */
        {0x7fc00005u, 0x00000000u}, /* (qNaN, 0) -> false */
        {0x00000000u, 0x7f800007u}, /* (0, sNaN) -> false */
        {0x3f3504f3u, 0x3f3504f3u}, /* (sqrt(1/2) lo, sqrt(1/2) lo) */
        {0x3f3504f4u, 0x3f3504f4u}, /* (sqrt(1/2) hi, sqrt(1/2) hi) */
        /* Widening loses the side of the midpoint for r=0x3f800001.
         * See docs/hypot-audit.md. The fixed guard is tested only near 1. */
        {0x3f7fffefu, 0x3abffffdu},
    };
    uint32_t idx = sizeof(specials) / sizeof(specials[0]);
    for (uint32_t k = 0; k < idx; k++) {
        hx[k] = bits_f32(specials[k][0]);
        hy[k] = bits_f32(specials[k][1]);
    }
    /* Dense sweep around (0.6, 0.8) and (1/sqrt(2), 1/sqrt(2)) */
    for (int dx = -16; dx <= 16; dx++) {
        for (int dy = -16; dy <= 16; dy++) {
            hx[idx] = bits_f32((uint32_t)(0x3f19999au + dx));
            hy[idx] = bits_f32((uint32_t)(0x3f4ccccdu + dy));
            idx++;
            hx[idx] = bits_f32((uint32_t)(0x3f3504f3u + dx));
            hy[idx] = bits_f32((uint32_t)(0x3f3504f3u + dy));
            idx++;
        }
    }

    VkMemoryPropertyFlags host_vis = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    Buf bx = make_buf(dev, phys, N * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf by = make_buf(dev, phys, N * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf bo = make_buf(dev, phys, N * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);
    Buf bp = make_buf(dev, phys, sizeof(Params), VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);

    void *ptr;
    VK(vkMapMemory(dev, bx.mem, 0, bx.size, 0, &ptr));
    memcpy(ptr, hx, N * 4u);
    vkUnmapMemory(dev, bx.mem);
    VK(vkMapMemory(dev, by.mem, 0, by.size, 0, &ptr));
    memcpy(ptr, hy, N * 4u);
    vkUnmapMemory(dev, by.mem);

    VkDescriptorSet dset4, dset3;
    VkDescriptorSetAllocateInfo dsai4 = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dpool,
        .descriptorSetCount = 1,
        .pSetLayouts = &pipe_asif.dsl,
    };
    VK(vkAllocateDescriptorSets(dev, &dsai4, &dset4));
    VkDescriptorSetAllocateInfo dsai3 = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = dpool,
        .descriptorSetCount = 1,
        .pSetLayouts = &pipe_core.dsl,
    };
    VK(vkAllocateDescriptorSets(dev, &dsai3, &dset3));

    VkDescriptorBufferInfo bi4[4] = {
        {bx.buf, 0, bx.size}, {by.buf, 0, by.size},
        {bo.buf, 0, bo.size}, {bp.buf, 0, bp.size},
    };
    VkWriteDescriptorSet w4[4] = {0};
    for (uint32_t i = 0; i < 4; i++) {
        w4[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = dset4, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .pBufferInfo = &bi4[i],
        };
    }
    vkUpdateDescriptorSets(dev, 4, w4, 0, NULL);

    VkWriteDescriptorSet w3[3] = {0};
    for (uint32_t i = 0; i < 3; i++) {
        w3[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = dset3, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .pBufferInfo = &bi4[i],
        };
    }
    vkUpdateDescriptorSets(dev, 3, w3, 0, NULL);

    require(hypot_lt_bits(0x3f3504f3u, 0x3f3504f3u, 0x3f800000u) == 0 &&
            hypot_lt_bits(0x3f7fffefu, 0x3abffffdu, 0x3f800001u) == 0,
            "hypot oracle failed rounding controls");
    Pipe *pipes[3] = { &pipe_asif, &pipe_base, &pipe_f64 };
    const float test_rs[2] = { 1.0f, bits_f32(0x3f800001u) };
    for (int ri = 0; ri < 2; ri++) {
        float tr = test_rs[ri];
        Params tprm = { .r = tr, .neg_r2 = -(tr * tr), .guard = ldexpf(1.0f, -20), .n = N };
        VK(vkMapMemory(dev, bp.mem, 0, bp.size, 0, &ptr));
        memcpy(ptr, &tprm, sizeof(tprm));
        vkUnmapMemory(dev, bp.mem);
        for (int k = 0; k < 3; k++) {
            poison_output(dev, bo);
            run_dispatch(dev, queue, pool, pipes[k], dset4, (N + 63u) / 64u, VK_NULL_HANDLE, 1, NULL);
            check_output(dev, bo, k, hx, hy, N, f32_bits(tr), NULL);
        }
    }

    /* The FP32 core returns 2 for ambiguous lanes, requiring fallback. */
    poison_output(dev, bo);
    run_dispatch(dev, queue, pool, &pipe_core, dset3, (N + 63u) / 64u, VK_NULL_HANDLE, 1, NULL);
    check_output(dev, bo, CORE, hx, hy, N, 0x3f800000u, NULL);

    free_buf(dev, &bx);
    free_buf(dev, &by);
    free_buf(dev, &bo);
    free_buf(dev, &bp);
    free(hx);
    free(hy);

    /* 2. Device-local GPU timestamp benchmark (optional --bench) */
    if (bench) {
        const uint32_t BN = 4u * 1024u * 1024u; /* 4,194,304 pairs (32 MiB input) */
        const uint32_t REPS = 8u;
        const int TRIALS = 15;
        float *bx_h = calloc(BN, sizeof(float));
        float *by_h = calloc(BN, sizeof(float));
        require(bx_h && by_h, "oom bench");

        VkQueryPool qp;
        VkQueryPoolCreateInfo qpci = {
            .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
            .queryType = VK_QUERY_TYPE_TIMESTAMP,
            .queryCount = 2,
        };
        VK(vkCreateQueryPool(dev, &qpci, NULL, &qp));

        VkMemoryPropertyFlags dev_loc = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
        Buf stg_x = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_vis);
        Buf stg_y = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_vis);
        Buf dx = make_buf(dev, phys, BN * 4u,
                          VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, dev_loc);
        Buf dy = make_buf(dev, phys, BN * 4u,
                          VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, dev_loc);
        Buf dout = make_buf(dev, phys, BN * 4u, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, dev_loc);
        Buf dp = make_buf(dev, phys, sizeof(Params), VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);

        Params bprm = { .r = 1.0f, .neg_r2 = -1.0f, .guard = ldexpf(1.0f, -20), .n = BN };
        VK(vkMapMemory(dev, dp.mem, 0, dp.size, 0, &ptr));
        memcpy(ptr, &bprm, sizeof(bprm));
        vkUnmapMemory(dev, dp.mem);

        VkDescriptorSet bdset;
        VK(vkAllocateDescriptorSets(dev, &dsai4, &bdset));
        VkDescriptorBufferInfo bbi[4] = {
            {dx.buf, 0, dx.size}, {dy.buf, 0, dy.size},
            {dout.buf, 0, dout.size}, {dp.buf, 0, dp.size},
        };
        VkWriteDescriptorSet bw[4] = {0};
        for (uint32_t i = 0; i < 4; i++) {
            bw[i] = (VkWriteDescriptorSet){
                .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                .dstSet = bdset, .dstBinding = i, .descriptorCount = 1,
                .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                .pBufferInfo = &bbi[i],
            };
        }
        vkUpdateDescriptorSets(dev, 4, bw, 0, NULL);

        const char *dists[3] = { "uniform", "near-50pct", "interior-100pct" };
        printf("\nGPU Benchmark (N=%u, reps=%u, trials=%d, device-local buffers, HW timestamps):\n",
               BN, REPS, TRIALS);
        for (int dist = 0; dist < 3; dist++) {
            fill_dataset(bx_h, by_h, BN, dist, 1.0f, 0x9e3779b97f4a7c15ULL + (uint64_t)dist);
            VK(vkMapMemory(dev, stg_x.mem, 0, stg_x.size, 0, &ptr));
            memcpy(ptr, bx_h, BN * 4u);
            vkUnmapMemory(dev, stg_x.mem);
            VK(vkMapMemory(dev, stg_y.mem, 0, stg_y.size, 0, &ptr));
            memcpy(ptr, by_h, BN * 4u);
            vkUnmapMemory(dev, stg_y.mem);
            copy_buf(dev, queue, pool, stg_x.buf, dx.buf, BN * 4u);
            copy_buf(dev, queue, pool, stg_y.buf, dy.buf, BN * 4u);

            double med[3];
            for (int k = 0; k < 3; k++) {
                double samples[15];
                /* Warmup */
                uint64_t ts[2];
                run_dispatch(dev, queue, pool, pipes[k], bdset, BN / 64u, qp, 2, ts);
                for (int t = 0; t < TRIALS; t++) {
                    run_dispatch(dev, queue, pool, pipes[k], bdset, BN / 64u, qp, REPS, ts);
                    double ns = (double)(ts[1] - ts[0]) * (double)ts_period;
                    samples[t] = ns / ((double)BN * (double)REPS);
                }
                qsort(samples, (size_t)TRIALS, sizeof(double), cmp_double);
                med[k] = samples[TRIALS / 2];
                printf("  dist=%-16s shader=%-18s median=%.4f ns/elem (p25=%.4f p75=%.4f)\n",
                       dists[dist], names[k], med[k], samples[TRIALS / 4], samples[3 * TRIALS / 4]);
            }
            printf("  --> speedup %-16s: %.2fx vs fp32-scaled-base, %.2fx vs fp64-sqrt-base\n",
                   dists[dist], med[1] / med[0], med[2] / med[0]);
        }

        vkDestroyQueryPool(dev, qp, NULL);
        free_buf(dev, &stg_x);
        free_buf(dev, &stg_y);
        free_buf(dev, &dx);
        free_buf(dev, &dy);
        free_buf(dev, &dout);
        free_buf(dev, &dp);
        free(bx_h);
        free(by_h);
    }

    /* 3. Ordinary 64-neighbor count checks, with optional benchmark. */
    {
        char pa[256], pb[256], pf[256];
        snprintf(pa, sizeof(pa), "%s/hypot_pair_asif.spv", dir);
        snprintf(pb, sizeof(pb), "%s/hypot_pair_base.spv", dir);
        snprintf(pf, sizeof(pf), "%s/hypot_pair_f64.spv",  dir);
        Pipe pp_asif = make_pipe(dev, pa, 4);
        Pipe pp_base = make_pipe(dev, pb, 4);
        Pipe pp_f64  = make_pipe(dev, pf, 4);
        Pipe *ppipes[3] = { &pp_asif, &pp_base, &pp_f64 };

        const uint32_t PN = 262144u; /* 262,144 queries x 64 neighbors = 16,777,216 comparisons */
        const uint32_t REPS = 4u;
        const int TRIALS = 15;
        float *px_h = calloc(PN, sizeof(float));
        float *py_h = calloc(PN, sizeof(float));
        uint32_t *counts = calloc(PN, sizeof(uint32_t));
        require(px_h && py_h && counts, "oom pair");
        fill_dataset(px_h, py_h, PN, 0, 1.0f, 0xfeedfacecafebeefULL);
        pair_reference(counts, px_h, py_h, PN);

        VkMemoryPropertyFlags dev_loc = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
        Buf stg_x = make_buf(dev, phys, PN * 4u, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_vis);
        Buf stg_y = make_buf(dev, phys, PN * 4u, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_vis);
        Buf stg_o = make_buf(dev, phys, PN * 4u,
                             VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, host_vis);
        Buf dx = make_buf(dev, phys, PN * 4u,
                          VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, dev_loc);
        Buf dy = make_buf(dev, phys, PN * 4u,
                          VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT, dev_loc);
        Buf dout = make_buf(dev, phys, PN * 4u,
                            VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                            VK_BUFFER_USAGE_TRANSFER_DST_BIT, dev_loc);
        Buf dp = make_buf(dev, phys, sizeof(Params), VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, host_vis);

        VK(vkMapMemory(dev, stg_x.mem, 0, stg_x.size, 0, &ptr));
        memcpy(ptr, px_h, PN * 4u);
        vkUnmapMemory(dev, stg_x.mem);
        VK(vkMapMemory(dev, stg_y.mem, 0, stg_y.size, 0, &ptr));
        memcpy(ptr, py_h, PN * 4u);
        vkUnmapMemory(dev, stg_y.mem);
        copy_buf(dev, queue, pool, stg_x.buf, dx.buf, PN * 4u);
        copy_buf(dev, queue, pool, stg_y.buf, dy.buf, PN * 4u);

        Params pprm = { .r = 1.0f, .neg_r2 = -1.0f, .guard = ldexpf(1.0f, -20), .n = PN };
        VK(vkMapMemory(dev, dp.mem, 0, dp.size, 0, &ptr));
        memcpy(ptr, &pprm, sizeof(pprm));
        vkUnmapMemory(dev, dp.mem);

        VkDescriptorSet pdset;
        VK(vkAllocateDescriptorSets(dev, &dsai4, &pdset));
        VkDescriptorBufferInfo pbi[4] = {
            {dx.buf, 0, dx.size}, {dy.buf, 0, dy.size},
            {dout.buf, 0, dout.size}, {dp.buf, 0, dp.size},
        };
        VkWriteDescriptorSet pw[4] = {0};
        for (uint32_t i = 0; i < 4; i++) {
            pw[i] = (VkWriteDescriptorSet){
                .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                .dstSet = pdset, .dstBinding = i, .descriptorCount = 1,
                .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                .pBufferInfo = &pbi[i],
            };
        }
        vkUpdateDescriptorSets(dev, 4, pw, 0, NULL);

        for (int k = 0; k < 3; k++) {
            poison_output(dev, stg_o);
            copy_buf(dev, queue, pool, stg_o.buf, dout.buf, PN * 4u);
            run_dispatch(dev, queue, pool, ppipes[k], pdset, PN / 64u, VK_NULL_HANDLE, 1, NULL);
            copy_buf(dev, queue, pool, dout.buf, stg_o.buf, PN * 4u);
            check_output(dev, stg_o, k, px_h, py_h, PN, 0x3f800000u, counts);
        }

        if (bench && pair_bench) {
            VkQueryPool qp;
            VkQueryPoolCreateInfo qpci = {
                .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                .queryType = VK_QUERY_TYPE_TIMESTAMP,
                .queryCount = 2,
            };
            VK(vkCreateQueryPool(dev, &qpci, NULL, &qp));
            printf("\nGPU Compute-Bound 64-Neighbor Pairwise Radius-Count (%u queries x 64):\n", PN);
            double pmed[3];
            for (int k = 0; k < 3; k++) {
                double samples[15];
                uint64_t ts[2];
                run_dispatch(dev, queue, pool, ppipes[k], pdset, PN / 64u, qp, 1, ts);
                for (int t = 0; t < TRIALS; t++) {
                    run_dispatch(dev, queue, pool, ppipes[k], pdset, PN / 64u, qp, REPS, ts);
                    double ns = (double)(ts[1] - ts[0]) * (double)ts_period;
                    samples[t] = ns / ((double)PN * 64.0 * (double)REPS);
                }
                qsort(samples, (size_t)TRIALS, sizeof(double), cmp_double);
                pmed[k] = samples[TRIALS / 2];
                printf("  pairwise shader=%-18s median=%.4f ns/pair (p25=%.4f p75=%.4f)\n",
                       names[k], pmed[k], samples[TRIALS / 4], samples[3 * TRIALS / 4]);
            }
            printf("  --> GPU compute speedup: %.2fx vs fp32-scaled-base, %.2fx vs fp64-sqrt-base\n",
                   pmed[1] / pmed[0], pmed[2] / pmed[0]);

            vkDestroyQueryPool(dev, qp, NULL);
        }
        free_buf(dev, &stg_x);
        free_buf(dev, &stg_y);
        free_buf(dev, &stg_o);
        free_buf(dev, &dx);
        free_buf(dev, &dy);
        free_buf(dev, &dout);
        free_buf(dev, &dp);
        free_pipe(dev, &pp_asif);
        free_pipe(dev, &pp_base);
        free_pipe(dev, &pp_f64);
        free(px_h);
        free(py_h);
        free(counts);
    }

    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &pipe_asif);
    free_pipe(dev, &pipe_base);
    free_pipe(dev, &pipe_f64);
    free_pipe(dev, &pipe_core);
    vkDestroyCommandPool(dev, pool, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    puts("PASS Vulkan hypot");
    return 0;
}
