/* Vulkan 1.1 binary32 cube-root checks. Smoke uses a strided input buffer
 * with edge cases. --all generates consecutive input words on the device.
 * --bench runs the smoke check first, then times the two shaders. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../oracle/cube_midpoint.h"
#include "vulkan_queue.h"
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

enum { LOCAL_SIZE = 64, SMOKE = 1u << 18, FULL_CHUNK = 1u << 24, BN = 1u << 22 };

static uint32_t dispatch_groups(const VkPhysicalDeviceLimits *limits, uint32_t n) {
    require(n && n % LOCAL_SIZE == 0 &&
            LOCAL_SIZE <= limits->maxComputeWorkGroupSize[0] &&
            LOCAL_SIZE <= limits->maxComputeWorkGroupInvocations &&
            n / LOCAL_SIZE <= limits->maxComputeWorkGroupCount[0],
            "unsupported cube-root dispatch size");
    require((VkDeviceSize)n * sizeof(uint32_t) <= limits->maxStorageBufferRange,
            "cube-root buffer exceeds device range");
    return n / LOCAL_SIZE;
}

static void check_outputs(const char *name, CubeCounts *counts, const uint32_t *inputs,
                          Params prm, const uint32_t *outputs) {
    require(prm.mode == (inputs != NULL) && prm.n &&
            (uint64_t)prm.base + prm.n <= (UINT64_C(1) << 32),
            "invalid cube-root input range");
    uint32_t i = cube_check_words(counts, inputs, prm.base, outputs, prm.n);
    if (i != prm.n) {
        fprintf(stderr, "%s output sentinel at index %u x=0x%08x (unwritten or invalid)\n",
                name, i, inputs ? inputs[i] : prm.base + i);
        exit(1);
    }
}

static void report(const char *name, const char *mode, CubeCounts counts, uint64_t expected) {
    require(expected && counts.checked == expected, "incomplete cube-root coverage");
    printf("%s %s: %" PRIu64 " / %" PRIu64 " mismatches (%.6f%%)",
           name, mode, counts.mismatches, counts.checked,
           100.0 * (double)counts.mismatches / (double)counts.checked);
    if (counts.mismatches)
        printf(" first x=0x%08x result=0x%08x", counts.first_x, counts.first_y);
    if (counts.nans)
        printf(" nans=%" PRIu64 " unchanged_signaling=%" PRIu64 " changed_sign_or_payload=%" PRIu64,
               counts.nans, counts.unchanged_signaling, counts.changed_payload);
    putchar('\n');
}

int main(int argc, char **argv) {
    int software = 0, do_all = 0, do_bench = 0, nonfinite = 0;
    const char *dir = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--software") && !software) software = 1;
        else if (!strcmp(argv[i], "--all") && !do_all && !do_bench && !nonfinite) do_all = 1;
        else if (!strcmp(argv[i], "--bench") && !do_all && !do_bench && !nonfinite) do_bench = 1;
        else if (!strcmp(argv[i], "--nonfinite") && !do_all && !do_bench && !nonfinite) nonfinite = 1;
        else if (!dir && argv[i][0] && argv[i][0] != '-') dir = argv[i];
        else {
            fprintf(stderr, "usage: test-vulkan-cbrt [--software] [--all | --bench | --nonfinite] [dir]\n");
            return 2;
        }
    }
    if (!dir) dir = "build";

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
    printf("%s: %s (PCI %04x:%04x, tsPeriod=%.2f ns)\n",
           software ? "Software" : "GPU", props.deviceName,
           props.vendorID, props.deviceID, (double)ts_period);
    const uint32_t CHUNK = do_all ? FULL_CHUNK : SMOKE;
    const uint32_t groups = dispatch_groups(&props.limits, CHUNK);
    const uint32_t bench_groups = do_bench ? dispatch_groups(&props.limits, BN) : 0;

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
    require(strlen(dir) + sizeof("/cbrtf_base.spv") <= sizeof(p_base), "shader path too long");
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

    uint32_t *hin = NULL;
    void *ptr;
    if (!do_all && !nonfinite) {
        hin = malloc(SMOKE * sizeof(*hin));
        require(hin != NULL, "oom");
        for (uint32_t i = 0; i < SMOKE; i++) hin[i] = i * 16384u + (i & 15u);
        const uint32_t edges[] = {
            0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x007fffffu,
            0x00800000u, 0x3f800000u, 0xbf800000u, 0x41000000u, 0x41d80000u,
            0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u, 0x7fc00005u, 0x7f800007u
        };
        memcpy(hin, edges, sizeof(edges));
        VK(vkMapMemory(dev, bsrc.mem, 0, bsrc.size, 0, &ptr));
        memcpy(ptr, hin, bsrc.size);
        vkUnmapMemory(dev, bsrc.mem);
    }

    const uint64_t expected = do_all ? UINT64_C(1) << 32 : nonfinite ? 1u << 24 : SMOKE;
    const char *names[] = { "cbrtf_cr", "cbrtf_base" };
    Pipe *pipes[] = { &pipe_cr, &pipe_base };
    CubeCounts counts[2] = {0};
    VK(vkMapMemory(dev, bdst.mem, 0, bdst.size, 0, &ptr));
    uint32_t *outputs = ptr;
    for (uint64_t start = 0; start < expected; start += CHUNK) {
        uint32_t base = (uint32_t)start;
        if (nonfinite) {
            /* Two aligned runs of 2^23 words, infinity then every payload. */
            base = 0x7f800000u | (base & 0x007fffffu) | ((base >> 23) << 31);
        }
        Params prm = { .n = CHUNK, .base = base, .mode = hin ? 1u : 0u };
        VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
        memcpy(ptr, &prm, sizeof(prm));
        vkUnmapMemory(dev, bprm.mem);

        for (unsigned k = 0; k < 2; ++k) {
            uint64_t offset = nonfinite ? (counts[k].checked < 0x800000u ? 0x7f800000u : 0xff000000u) : 0;
            require(counts[k].checked + offset == prm.base && counts[k].checked + prm.n <= expected,
                    "noncontiguous cube-root coverage");
            /* Queue submission publishes coherent host writes. run_cmd orders
             * shader writes before host reads and waits for completion. */
            for (uint32_t i = 0; i < CHUNK; ++i) outputs[i] = CUBE_SENTINEL;
            run_cmd(dev, queue, pool, pipes[k], dset, groups, VK_NULL_HANDLE, 1, NULL);
            check_outputs(names[k], &counts[k], hin, prm, outputs);
        }
    }
    vkUnmapMemory(dev, bdst.mem);
    free(hin);
    for (unsigned k = 0; k < 2; ++k) {
        if (do_all || nonfinite) require(counts[k].nans == 0xfffffeu, "incorrect NaN coverage");
        report(names[k], do_all ? "all" : nonfinite ? "nonfinite" : "smoke", counts[k], expected);
    }
    require(!counts[0].mismatches, "cbrtf_cr failed the integer midpoint check");
    if (nonfinite)
        require(!counts[1].mismatches, "cbrtf_base failed the special-value check");

    if (do_bench) {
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
        /* Generate binary32 inputs in [1, 1.5) on the device. */
        Params prm = { .n = BN, .base = 0x3f800000u, .mode = 0u };
        VK(vkMapMemory(dev, bprm.mem, 0, bprm.size, 0, &ptr));
        memcpy(ptr, &prm, sizeof(prm));
        vkUnmapMemory(dev, bprm.mem);

        double med[2];
        printf("\nGPU Benchmark (N=%u, reps=%u, trials=%d, on-chip normal inputs -> device-local out):\n",
               BN, REPS, TRIALS);
        for (int k = 0; k < 2; k++) {
            double s[15];
            uint64_t ts[2];
            run_cmd(dev, queue, pool, pipes[k], bdset, bench_groups, qp, 2, ts);
            for (int t = 0; t < TRIALS; t++) {
                run_cmd(dev, queue, pool, pipes[k], bdset, bench_groups, qp, REPS, ts);
                s[t] = (double)(ts[1] - ts[0]) * (double)ts_period / ((double)BN * (double)REPS);
            }
            qsort(s, (size_t)TRIALS, sizeof(double), cmp_d);
            med[k] = s[TRIALS / 2];
            printf("  shader=%-24s median=%.4f ns/elem (p25=%.4f p75=%.4f)\n",
                   names[k], med[k], s[TRIALS / 4], s[3 * TRIALS / 4]);
        }
        printf("  --> speedup cr vs exp2/log2: %.2fx\n",
               med[1] / med[0]);
        vkDestroyQueryPool(dev, qp, NULL);
        free_buf(dev, &ddst);
    }

    free_buf(dev, &bsrc); free_buf(dev, &bdst); free_buf(dev, &bprm);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &pipe_cr); free_pipe(dev, &pipe_base);
    vkDestroyCommandPool(dev, pool, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return 0;
}
