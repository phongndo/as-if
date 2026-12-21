/* Vulkan 1.1 synthetic transformer layer. Run all 17 dispatches in one
 * command buffer and check hidden states and LM projections for every
 * token against an independent host execution of the layer. */
#include "../../kernels/x86_64/llm_transformer.h"
#include "vulkan_llm_check.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vulkan_llm.h"

#define VK_CHECK(x) do { VkResult _r = (x); if (_r != VK_SUCCESS) { \
    fprintf(stderr, "Vulkan error %d at %s:%d\n", (int)_r, __FILE__, __LINE__); exit(1); \
} } while (0)

enum { D = 512, N_HEADS = 8, T_KV = 256, D_FF = 1024, VOCAB = 256, BATCH = 16 };
enum { NB_D = D / 32, NB_FF = D_FF / 32 };

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

static void gen_f32(float *dst, size_t n, uint32_t seed, float lo, float hi) {
    for (size_t i = 0; i < n; i++) {
        uint32_t r = hash32((uint32_t)(i * 2654435761u + seed));
        dst[i] = lo + ((float)(r & 0xFFFFu) / 65536.0f) * (hi - lo);
    }
}

static void gen_q4(AsIfQ4Block *weights, size_t count, uint32_t seed) {
    for (size_t i = 0; i < count; i++) {
        uint32_t s = hash32((uint32_t)(i * 2246822519u + seed));
        weights[i].scale = 0.002f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.012f;
        for (size_t j = 0; j < 16; j++) {
            uint32_t q = hash32((uint32_t)(i * 37u + j + seed * 17u));
            weights[i].qs[j] = (uint8_t)(q & 0xFFu);
        }
    }
}

static uint32_t greedy_argmax(const float *logits, size_t v) {
    uint32_t best = 0;
    float bv = logits[0];
    for (size_t i = 1; i < v; i++) if (logits[i] > bv) { bv = logits[i]; best = (uint32_t)i; }
    return best;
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

typedef struct { VkBuffer buf; VkDeviceMemory mem; void *mapped; VkDeviceSize size; } Buf;

static Buf make_buf(VkDevice dev, VkPhysicalDevice pd, VkDeviceSize sz) {
    Buf b = {0};
    b.size = sz;
    VkBufferCreateInfo bci = {
        .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = sz,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, .sharingMode = VK_SHARING_MODE_EXCLUSIVE
    };
    VK_CHECK(vkCreateBuffer(dev, &bci, NULL, &b.buf));
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(dev, b.buf, &mr);
    VkMemoryAllocateInfo mai = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = mr.size,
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
    VkShaderModule mod;
    VkDescriptorSetLayout dsl;
    VkPipelineLayout pl;
    VkPipeline pipe;
    uint32_t nbinds;
} Pipe;

static Pipe make_pipe(VkDevice dev, const char *path, uint32_t nbinds) {
    Pipe p = { .nbinds = nbinds };
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint32_t *code = malloc((size_t)sz);
    if (!code || fread(code, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(1); }
    fclose(f);

    VkShaderModuleCreateInfo smci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = (size_t)sz, .pCode = code
    };
    VK_CHECK(vkCreateShaderModule(dev, &smci, NULL, &p.mod));
    free(code);

    VkDescriptorSetLayoutBinding binds[8];
    for (uint32_t i = 0; i < nbinds; i++) {
        binds[i] = (VkDescriptorSetLayoutBinding){
            .binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT
        };
    }
    VkDescriptorSetLayoutCreateInfo dslci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = nbinds, .pBindings = binds
    };
    VK_CHECK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &p.dsl));
    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &p.dsl
    };
    VK_CHECK(vkCreatePipelineLayout(dev, &plci, NULL, &p.pl));
    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = p.mod, .pName = "main"
        },
        .layout = p.pl
    };
    VK_CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &p.pipe));
    return p;
}

static void free_pipe(VkDevice dev, Pipe *p) {
    vkDestroyPipeline(dev, p->pipe, NULL);
    vkDestroyPipelineLayout(dev, p->pl, NULL);
    vkDestroyDescriptorSetLayout(dev, p->dsl, NULL);
    vkDestroyShaderModule(dev, p->mod, NULL);
}

static VkDescriptorSet alloc_ds(VkDevice dev, VkDescriptorPool pool, const Pipe *p, Buf *const *bufs) {
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = pool, .descriptorSetCount = 1, .pSetLayouts = &p->dsl
    };
    VkDescriptorSet ds;
    VK_CHECK(vkAllocateDescriptorSets(dev, &dsai, &ds));
    VkDescriptorBufferInfo dbis[8];
    VkWriteDescriptorSet writes[8];
    for (uint32_t i = 0; i < p->nbinds; i++) {
        dbis[i] = (VkDescriptorBufferInfo){ .buffer = bufs[i]->buf, .offset = 0, .range = bufs[i]->size };
        writes[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = ds, .dstBinding = i, .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &dbis[i]
        };
    }
    vkUpdateDescriptorSets(dev, p->nbinds, writes, 0, NULL);
    return ds;
}

static void cmd_barrier(VkCommandBuffer cmd) {
    VkMemoryBarrier mb = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
        .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
        .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT
    };
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                         VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
}

static void cmd_dispatch(VkCommandBuffer cmd, const Pipe *p, VkDescriptorSet ds,
                         uint32_t gx, uint32_t gy) {
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pipe);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pl, 0, 1, &ds, 0, NULL);
    vkCmdDispatch(cmd, gx, gy, 1);
    cmd_barrier(cmd);
}

typedef struct { uint32_t n_blocks, batch; float inv_d, eps; } RmsParams;
typedef struct { uint32_t total_blocks; } QuantParams;
typedef struct { uint32_t M, NB, batch, pad; } QLinParams;
typedef struct { uint32_t n_heads, t_kv, batch, pad; } AttnParams;
typedef struct { uint32_t n; } ElemParams;

typedef struct { Buf sc, qs; AsIfQ4Block *cpu; } Q4Buf;
static Q4Buf make_q4_buf(VkDevice dev, VkPhysicalDevice pd, size_t rows, size_t nb, uint32_t seed) {
    Q4Buf b;
    size_t count = rows * nb;
    b.cpu = malloc(count * sizeof(*b.cpu));
    if (!b.cpu) { perror("allocate Q4 weights"); exit(1); }
    gen_q4(b.cpu, count, seed);
    b.sc = make_buf(dev, pd, count * 4);
    b.qs = make_buf(dev, pd, count * 16);
    for (size_t i = 0; i < count; i++) {
        ((float *)b.sc.mapped)[i] = b.cpu[i].scale;
        memcpy((uint8_t *)b.qs.mapped + 16 * i, b.cpu[i].qs, 16);
    }
    return b;
}

static void project(const AsIfQ4Block *w, const AsIfQ8Block *x, float *out,
                    size_t rows, size_t blocks) {
    for (size_t r = 0; r < rows; r++)
        out[r] = as_if_q4_q8_dot_scalar(w + r * blocks, x, blocks);
}

/* Replay asif_llama_layer_token with scalar RMSNorm and dots. The ordinary
 * x86 entry point uses external assembly that requires AVX-512. This path
 * consumes no Vulkan activations, including for the final quantization. */
static void reference_row(const AsIfLlamaLayer *l, const float *in, float *hidden, float *logits) {
    float x[D], q[D], attn[D], o[D], mid[D], gate[D_FF], up[D_FF], ffn[D_FF], down[D];
    AsIfQ8Block qd[NB_D], qff[NB_FF];
    as_if_rmsnorm32_scalar_row(x, in, l->norm1_w, D, l->eps);
    asif_e8m0_quantize_q8(x, qd, NB_D);
    project(l->W_q, qd, q, D, NB_D);
    asif_mha_pow2_online(q, l->K_cache, l->V_cache, attn, N_HEADS, T_KV);
    asif_e8m0_quantize_q8(attn, qd, NB_D);
    project(l->W_o, qd, o, D, NB_D);
    asif_vec_add_f32(in, o, mid, D);

    as_if_rmsnorm32_scalar_row(x, mid, l->norm2_w, D, l->eps);
    asif_e8m0_quantize_q8(x, qd, NB_D);
    project(l->W_gate, qd, gate, D_FF, NB_D);
    project(l->W_up, qd, up, D_FF, NB_D);
    asif_swiglu_f32(gate, up, ffn, D_FF);
    asif_e8m0_quantize_q8(ffn, qff, NB_FF);
    project(l->W_down, qff, down, D, NB_FF);
    asif_vec_add_f32(mid, down, hidden, D);

    asif_e8m0_quantize_q8(hidden, qd, NB_D);
    project(l->W_lm, qd, logits, VOCAB, NB_D);
}

int main(int argc, char **argv) {
    int software = argc == 2 && strcmp(argv[1], "--software") == 0;
    if (argc != 1 && !software) {
        fprintf(stderr, "Usage: %s [--software]\n", argv[0]);
        return 2;
    }
    const uint64_t kZen5Hidden = 0x8c988058286cebd9ULL;
    const uint64_t kZen5Logits = 0x85e17018a97439a4ULL;
    const uint64_t kZen5AllBH  = 0xf1b188410e6452baULL;
    const uint32_t kZen5Tok0   = 225u;

    VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VkInstance inst;
    VK_CHECK(vkCreateInstance(&ici, NULL, &inst));

    uint32_t qfam;
    VkPhysicalDevice pd;
    VkPhysicalDeviceProperties props;
    VK_CHECK(asif_compute_queue(inst, software ? ASIF_SOFTWARE : ASIF_HARDWARE, &pd, &props, &qfam));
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

    Pipe p_rms  = make_pipe(dev, ASIF_LLM_SPV("rmsnorm_32"), 4);
    Pipe p_qnt  = make_pipe(dev, ASIF_LLM_SPV("e8m0_quant"), 4);
    Pipe p_lin  = make_pipe(dev, ASIF_LLM_SPV("q4_q8"),      6);
    Pipe p_attn = make_pipe(dev, ASIF_LLM_SPV("mha_pow2"),   5);
    Pipe p_add  = make_pipe(dev, ASIF_LLM_SPV("vec_add"),    4);
    Pipe p_swig = make_pipe(dev, ASIF_LLM_SPV("swiglu"),     4);

    /* Weights & inputs */
    Buf b_n1 = make_buf(dev, pd, D * 4), b_n2 = make_buf(dev, pd, D * 4);
    gen_f32((float *)b_n1.mapped, D, 0x101u, 0.7f, 1.4f);
    gen_f32((float *)b_n2.mapped, D, 0x202u, 0.7f, 1.4f);
    Q4Buf W_q    = make_q4_buf(dev, pd, D,     NB_D,  0x1001u);
    Q4Buf W_o    = make_q4_buf(dev, pd, D,     NB_D,  0x2002u);
    Q4Buf W_gate = make_q4_buf(dev, pd, D_FF,  NB_D,  0x3003u);
    Q4Buf W_up   = make_q4_buf(dev, pd, D_FF,  NB_D,  0x4004u);
    Q4Buf W_down = make_q4_buf(dev, pd, D,     NB_FF, 0x5005u);
    Q4Buf W_lm   = make_q4_buf(dev, pd, VOCAB, NB_D,  0x6006u);

    Buf b_K = make_buf(dev, pd, N_HEADS * T_KV * 64 * 4);
    Buf b_V = make_buf(dev, pd, N_HEADS * T_KV * 64 * 4);
    Buf b_hin = make_buf(dev, pd, BATCH * D * 4);
    gen_f32((float *)b_K.mapped, N_HEADS * T_KV * 64, 0x7007u, -1.5f, 1.5f);
    gen_f32((float *)b_V.mapped, N_HEADS * T_KV * 64, 0x8008u, -1.5f, 1.5f);
    for (int t = 0; t < BATCH; t++)
        gen_f32((float *)b_hin.mapped + (size_t)t * D, D, 0x9009u + (uint32_t)t * 131u, -2.0f, 2.0f);

    const AsIfLlamaLayer layer = {
        .D = D, .n_heads = N_HEADS, .t_kv = T_KV, .D_ff = D_FF, .vocab = VOCAB, .eps = 1e-5f,
        .norm1_w = b_n1.mapped, .norm2_w = b_n2.mapped,
        .W_q = W_q.cpu, .W_o = W_o.cpu, .W_gate = W_gate.cpu, .W_up = W_up.cpu,
        .W_down = W_down.cpu, .W_lm = W_lm.cpu,
        .K_cache = b_K.mapped, .V_cache = b_V.mapped,
    };
    float ref_hidden[BATCH * D], ref_logits[BATCH * VOCAB];
    uint32_t ref_tokens[BATCH];
    for (size_t t = 0; t < BATCH; t++) {
        reference_row(&layer, (const float *)b_hin.mapped + t * D,
                      ref_hidden + t * D, ref_logits + t * VOCAB);
        ref_tokens[t] = asif_greedy_argmax(ref_logits + t * VOCAB, VOCAB);
    }
    free(W_q.cpu); free(W_o.cpu); free(W_gate.cpu); free(W_up.cpu);
    free(W_down.cpu); free(W_lm.cpu);
    if (fnv1a_word32(ref_hidden, D) != kZen5Hidden || fnv1a_word32(ref_logits, VOCAB) != kZen5Logits ||
        fnv1a_word32(ref_hidden, BATCH * D) != kZen5AllBH ||
        fnv1a_word32(ref_logits, BATCH * VOCAB) != 0x128667f1eebdc7ceULL ||
        ref_tokens[0] != kZen5Tok0) {
        fprintf(stderr, "FAIL transformer host fixture changed\n");
        return 1;
    }

    /* Activations & scratch */
    Buf b_x1   = make_buf(dev, pd, BATCH * D * 4);
    Buf b_q    = make_buf(dev, pd, BATCH * D * 4);
    Buf b_attn = make_buf(dev, pd, BATCH * D * 4);
    Buf b_o    = make_buf(dev, pd, BATCH * D * 4);
    Buf b_hmid = make_buf(dev, pd, BATCH * D * 4);
    Buf b_x2   = make_buf(dev, pd, BATCH * D * 4);
    Buf b_gate = make_buf(dev, pd, BATCH * D_FF * 4);
    Buf b_up   = make_buf(dev, pd, BATCH * D_FF * 4);
    Buf b_ffn  = make_buf(dev, pd, BATCH * D_FF * 4);
    Buf b_down = make_buf(dev, pd, BATCH * D * 4);
    Buf b_hout = make_buf(dev, pd, BATCH * D * 4);
    Buf b_log  = make_buf(dev, pd, BATCH * VOCAB * 4);
    Buf b_qsc  = make_buf(dev, pd, BATCH * NB_FF * 4);
    Buf b_qqs  = make_buf(dev, pd, BATCH * D_FF);

    Buf *scratch[] = { &b_x1, &b_q, &b_attn, &b_o, &b_hmid, &b_x2, &b_gate,
                       &b_up, &b_ffn, &b_down, &b_qsc, &b_qqs };

    /* Param buffers */
    Buf bp_rms = make_buf(dev, pd, sizeof(RmsParams));
    Buf bp_qd  = make_buf(dev, pd, sizeof(QuantParams));
    Buf bp_qff = make_buf(dev, pd, sizeof(QuantParams));
    Buf bp_lq  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_lff = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_ldn = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_llm = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_att = make_buf(dev, pd, sizeof(AttnParams));
    Buf bp_epd = make_buf(dev, pd, sizeof(ElemParams));
    Buf bp_epf = make_buf(dev, pd, sizeof(ElemParams));

    VkDescriptorPoolSize dps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 128 };
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 24, .poolSizeCount = 1, .pPoolSizes = &dps
    };
    VkDescriptorPool dpool;
    VK_CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));

    /* Pre-bind all 17 stage descriptor sets */
    VkDescriptorSet ds_rms1 = alloc_ds(dev, dpool, &p_rms,  (Buf *[]){ &b_hin, &b_n1, &b_x1, &bp_rms });
    VkDescriptorSet ds_q1   = alloc_ds(dev, dpool, &p_qnt,  (Buf *[]){ &b_x1, &b_qsc, &b_qqs, &bp_qd });
    VkDescriptorSet ds_wq   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_q.sc, &W_q.qs, &b_qsc, &b_qqs, &b_q, &bp_lq });
    VkDescriptorSet ds_att  = alloc_ds(dev, dpool, &p_attn, (Buf *[]){ &b_q, &b_K, &b_V, &b_attn, &bp_att });
    VkDescriptorSet ds_qatt = alloc_ds(dev, dpool, &p_qnt,  (Buf *[]){ &b_attn, &b_qsc, &b_qqs, &bp_qd });
    VkDescriptorSet ds_wo   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_o.sc, &W_o.qs, &b_qsc, &b_qqs, &b_o, &bp_lq });
    VkDescriptorSet ds_add1 = alloc_ds(dev, dpool, &p_add,  (Buf *[]){ &b_hin, &b_o, &b_hmid, &bp_epd });
    VkDescriptorSet ds_rms2 = alloc_ds(dev, dpool, &p_rms,  (Buf *[]){ &b_hmid, &b_n2, &b_x2, &bp_rms });
    VkDescriptorSet ds_q2   = alloc_ds(dev, dpool, &p_qnt,  (Buf *[]){ &b_x2, &b_qsc, &b_qqs, &bp_qd });
    VkDescriptorSet ds_wg   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_gate.sc, &W_gate.qs, &b_qsc, &b_qqs, &b_gate, &bp_lff });
    VkDescriptorSet ds_wu   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_up.sc, &W_up.qs, &b_qsc, &b_qqs, &b_up, &bp_lff });
    VkDescriptorSet ds_swig = alloc_ds(dev, dpool, &p_swig, (Buf *[]){ &b_gate, &b_up, &b_ffn, &bp_epf });
    VkDescriptorSet ds_qff  = alloc_ds(dev, dpool, &p_qnt,  (Buf *[]){ &b_ffn, &b_qsc, &b_qqs, &bp_qff });
    VkDescriptorSet ds_wd   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_down.sc, &W_down.qs, &b_qsc, &b_qqs, &b_down, &bp_ldn });
    VkDescriptorSet ds_add2 = alloc_ds(dev, dpool, &p_add,  (Buf *[]){ &b_hmid, &b_down, &b_hout, &bp_epd });
    VkDescriptorSet ds_qo   = alloc_ds(dev, dpool, &p_qnt,  (Buf *[]){ &b_hout, &b_qsc, &b_qqs, &bp_qd });
    VkDescriptorSet ds_wlm  = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_lm.sc, &W_lm.qs, &b_qsc, &b_qqs, &b_log, &bp_llm });

    VkCommandPoolCreateInfo cplci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = qfam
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
    for (int bi = 0; bi < 2; bi++) {
        uint32_t B = batches[bi];
        *(RmsParams *)bp_rms.mapped   = (RmsParams){ NB_D, B, 1.0f / (float)D, 1e-5f };
        *(QuantParams *)bp_qd.mapped  = (QuantParams){ B * NB_D };
        *(QuantParams *)bp_qff.mapped = (QuantParams){ B * NB_FF };
        *(QLinParams *)bp_lq.mapped   = (QLinParams){ D, NB_D, B, 0 };
        *(QLinParams *)bp_lff.mapped  = (QLinParams){ D_FF, NB_D, B, 0 };
        *(QLinParams *)bp_ldn.mapped  = (QLinParams){ D, NB_FF, B, 0 };
        *(QLinParams *)bp_llm.mapped  = (QLinParams){ VOCAB, NB_D, B, 0 };
        *(AttnParams *)bp_att.mapped  = (AttnParams){ N_HEADS, T_KV, B, 0 };
        *(ElemParams *)bp_epd.mapped  = (ElemParams){ B * D };
        *(ElemParams *)bp_epf.mapped  = (ElemParams){ B * D_FF };

        VkCommandBufferBeginInfo cbbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
        VK_CHECK(vkBeginCommandBuffer(cmd, &cbbi));
        cmd_dispatch(cmd, &p_rms,  ds_rms1, B, 1);
        cmd_dispatch(cmd, &p_qnt,  ds_q1,   (B * NB_D + 31) / 32, 1);
        cmd_dispatch(cmd, &p_lin,  ds_wq,   D / 32, B);
        cmd_dispatch(cmd, &p_attn, ds_att,  N_HEADS, B);
        cmd_dispatch(cmd, &p_qnt,  ds_qatt, (B * NB_D + 31) / 32, 1);
        cmd_dispatch(cmd, &p_lin,  ds_wo,   D / 32, B);
        cmd_dispatch(cmd, &p_add,  ds_add1, (B * D + 63) / 64, 1);
        cmd_dispatch(cmd, &p_rms,  ds_rms2, B, 1);
        cmd_dispatch(cmd, &p_qnt,  ds_q2,   (B * NB_D + 31) / 32, 1);
        cmd_dispatch(cmd, &p_lin,  ds_wg,   D_FF / 32, B);
        cmd_dispatch(cmd, &p_lin,  ds_wu,   D_FF / 32, B);
        cmd_dispatch(cmd, &p_swig, ds_swig, (B * D_FF + 63) / 64, 1);
        cmd_dispatch(cmd, &p_qnt,  ds_qff,  (B * NB_FF + 31) / 32, 1);
        cmd_dispatch(cmd, &p_lin,  ds_wd,   D / 32, B);
        cmd_dispatch(cmd, &p_add,  ds_add2, (B * D + 63) / 64, 1);
        cmd_dispatch(cmd, &p_qnt,  ds_qo,   (B * NB_D + 31) / 32, 1);
        cmd_dispatch(cmd, &p_lin,  ds_wlm,  VOCAB / 32, B);
        VK_CHECK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));

        VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmd };
        for (int submit = 1; submit <= 2; submit++) {
            for (size_t i = 0; i < sizeof(scratch) / sizeof(scratch[0]); i++)
                memset(scratch[i]->mapped, 0, scratch[i]->size);
            memset(b_hout.mapped, 0xff, b_hout.size);
            memset(b_log.mapped, 0xff, b_log.size);
            VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
            VK_CHECK(vkQueueWaitIdle(queue));

            const float *ho = b_hout.mapped, *lo = b_log.mapped;
            check_llm_rows("hidden", B, submit, BATCH, D, ho, ref_hidden);
            check_llm_rows("logits", B, submit, BATCH, VOCAB, lo, ref_logits);
            for (size_t t = 0; t < B; t++) {
                if (greedy_argmax(lo + t * VOCAB, VOCAB) != ref_tokens[t]) {
                    fprintf(stderr, "FAIL greedy token B=%u submit=%d row=%zu\n", B, submit, t);
                    return 1;
                }
            }
            printf("Vulkan transformer B=%u submit=%d hidden=%u logits=%u tokens=%u"
                   " row0=%016" PRIx64 "/%016" PRIx64 "/%u all=%016" PRIx64 "/%016" PRIx64 "\n",
                   B, submit, B * D, B * VOCAB, B, fnv1a_word32(ho, D),
                   fnv1a_word32(lo, VOCAB), ref_tokens[0],
                   fnv1a_word32(ho, (size_t)B * D), fnv1a_word32(lo, (size_t)B * VOCAB));
        }
    }
    printf("PASS Vulkan transformer [%s] vs host layer and host greedy selection\n", props.deviceName);

    vkDestroyCommandPool(dev, cpool, NULL);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &p_rms); free_pipe(dev, &p_qnt); free_pipe(dev, &p_lin);
    free_pipe(dev, &p_attn); free_pipe(dev, &p_add); free_pipe(dev, &p_swig);
    Buf *all_b[] = { &b_n1, &b_n2, &W_q.sc, &W_q.qs, &W_o.sc, &W_o.qs, &W_gate.sc, &W_gate.qs,
                     &W_up.sc, &W_up.qs, &W_down.sc, &W_down.qs, &W_lm.sc, &W_lm.qs,
                     &b_K, &b_V, &b_hin, &b_x1, &b_q, &b_attn, &b_o, &b_hmid, &b_x2,
                     &b_gate, &b_up, &b_ffn, &b_down, &b_hout, &b_log, &b_qsc, &b_qqs,
                     &bp_rms, &bp_qd, &bp_qff, &bp_lq, &bp_lff, &bp_ldn, &bp_llm,
                     &bp_att, &bp_epd, &bp_epf };
    for (size_t i = 0; i < sizeof(all_b) / sizeof(all_b[0]); i++) free_buf(dev, all_b[i]);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return 0;
}
