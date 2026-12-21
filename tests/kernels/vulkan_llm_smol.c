/* Sequential SmolLM2 Q4_0 check. The host supplies token embeddings,
 * handles greedy selection and checks the last logit and cache hashes.
 * Append --trace PATH to keep every choice for tests/inference/replay.py.
 * Only a trailing --software permits a CPU Vulkan device. */
#define _POSIX_C_SOURCE 200809L
#include "../../kernels/x86_64/llm_smol.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../inference/words.h"
#include "vulkan_llm.h"

#pragma STDC FP_CONTRACT OFF

#define VK_CHECK(x) do { VkResult _r = (x); if (_r != VK_SUCCESS) { \
    fprintf(stderr, "Vulkan error %d at %s:%d\n", (int)_r, __FILE__, __LINE__); exit(1); \
} } while (0)

static uint64_t fnv1a_f32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)asif_f32_to_u32(a[i]);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv1a_u32(const uint32_t *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)a[i];
        h *= 1099511628211ULL;
    }
    return h;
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
    uint32_t *code = (uint32_t *)malloc((size_t)sz);
    if (!code || fread(code, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(1); }
    fclose(f);
    VkShaderModuleCreateInfo smci = {
        .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = (size_t)sz, .pCode = code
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
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                   .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = p.mod, .pName = "main" },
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

typedef struct { VkBuffer buf; VkDeviceSize off; VkDeviceSize rng; } Slice;

static Slice s_full(const Buf *b) { return (Slice){ b->buf, 0, b->size }; }
static Slice s_sub(const Buf *b, VkDeviceSize off, VkDeviceSize rng) { return (Slice){ b->buf, off, rng }; }

static VkDescriptorSet alloc_ds(VkDevice dev, VkDescriptorPool pool, const Pipe *p, const Slice *sl) {
    VkDescriptorSetAllocateInfo dsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = pool, .descriptorSetCount = 1, .pSetLayouts = &p->dsl
    };
    VkDescriptorSet ds;
    VK_CHECK(vkAllocateDescriptorSets(dev, &dsai, &ds));
    VkDescriptorBufferInfo bi[8];
    VkWriteDescriptorSet w[8];
    for (uint32_t i = 0; i < p->nbinds; i++) {
        bi[i] = (VkDescriptorBufferInfo){ .buffer = sl[i].buf, .offset = sl[i].off, .range = sl[i].rng };
        w[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = ds, .dstBinding = i,
            .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &bi[i]
        };
    }
    vkUpdateDescriptorSets(dev, p->nbinds, w, 0, NULL);
    return ds;
}

static void cmd_dispatch(VkCommandBuffer cmd, const Pipe *p, VkDescriptorSet ds, uint32_t gx) {
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pipe);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pl, 0, 1, &ds, 0, NULL);
    vkCmdDispatch(cmd, gx, 1, 1);
    VkMemoryBarrier mb = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
        .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
        .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT
    };
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                         0, 1, &mb, 0, NULL, 0, NULL);
}

typedef struct { uint32_t n_blocks, n_rows; float inv_d, eps; } RmsParams;
typedef struct { uint32_t total_blocks; } QuantParams;
typedef struct { uint32_t M, n_blocks, B, pad; } QLinParams;
typedef struct { uint32_t nh_pack, max_t, pos, neg_step_bits; } RopeKvParams;
typedef struct { uint32_t n_heads, max_t, cur_len, n_heads_kv; } CausalAttnParams;
typedef struct { uint32_t n; } ElemParams;

static VkDeviceSize align256(VkDeviceSize x) { return (x + 255u) & ~(VkDeviceSize)255u; }

typedef struct {
    VkDeviceSize sc_off, sc_sz;
    VkDeviceSize qs_off, qs_sz;
} Q4Slice;

static Q4Slice pack_q4(const AsIfQ4Block *W, size_t n_blocks,
                       uint8_t *sc_base, VkDeviceSize *sc_cur,
                       uint8_t *qs_base, VkDeviceSize *qs_cur) {
    Q4Slice s;
    s.sc_off = *sc_cur; s.sc_sz = (VkDeviceSize)(n_blocks * 4u);
    s.qs_off = *qs_cur; s.qs_sz = (VkDeviceSize)(n_blocks * 16u);
    float *sc_dst = (float *)(sc_base + s.sc_off);
    uint8_t *qs_dst = qs_base + s.qs_off;
    for (size_t b = 0; b < n_blocks; b++) {
        sc_dst[b] = W[b].scale;
        memcpy(qs_dst + b * 16u, W[b].qs, 16);
    }
    *sc_cur = align256(*sc_cur + s.sc_sz);
    *qs_cur = align256(*qs_cur + s.qs_sz);
    return s;
}

typedef struct {
    VkDeviceSize attn_norm_off, ffn_norm_off;
    Q4Slice wq, wk, wv, wo, wgate, wup, wdown;
} LayerOff;

/* The pinned workload and the custom prompt controls require finite
 * scores and cache entries. Each step must replace its own NaN fill,
 * even when the next winner or cache contents happen to repeat. Host
 * access is between completed submissions on coherent mapped buffers. */
static void finite_row(const float *x, size_t n, const char *what, uint32_t pos) {
    for (size_t i = 0; i < n; ++i)
        if ((asif_f32_to_u32(x[i]) & 0x7f800000u) == 0x7f800000u) {
            fprintf(stderr, "missing or nonfinite %s[%zu] at position %u\n", what, i, pos);
            exit(1);
        }
}

static void step_buffers(const AsIfSmolModel *m, const Buf *key, const Buf *value,
                         VkDeviceSize layer_stride, uint32_t stride, uint32_t pos,
                         const Buf *logits, int check) {
    if (logits) {
        if (check) finite_row(logits->mapped, m->vocab, "logits", pos);
        else memset(logits->mapped, 0xff, logits->size);
    }
    for (uint32_t l = 0; l < m->n_layers; ++l)
        for (uint32_t h = 0; h < m->n_heads_kv; ++h) {
            size_t offset = l * layer_stride + ((size_t)h * stride + pos) * m->d_head * sizeof(float);
            void *k = (unsigned char *)key->mapped + offset;
            void *v = (unsigned char *)value->mapped + offset;
            if (check) {
                finite_row(k, m->d_head, "K", pos);
                finite_row(v, m->d_head, "V", pos);
            } else {
                memset(k, 0xff, m->d_head * sizeof(float));
                memset(v, 0xff, m->d_head * sizeof(float));
            }
        }
}

int main(int argc, char **argv) {
    int software = argc > 1 && strcmp(argv[argc - 1], "--software") == 0;
    if (software) --argc;
    const char *model_path = (argc > 1) ? argv[1] : ".local/refs/smol-q4_0.gguf";
    SmolRequest request = smol_demo;
    int custom;
    const char *trace = smol_gpu_arguments(argc, argv, 2, &request, &custom);
    const uint32_t N_PROMPT = request.length, N_GEN = request.count, MAX_T = request.stride;
    const uint32_t *prompt = request.tokens;
    AsIfSmolModel M;
    if (asif_smol_load_gguf(model_path, &M) != 0) {
        fprintf(stderr, "FATAL: failed to load GGUF model: %s\n", model_path);
        return 1;
    }

    if (M.n_layers != 30 || M.D != 576 || M.D_ff != 1536 || M.vocab != 49152 ||
        M.n_heads != 9 || M.n_heads_kv != 3 || M.d_head != 64) {
        asif_smol_free(&M);
        return 2;
    }
    /* Exact Zen 5 AVX-512 reference hashes for SmolLM2-135M (smol-q4_0.gguf) */
    const uint64_t kZen5TokH    = 0xe15766f19965d16cULL;
    const uint64_t kZen5LogitsH = 0xb223fa284b4b0fffULL;
    const uint64_t kZen5K30H    = 0x8f4eefb3a9d1e2d8ULL;
    const uint64_t kZen5V30H    = 0x3b92702d7be0bdadULL;

    const uint32_t NL = M.n_layers, D = M.D, D_FF = M.D_ff;
    const uint32_t NB_D = D / 32u, NB_FF = D_FF / 32u;
    const uint32_t KV_DIM = M.n_heads_kv * M.d_head;

    VkApplicationInfo ai = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &ai };
    VkInstance inst;
    VK_CHECK(vkCreateInstance(&ici, NULL, &inst));
    uint32_t qfam;
    VkPhysicalDevice pd;
    VkPhysicalDeviceProperties props;
    VK_CHECK(asif_compute_queue(inst, software ? ASIF_SOFTWARE : ASIF_HARDWARE, &pd, &props, &qfam));
    printf("Selected %s Vulkan [%s] vendor=%04x device=%04x driver=%08x strict=%d\n",
           software ? "software" : "GPU", props.deviceName, props.vendorID, props.deviceID,
           props.driverVersion, asif_strict_shaders());
    float prio = 1.0f;
    VkDeviceQueueCreateInfo dqci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = qfam, .queueCount = 1, .pQueuePriorities = &prio
    };
    VkDeviceCreateInfo dci = {
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .queueCreateInfoCount = 1, .pQueueCreateInfos = &dqci
    };
    VkDevice dev;
    VK_CHECK(asif_llm_device(pd, dci, &dev));
    VkQueue queue;
    vkGetDeviceQueue(dev, qfam, 0, &queue);

    Pipe p_rms  = make_pipe(dev, ASIF_LLM_SPV("rmsnorm_32"), 4);
    Pipe p_qnt  = make_pipe(dev, ASIF_LLM_SPV("e8m0_quant"), 4);
    Pipe p_lin  = make_pipe(dev, ASIF_LLM_SPV("q4_q8"),      6);
    Pipe p_rope = make_pipe(dev, ASIF_LLM_SPV("rope_kv"),    6);
    Pipe p_attn = make_pipe(dev, ASIF_LLM_SPV("mha_causal"), 5);
    Pipe p_swig = make_pipe(dev, ASIF_LLM_SPV("swiglu"),     4);
    Pipe p_add  = make_pipe(dev, ASIF_LLM_SPV("vec_add"),    4);

    /* Pack all 30 layers' Q4_0 weights + tied LM head into ONE sc buffer + ONE qs buffer */
    size_t per_layer_blocks = (size_t)D * NB_D * 3u + (size_t)KV_DIM * NB_D * 2u
                            + (size_t)D_FF * NB_D * 2u + (size_t)D * NB_FF;
    size_t lm_blocks = (size_t)M.vocab * NB_D;
    size_t total_blocks = (size_t)NL * per_layer_blocks + lm_blocks;
    VkDeviceSize sc_cap = (VkDeviceSize)(total_blocks * 4u) + (VkDeviceSize)(NL * 10u + 4u) * 256u;
    VkDeviceSize qs_cap = (VkDeviceSize)(total_blocks * 16u) + (VkDeviceSize)(NL * 10u + 4u) * 256u;
    VkDeviceSize norm_stride = align256((VkDeviceSize)D * 4u);
    VkDeviceSize norm_cap = (VkDeviceSize)(2u * NL + 1u) * norm_stride;

    Buf b_wsc  = make_buf(dev, pd, sc_cap);
    Buf b_wqs  = make_buf(dev, pd, qs_cap);
    Buf b_norm = make_buf(dev, pd, norm_cap);

    LayerOff *loff = (LayerOff *)calloc(NL, sizeof(LayerOff));
    VkDeviceSize sc_cur = 0, qs_cur = 0, norm_cur = 0;
    for (uint32_t l = 0; l < NL; l++) {
        const AsIfSmolLayer *L = &M.layers[l];
        loff[l].attn_norm_off = norm_cur;
        memcpy((uint8_t *)b_norm.mapped + norm_cur, L->attn_norm, D * 4u);
        norm_cur += norm_stride;
        loff[l].ffn_norm_off = norm_cur;
        memcpy((uint8_t *)b_norm.mapped + norm_cur, L->ffn_norm, D * 4u);
        norm_cur += norm_stride;

        loff[l].wq    = pack_q4(L->W_q,    (size_t)D * NB_D,      (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
        loff[l].wk    = pack_q4(L->W_k,    (size_t)KV_DIM * NB_D, (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
        loff[l].wv    = pack_q4(L->W_v,    (size_t)KV_DIM * NB_D, (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
        loff[l].wo    = pack_q4(L->W_o,    (size_t)D * NB_D,      (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
        loff[l].wgate = pack_q4(L->W_gate, (size_t)D_FF * NB_D,   (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
        loff[l].wup   = pack_q4(L->W_up,   (size_t)D_FF * NB_D,   (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
        loff[l].wdown = pack_q4(L->W_down, (size_t)D * NB_FF,     (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);
    }
    VkDeviceSize out_norm_off = norm_cur;
    memcpy((uint8_t *)b_norm.mapped + out_norm_off, M.output_norm, D * 4u);
    Q4Slice wlm = pack_q4(M.output_weight, lm_blocks, (uint8_t *)b_wsc.mapped, &sc_cur, (uint8_t *)b_wqs.mapped, &qs_cur);

    /* Packed 30-layer K_cache and V_cache (each layer aligned to 256 bytes) */
    VkDeviceSize kv_layer_bytes = (VkDeviceSize)M.n_heads_kv * MAX_T * 64u * 4u;
    VkDeviceSize kv_layer_stride = align256(kv_layer_bytes);
    Buf b_Kc = make_buf(dev, pd, (VkDeviceSize)NL * kv_layer_stride);
    Buf b_Vc = make_buf(dev, pd, (VkDeviceSize)NL * kv_layer_stride);
    memset(b_Kc.mapped, 0, b_Kc.size);
    memset(b_Vc.mapped, 0, b_Vc.size);

    /* Activation scratch buffers */
    Buf b_h    = make_buf(dev, pd, D * 4u);
    Buf b_x1   = make_buf(dev, pd, D * 4u);
    Buf b_q    = make_buf(dev, pd, D * 4u);
    Buf b_k    = make_buf(dev, pd, KV_DIM * 4u);
    Buf b_v    = make_buf(dev, pd, KV_DIM * 4u);
    Buf b_attn = make_buf(dev, pd, D * 4u);
    Buf b_o    = make_buf(dev, pd, D * 4u);
    Buf b_hmid = make_buf(dev, pd, D * 4u);
    Buf b_gate = make_buf(dev, pd, D_FF * 4u);
    Buf b_up   = make_buf(dev, pd, D_FF * 4u);
    Buf b_ffn  = make_buf(dev, pd, D_FF * 4u);
    Buf b_log  = make_buf(dev, pd, (VkDeviceSize)M.vocab * 4u);
    Buf b_qsc  = make_buf(dev, pd, NB_FF * 4u);
    Buf b_qqs  = make_buf(dev, pd, D_FF);

    Buf bp_rms  = make_buf(dev, pd, sizeof(RmsParams));
    Buf bp_qd   = make_buf(dev, pd, sizeof(QuantParams));
    Buf bp_qff  = make_buf(dev, pd, sizeof(QuantParams));
    Buf bp_lq   = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_lkv  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_lff  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_ldn  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_llm  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_rope = make_buf(dev, pd, sizeof(RopeKvParams));
    Buf bp_att  = make_buf(dev, pd, sizeof(CausalAttnParams));
    Buf bp_epd  = make_buf(dev, pd, sizeof(ElemParams));
    Buf bp_epf  = make_buf(dev, pd, sizeof(ElemParams));

    *(RmsParams *)bp_rms.mapped   = (RmsParams){ NB_D, 1, 1.0f / (float)D, M.eps };
    *(QuantParams *)bp_qd.mapped  = (QuantParams){ NB_D };
    *(QuantParams *)bp_qff.mapped = (QuantParams){ NB_FF };
    *(QLinParams *)bp_lq.mapped   = (QLinParams){ D, NB_D, 1, 0 };
    *(QLinParams *)bp_lkv.mapped  = (QLinParams){ KV_DIM, NB_D, 1, 0 };
    *(QLinParams *)bp_lff.mapped  = (QLinParams){ D_FF, NB_D, 1, 0 };
    *(QLinParams *)bp_ldn.mapped  = (QLinParams){ D, NB_FF, 1, 0 };
    *(QLinParams *)bp_llm.mapped  = (QLinParams){ M.vocab, NB_D, 1, 0 };
    *(ElemParams *)bp_epd.mapped  = (ElemParams){ D };
    *(ElemParams *)bp_epf.mapped  = (ElemParams){ D_FF };

    /* Allocate descriptor pool for all 30 layers + shared ops (~400 sets, ~2200 bindings) */
    VkDescriptorPoolSize dps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 3000 };
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = 512, .poolSizeCount = 1, .pPoolSizes = &dps
    };
    VkDescriptorPool dpool;
    VK_CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));

    /* Shared layer-independent descriptor sets */
    VkDescriptorSet ds_qx1  = alloc_ds(dev, dpool, &p_qnt,  (Slice[]){ s_full(&b_x1), s_full(&b_qsc), s_full(&b_qqs), s_full(&bp_qd) });
    VkDescriptorSet ds_qatt = alloc_ds(dev, dpool, &p_qnt,  (Slice[]){ s_full(&b_attn), s_full(&b_qsc), s_full(&b_qqs), s_full(&bp_qd) });
    VkDescriptorSet ds_qff  = alloc_ds(dev, dpool, &p_qnt,  (Slice[]){ s_full(&b_ffn), s_full(&b_qsc), s_full(&b_qqs), s_full(&bp_qff) });
    VkDescriptorSet ds_add1 = alloc_ds(dev, dpool, &p_add,  (Slice[]){ s_full(&b_h), s_full(&b_o), s_full(&b_hmid), s_full(&bp_epd) });
    VkDescriptorSet ds_swig = alloc_ds(dev, dpool, &p_swig, (Slice[]){ s_full(&b_gate), s_full(&b_up), s_full(&b_ffn), s_full(&bp_epf) });
    VkDescriptorSet ds_add2 = alloc_ds(dev, dpool, &p_add,  (Slice[]){ s_full(&b_hmid), s_full(&b_o), s_full(&b_h), s_full(&bp_epd) });
    VkDescriptorSet ds_rmso = alloc_ds(dev, dpool, &p_rms,  (Slice[]){ s_full(&b_h), s_sub(&b_norm, out_norm_off, D * 4u), s_full(&b_x1), s_full(&bp_rms) });
    VkDescriptorSet ds_wlm  = alloc_ds(dev, dpool, &p_lin,  (Slice[]){
        s_sub(&b_wsc, wlm.sc_off, wlm.sc_sz), s_sub(&b_wqs, wlm.qs_off, wlm.qs_sz),
        s_full(&b_qsc), s_full(&b_qqs), s_full(&b_log), s_full(&bp_llm)
    });

    /* Record TWO reusable command buffers:
     *   cmd_layers: 30 Transformer layers only (for prompt tokens 0..39)
     *   cmd_full:   30 Transformer layers + output_norm + tied 49,152-vocab LM head! */
    VkCommandPoolCreateInfo cplci = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = qfam
    };
    VkCommandPool cpool;
    VK_CHECK(vkCreateCommandPool(dev, &cplci, NULL, &cpool));
    VkCommandBuffer cmds[2];
    VkCommandBufferAllocateInfo cbai = {
        .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 2
    };
    VK_CHECK(vkAllocateCommandBuffers(dev, &cbai, cmds));

    /* Per-layer descriptor sets */
    VkDescriptorSet *ds_rms1 = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_rms2 = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wq   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wk   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wv   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_rope = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_att  = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wo   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wg   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wu   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));
    VkDescriptorSet *ds_wd   = (VkDescriptorSet *)malloc(NL * sizeof(VkDescriptorSet));

    for (uint32_t l = 0; l < NL; l++) {
        Slice kl = s_sub(&b_Kc, (VkDeviceSize)l * kv_layer_stride, kv_layer_bytes);
        Slice vl = s_sub(&b_Vc, (VkDeviceSize)l * kv_layer_stride, kv_layer_bytes);
        ds_rms1[l] = alloc_ds(dev, dpool, &p_rms, (Slice[]){ s_full(&b_h),    s_sub(&b_norm, loff[l].attn_norm_off, D * 4u), s_full(&b_x1), s_full(&bp_rms) });
        ds_rms2[l] = alloc_ds(dev, dpool, &p_rms, (Slice[]){ s_full(&b_hmid), s_sub(&b_norm, loff[l].ffn_norm_off,  D * 4u), s_full(&b_x1), s_full(&bp_rms) });
        ds_wq[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wq.sc_off, loff[l].wq.sc_sz), s_sub(&b_wqs, loff[l].wq.qs_off, loff[l].wq.qs_sz), s_full(&b_qsc), s_full(&b_qqs), s_full(&b_q), s_full(&bp_lq) });
        ds_wk[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wk.sc_off, loff[l].wk.sc_sz), s_sub(&b_wqs, loff[l].wk.qs_off, loff[l].wk.qs_sz), s_full(&b_qsc), s_full(&b_qqs), s_full(&b_k), s_full(&bp_lkv) });
        ds_wv[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wv.sc_off, loff[l].wv.sc_sz), s_sub(&b_wqs, loff[l].wv.qs_off, loff[l].wv.qs_sz), s_full(&b_qsc), s_full(&b_qqs), s_full(&b_v), s_full(&bp_lkv) });
        ds_rope[l] = alloc_ds(dev, dpool, &p_rope,(Slice[]){ s_full(&b_q), s_full(&b_k), s_full(&b_v), kl, vl, s_full(&bp_rope) });
        ds_att[l]  = alloc_ds(dev, dpool, &p_attn,(Slice[]){ s_full(&b_q), kl, vl, s_full(&b_attn), s_full(&bp_att) });
        ds_wo[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wo.sc_off, loff[l].wo.sc_sz), s_sub(&b_wqs, loff[l].wo.qs_off, loff[l].wo.qs_sz), s_full(&b_qsc), s_full(&b_qqs), s_full(&b_o), s_full(&bp_lq) });
        ds_wg[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wgate.sc_off, loff[l].wgate.sc_sz), s_sub(&b_wqs, loff[l].wgate.qs_off, loff[l].wgate.qs_sz), s_full(&b_qsc), s_full(&b_qqs), s_full(&b_gate), s_full(&bp_lff) });
        ds_wu[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wup.sc_off,   loff[l].wup.sc_sz),   s_sub(&b_wqs, loff[l].wup.qs_off,   loff[l].wup.qs_sz),   s_full(&b_qsc), s_full(&b_qqs), s_full(&b_up),   s_full(&bp_lff) });
        ds_wd[l]   = alloc_ds(dev, dpool, &p_lin, (Slice[]){ s_sub(&b_wsc, loff[l].wdown.sc_off, loff[l].wdown.sc_sz), s_sub(&b_wqs, loff[l].wdown.qs_off, loff[l].wdown.qs_sz), s_full(&b_qsc), s_full(&b_qqs), s_full(&b_o),    s_full(&bp_ldn) });
    }

    for (int ci = 0; ci < 2; ci++) {
        VkCommandBufferBeginInfo cbbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
        VK_CHECK(vkBeginCommandBuffer(cmds[ci], &cbbi));
        for (uint32_t l = 0; l < NL; l++) {
            cmd_dispatch(cmds[ci], &p_rms,  ds_rms1[l], 1);
            cmd_dispatch(cmds[ci], &p_qnt,  ds_qx1,     (NB_D + 31u) / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wq[l],   D / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wk[l],   KV_DIM / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wv[l],   KV_DIM / 32u);
            cmd_dispatch(cmds[ci], &p_rope, ds_rope[l], M.n_heads);
            cmd_dispatch(cmds[ci], &p_attn, ds_att[l],  M.n_heads);
            cmd_dispatch(cmds[ci], &p_qnt,  ds_qatt,    (NB_D + 31u) / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wo[l],   D / 32u);
            cmd_dispatch(cmds[ci], &p_add,  ds_add1,    D / 64u);
            cmd_dispatch(cmds[ci], &p_rms,  ds_rms2[l], 1);
            cmd_dispatch(cmds[ci], &p_qnt,  ds_qx1,     (NB_D + 31u) / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wg[l],   D_FF / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wu[l],   D_FF / 32u);
            cmd_dispatch(cmds[ci], &p_swig, ds_swig,    D_FF / 64u);
            cmd_dispatch(cmds[ci], &p_qnt,  ds_qff,     (NB_FF + 31u) / 32u);
            cmd_dispatch(cmds[ci], &p_lin,  ds_wd[l],   D / 32u);
            cmd_dispatch(cmds[ci], &p_add,  ds_add2,    D / 64u);
        }
        if (ci == 1) {
            cmd_dispatch(cmds[ci], &p_rms, ds_rmso, 1);
            cmd_dispatch(cmds[ci], &p_qnt, ds_qx1,  (NB_D + 31u) / 32u);
            cmd_dispatch(cmds[ci], &p_lin, ds_wlm,  M.vocab / 32u);
        }
        VK_CHECK(asif_end_storage_commands(cmds[ci], VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));
    }

    const uint32_t nh_pack = M.n_heads | (M.n_heads_kv << 16);
    uint32_t gen[128];
    float *scores = trace ? smol_trace_start(N_GEN, M.vocab) : NULL;

    /* 1. Prompt prefill (41 tokens) */
    uint32_t next_tok = 0;
    for (uint32_t p = 0; p < N_PROMPT; p++) {
        asif_smol_embed_token(&M, prompt[p], (float *)b_h.mapped);
        *(RopeKvParams *)bp_rope.mapped    = (RopeKvParams){ nh_pack, MAX_T, p, M.rope_neg_step_bits };
        *(CausalAttnParams *)bp_att.mapped = (CausalAttnParams){ M.n_heads, MAX_T, p + 1u, M.n_heads_kv };
        int ci = (p == N_PROMPT - 1u) ? 1 : 0;
        step_buffers(&M, &b_Kc, &b_Vc, kv_layer_stride, MAX_T, p, ci ? &b_log : NULL, 0);
        VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmds[ci] };
        VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        VK_CHECK(vkQueueWaitIdle(queue));
        step_buffers(&M, &b_Kc, &b_Vc, kv_layer_stride, MAX_T, p, ci ? &b_log : NULL, 1);
        if (ci == 1) next_tok = asif_greedy_argmax((const float *)b_log.mapped, M.vocab);
    }

    /* 2. Autoregressive decode (24 tokens) */
    gen[0] = next_tok;
    if (scores) memcpy(scores, b_log.mapped, M.vocab * sizeof(float));
    for (uint32_t g = 1; g < N_GEN; g++) {
        uint32_t p = N_PROMPT + g - 1u;
        step_buffers(&M, &b_Kc, &b_Vc, kv_layer_stride, MAX_T, p, &b_log, 0);
        asif_smol_embed_token(&M, gen[g - 1u], (float *)b_h.mapped);
        *(RopeKvParams *)bp_rope.mapped    = (RopeKvParams){ nh_pack, MAX_T, p, M.rope_neg_step_bits };
        *(CausalAttnParams *)bp_att.mapped = (CausalAttnParams){ M.n_heads, MAX_T, p + 1u, M.n_heads_kv };
        VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmds[1] };
        VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        VK_CHECK(vkQueueWaitIdle(queue));
        step_buffers(&M, &b_Kc, &b_Vc, kv_layer_stride, MAX_T, p, &b_log, 1);
        gen[g] = asif_greedy_argmax((const float *)b_log.mapped, M.vocab);
        if (scores) memcpy(scores + (size_t)g*M.vocab, b_log.mapped, M.vocab * sizeof(float));
    }

    /* Hash full packed 30-layer KV caches (unpadded, matching CPU layout exactly) */
    if (trace) smol_trace_save(trace, gen, scores, N_GEN, M.vocab,
                               b_Kc.mapped, b_Vc.mapped, NL,
                               kv_layer_bytes, kv_layer_stride);
    size_t kv_layer_elems = (size_t)M.n_heads_kv * MAX_T * 64u;
    uint64_t hk = 14695981039346656037ULL, hv = 14695981039346656037ULL;
    for (uint32_t l = 0; l < NL; l++) {
        const float *kl = (const float *)((const uint8_t *)b_Kc.mapped + (VkDeviceSize)l * kv_layer_stride);
        const float *vl = (const float *)((const uint8_t *)b_Vc.mapped + (VkDeviceSize)l * kv_layer_stride);
        for (size_t i = 0; i < kv_layer_elems; i++) {
            hk ^= (uint64_t)asif_f32_to_u32(kl[i]); hk *= 1099511628211ULL;
            hv ^= (uint64_t)asif_f32_to_u32(vl[i]); hv *= 1099511628211ULL;
        }
    }
    uint64_t h_tok    = fnv1a_u32(gen, N_GEN);
    uint64_t h_logits = fnv1a_f32((const float *)b_log.mapped, M.vocab);

    printf("Vulkan 30-Layer SmolLM2-135M [%s]:\n", props.deviceName);
    printf("  decoded English: \"");
    for (uint32_t i = 0; i < N_GEN; i++) asif_print_gpt2_piece(M.vocab_tokens[gen[i]]);
    printf("\"\n");
    printf("  hashes: tok=%016llx logits=%016llx K30=%016llx V30=%016llx\n",
           (unsigned long long)h_tok, (unsigned long long)h_logits,
           (unsigned long long)hk, (unsigned long long)hv);

    int fail = !custom && (h_tok != kZen5TokH || h_logits != kZen5LogitsH || hk != kZen5K30H || hv != kZen5V30H);
    if (custom) {
        printf("custom prompt, compare trace separately\n");
    } else if (fail) {
        fprintf(stderr, "Vulkan hash mismatch\n");
        fprintf(stderr, "  expected: tok=%016llx logits=%016llx K30=%016llx V30=%016llx\n",
                (unsigned long long)kZen5TokH, (unsigned long long)kZen5LogitsH,
                (unsigned long long)kZen5K30H, (unsigned long long)kZen5V30H);
    } else {
        printf("PASS: Vulkan 30-Layer SmolLM2-135M [%s] matched four reference hashes\n",
               props.deviceName);
    }

    free(ds_rms1); free(ds_rms2); free(ds_wq); free(ds_wk); free(ds_wv);
    free(ds_rope); free(ds_att); free(ds_wo); free(ds_wg); free(ds_wu); free(ds_wd);
    free(loff);
    vkDestroyCommandPool(dev, cpool, NULL);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &p_rms); free_pipe(dev, &p_qnt); free_pipe(dev, &p_lin);
    free_pipe(dev, &p_rope); free_pipe(dev, &p_attn); free_pipe(dev, &p_add); free_pipe(dev, &p_swig);
    Buf *all_b[] = { &b_wsc, &b_wqs, &b_norm, &b_Kc, &b_Vc, &b_h, &b_x1, &b_q, &b_k, &b_v,
                     &b_attn, &b_o, &b_hmid, &b_gate, &b_up, &b_ffn, &b_log, &b_qsc, &b_qqs,
                     &bp_rms, &bp_qd, &bp_qff, &bp_lq, &bp_lkv, &bp_lff, &bp_ldn, &bp_llm,
                     &bp_rope, &bp_att, &bp_epd, &bp_epf };
    for (size_t i = 0; i < sizeof(all_b) / sizeof(all_b[0]); i++) free_buf(dev, all_b[i]);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    asif_smol_free(&M);
    return fail ? 1 : 0;
}
