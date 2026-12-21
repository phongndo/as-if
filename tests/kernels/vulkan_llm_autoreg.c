/* Sequential Vulkan decode. Check each submitted position against an
 * independent scalar execution of this synthetic layer. The host supplies
 * embeddings and selects the next token from the mapped GPU logits. */
#include "../../kernels/x86_64/llm_transformer.h"
#include "vulkan_llm.h"
#include "vulkan_llm_check.h"

#define VK_CHECK(x) do { VkResult _r = (x); if (_r != VK_SUCCESS) { \
    fprintf(stderr, "Vulkan error %d at %s:%d\n", (int)_r, __FILE__, __LINE__); exit(1); \
} } while (0)

enum { D = 512, N_HEADS = 8, MAX_T = 32, STEPS = 32, D_FF = 1024, VOCAB = 256 };
enum { NB_D = D / 32, NB_FF = D_FF / 32, CACHE = N_HEADS * MAX_T * 64 };
_Static_assert(D == N_HEADS * 64 && STEPS == MAX_T, "expected 64-wide heads and a full final cache");

typedef struct {
    float emb[VOCAB * D], n1[D], n2[D];
    AsIfQ4Block q[D * NB_D], k[D * NB_D], v[D * NB_D], o[D * NB_D];
    AsIfQ4Block gate[D_FF * NB_D], up[D_FF * NB_D], down[D * NB_FF], lm[VOCAB * NB_D];
} Model;

typedef struct {
    float k[CACHE], v[CACHE], hidden[STEPS * D], logits[STEPS * VOCAB];
    uint32_t tokens[STEPS];
} Reference;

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

static void gen_q4(AsIfQ4Block *w, size_t count, uint32_t seed) {
    for (size_t i = 0; i < count; i++) {
        uint32_t s = hash32((uint32_t)(i * 2246822519u + seed));
        w[i].scale = 0.002f + ((float)(s & 0xFFFFu) / 65536.0f) * 0.012f;
        for (size_t j = 0; j < 16; j++)
            w[i].qs[j] = (uint8_t)hash32((uint32_t)(i * 37u + j + seed * 17u));
    }
}

static void generate(Model *m) {
    gen_f32(m->emb, VOCAB * D, 0xA00Au, -1.8f, 1.8f);
    gen_f32(m->n1, D, 0x101u, 0.7f, 1.4f);
    gen_f32(m->n2, D, 0x202u, 0.7f, 1.4f);
    gen_q4(m->q,    D * NB_D,     0x1001u);
    gen_q4(m->k,    D * NB_D,     0x1551u);
    gen_q4(m->v,    D * NB_D,     0x1AA1u);
    gen_q4(m->o,    D * NB_D,     0x2002u);
    gen_q4(m->gate, D_FF * NB_D,  0x3003u);
    gen_q4(m->up,   D_FF * NB_D,  0x4004u);
    gen_q4(m->down, D * NB_FF,    0x5005u);
    gen_q4(m->lm,   VOCAB * NB_D, 0x6006u);
}

static void project(const AsIfQ4Block *w, const AsIfQ8Block *x, float *out,
                    size_t rows, size_t blocks) {
    for (size_t r = 0; r < rows; r++)
        out[r] = as_if_q4_q8_dot_scalar(w + r * blocks, x, blocks);
}

/* Same operation order as llm_autoreg.c with portable RMSNorm and Q4 dots.
 * Generate the whole trajectory before dispatch, never feeding GPU choices
 * or caches back into the reference. Each cache slot is appended once. */
static void reference_step(const Model *m, Reference *ref, uint32_t pos, uint32_t tok) {
    const float *in = m->emb + tok * D;
    float *hidden = ref->hidden + pos * D, *logits = ref->logits + pos * VOCAB;
    float x[D], q[D], k[D], v[D], attn[D], o[D], mid[D], down[D];
    float gate[D_FF], up[D_FF], ffn[D_FF];
    AsIfQ8Block qd[NB_D], qff[NB_FF];

    as_if_rmsnorm32_scalar_row(x, in, m->n1, D, 1e-5f);
    asif_e8m0_quantize_q8(x, qd, NB_D);
    project(m->q, qd, q, D, NB_D);
    project(m->k, qd, k, D, NB_D);
    project(m->v, qd, v, D, NB_D);
    asif_rope_apply(q, N_HEADS, pos);
    asif_rope_apply(k, N_HEADS, pos);
    for (size_t h = 0; h < N_HEADS; h++) {
        size_t offset = (h * MAX_T + pos) * 64;
        memcpy(ref->k + offset, k + h * 64, 64 * sizeof(float));
        memcpy(ref->v + offset, v + h * 64, 64 * sizeof(float));
    }
    asif_mha_pow2_causal(q, ref->k, ref->v, attn, N_HEADS, MAX_T, pos + 1);
    asif_e8m0_quantize_q8(attn, qd, NB_D);
    project(m->o, qd, o, D, NB_D);
    asif_vec_add_f32(in, o, mid, D);

    as_if_rmsnorm32_scalar_row(x, mid, m->n2, D, 1e-5f);
    asif_e8m0_quantize_q8(x, qd, NB_D);
    project(m->gate, qd, gate, D_FF, NB_D);
    project(m->up, qd, up, D_FF, NB_D);
    asif_swiglu_f32(gate, up, ffn, D_FF);
    asif_e8m0_quantize_q8(ffn, qff, NB_FF);
    project(m->down, qff, down, D, NB_FF);
    asif_vec_add_f32(mid, down, hidden, D);

    asif_e8m0_quantize_q8(hidden, qd, NB_D);
    project(m->lm, qd, logits, VOCAB, NB_D);
    ref->tokens[pos] = asif_greedy_argmax(logits, VOCAB);
}

static void make_reference(const Model *m, Reference *ref) {
    uint32_t tok = 42;
    uint64_t th = 14695981039346656037ULL;
    for (uint32_t pos = 0; pos < STEPS; pos++) {
        reference_step(m, ref, pos, tok);
        tok = ref->tokens[pos];
        th ^= tok;
        th *= 1099511628211ULL;
    }
    /* Pin the four historical final digests and both full response arrays.
     * Device checks below use the corresponding reference words directly. */
    uint64_t kh = fnv1a_word32(ref->k, CACHE);
    uint64_t vh = fnv1a_word32(ref->v, CACHE);
    uint64_t hh = fnv1a_word32(ref->hidden + (STEPS - 1) * D, D);
    uint64_t all_h = fnv1a_word32(ref->hidden, STEPS * D);
    uint64_t all_log = fnv1a_word32(ref->logits, STEPS * VOCAB);
    printf("autoreg reference tok=%016" PRIx64 " K=%016" PRIx64 " V=%016" PRIx64
           " final_h=%016" PRIx64 " all_h=%016" PRIx64 " logits=%016" PRIx64 "\n",
           th, kh, vh, hh, all_h, all_log);
    if (th != 0x4050217ca0ebf835ULL || kh != 0x6e41335a2ea4611cULL ||
        vh != 0x868c1ccd8f8dcd32ULL || hh != 0x76f5bb48cd7f2dddULL ||
        all_h != 0xdb301a779b82ad1fULL || all_log != 0x2f359511624b983bULL) {
        fprintf(stderr, "FAIL autoreg host fixture changed\n");
        exit(1);
    }
}

static void check_cache(const char *name, size_t live, const float *got, const float *ref) {
    for (size_t h = 0; h < N_HEADS; h++) {
        char label[48];
        snprintf(label, sizeof(label), "autoreg %s head=%zu", name, h);
        size_t offset = h * MAX_T * 64;
        check_llm_rows(label, live, live, MAX_T, 64, got + offset, ref + offset);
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
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = nbinds, .pBindings = binds
    };
    VK_CHECK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &p.dsl));
    VkPipelineLayoutCreateInfo plci = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1, .pSetLayouts = &p.dsl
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

static void cmd_dispatch(VkCommandBuffer cmd, const Pipe *p, VkDescriptorSet ds, uint32_t gx) {
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pipe);
    vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pl, 0, 1, &ds, 0, NULL);
    vkCmdDispatch(cmd, gx, 1, 1);
    cmd_barrier(cmd);
}

typedef struct { uint32_t n_blocks, batch; float inv_d, eps; } RmsParams;
typedef struct { uint32_t total_blocks; } QuantParams;
typedef struct { uint32_t M, NB, batch, pad; } QLinParams;
typedef struct { uint32_t n_heads, max_t, pos, pad; } RopeKvParams;
typedef struct { uint32_t n_heads, max_t, cur_len, pad; } CausalAttnParams;
typedef struct { uint32_t n; } ElemParams;

typedef struct { Buf sc, qs; } Q4Buf;
static Q4Buf make_q4_buf(VkDevice dev, VkPhysicalDevice pd, const AsIfQ4Block *w, size_t count) {
    Q4Buf b;
    b.sc = make_buf(dev, pd, count * 4);
    b.qs = make_buf(dev, pd, count * 16);
    for (size_t i = 0; i < count; i++) {
        ((float *)b.sc.mapped)[i] = w[i].scale;
        memcpy((uint8_t *)b.qs.mapped + i * 16, w[i].qs, 16);
    }
    return b;
}

int main(int argc, char **argv) {
    int software = argc == 2 && strcmp(argv[1], "--software") == 0;
    if (argc != 1 && !software) {
        fprintf(stderr, "Usage: %s [--software]\n", argv[0]);
        return 2;
    }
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
        .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci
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
    Pipe p_add  = make_pipe(dev, ASIF_LLM_SPV("vec_add"),    4);
    Pipe p_swig = make_pipe(dev, ASIF_LLM_SPV("swiglu"),     4);

    static Model m;
    static Reference ref;
    generate(&m);
    make_reference(&m, &ref);

    Buf b_n1 = make_buf(dev, pd, D * 4), b_n2 = make_buf(dev, pd, D * 4);
    memcpy(b_n1.mapped, m.n1, sizeof(m.n1));
    memcpy(b_n2.mapped, m.n2, sizeof(m.n2));
    Q4Buf W_q    = make_q4_buf(dev, pd, m.q,    D * NB_D);
    Q4Buf W_k    = make_q4_buf(dev, pd, m.k,    D * NB_D);
    Q4Buf W_v    = make_q4_buf(dev, pd, m.v,    D * NB_D);
    Q4Buf W_o    = make_q4_buf(dev, pd, m.o,    D * NB_D);
    Q4Buf W_gate = make_q4_buf(dev, pd, m.gate, D_FF * NB_D);
    Q4Buf W_up   = make_q4_buf(dev, pd, m.up,   D_FF * NB_D);
    Q4Buf W_down = make_q4_buf(dev, pd, m.down, D * NB_FF);
    Q4Buf W_lm   = make_q4_buf(dev, pd, m.lm,   VOCAB * NB_D);

    /* Only the current position may be appended. Leave the previous prefix
     * live across submissions and require the suffix to retain its sentinel. */
    Buf b_Kc = make_buf(dev, pd, CACHE * 4);
    Buf b_Vc = make_buf(dev, pd, CACHE * 4);
    memset(b_Kc.mapped, 0xff, b_Kc.size);
    memset(b_Vc.mapped, 0xff, b_Vc.size);

    Buf b_hin  = make_buf(dev, pd, D * 4);
    Buf b_x1   = make_buf(dev, pd, D * 4);
    Buf b_q    = make_buf(dev, pd, D * 4);
    Buf b_k    = make_buf(dev, pd, D * 4);
    Buf b_v    = make_buf(dev, pd, D * 4);
    Buf b_attn = make_buf(dev, pd, D * 4);
    Buf b_o    = make_buf(dev, pd, D * 4);
    Buf b_hmid = make_buf(dev, pd, D * 4);
    Buf b_x2   = make_buf(dev, pd, D * 4);
    Buf b_gate = make_buf(dev, pd, D_FF * 4);
    Buf b_up   = make_buf(dev, pd, D_FF * 4);
    Buf b_ffn  = make_buf(dev, pd, D_FF * 4);
    Buf b_down = make_buf(dev, pd, D * 4);
    Buf b_hout = make_buf(dev, pd, D * 4);
    Buf b_log  = make_buf(dev, pd, VOCAB * 4);
    Buf b_qsc  = make_buf(dev, pd, NB_FF * 4);
    Buf b_qqs  = make_buf(dev, pd, D_FF);

    Buf bp_rms  = make_buf(dev, pd, sizeof(RmsParams));
    Buf bp_qd   = make_buf(dev, pd, sizeof(QuantParams));
    Buf bp_qff  = make_buf(dev, pd, sizeof(QuantParams));
    Buf bp_lq   = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_lff  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_ldn  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_llm  = make_buf(dev, pd, sizeof(QLinParams));
    Buf bp_rope = make_buf(dev, pd, sizeof(RopeKvParams));
    Buf bp_att  = make_buf(dev, pd, sizeof(CausalAttnParams));
    Buf bp_epd  = make_buf(dev, pd, sizeof(ElemParams));
    Buf bp_epf  = make_buf(dev, pd, sizeof(ElemParams));

    *(RmsParams *)bp_rms.mapped   = (RmsParams){ NB_D, 1, 1.0f / (float)D, 1e-5f };
    *(QuantParams *)bp_qd.mapped  = (QuantParams){ NB_D };
    *(QuantParams *)bp_qff.mapped = (QuantParams){ NB_FF };
    *(QLinParams *)bp_lq.mapped   = (QLinParams){ D, NB_D, 1, 0 };
    *(QLinParams *)bp_lff.mapped  = (QLinParams){ D_FF, NB_D, 1, 0 };
    *(QLinParams *)bp_ldn.mapped  = (QLinParams){ D, NB_FF, 1, 0 };
    *(QLinParams *)bp_llm.mapped  = (QLinParams){ VOCAB, NB_D, 1, 0 };
    *(ElemParams *)bp_epd.mapped  = (ElemParams){ D };
    *(ElemParams *)bp_epf.mapped  = (ElemParams){ D_FF };

    VkDescriptorPoolSize dps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 160 };
    VkDescriptorPoolCreateInfo dpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 32, .poolSizeCount = 1, .pPoolSizes = &dps
    };
    VkDescriptorPool dpool;
    VK_CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));

    VkDescriptorSet ds_rms1 = alloc_ds(dev, dpool, &p_rms,  (Buf *[]){ &b_hin, &b_n1, &b_x1, &bp_rms });
    VkDescriptorSet ds_q1   = alloc_ds(dev, dpool, &p_qnt,  (Buf *[]){ &b_x1, &b_qsc, &b_qqs, &bp_qd });
    VkDescriptorSet ds_wq   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_q.sc, &W_q.qs, &b_qsc, &b_qqs, &b_q, &bp_lq });
    VkDescriptorSet ds_wk   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_k.sc, &W_k.qs, &b_qsc, &b_qqs, &b_k, &bp_lq });
    VkDescriptorSet ds_wv   = alloc_ds(dev, dpool, &p_lin,  (Buf *[]){ &W_v.sc, &W_v.qs, &b_qsc, &b_qqs, &b_v, &bp_lq });
    VkDescriptorSet ds_rope = alloc_ds(dev, dpool, &p_rope, (Buf *[]){ &b_q, &b_k, &b_v, &b_Kc, &b_Vc, &bp_rope });
    VkDescriptorSet ds_att  = alloc_ds(dev, dpool, &p_attn, (Buf *[]){ &b_q, &b_Kc, &b_Vc, &b_attn, &bp_att });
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

    /* Reuse one command buffer for all positions. */
    VkCommandBufferBeginInfo cbbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
    VK_CHECK(vkBeginCommandBuffer(cmd, &cbbi));
    cmd_dispatch(cmd, &p_rms,  ds_rms1, 1);
    cmd_dispatch(cmd, &p_qnt,  ds_q1,   1);
    cmd_dispatch(cmd, &p_lin,  ds_wq,   D / 32);
    cmd_dispatch(cmd, &p_lin,  ds_wk,   D / 32);
    cmd_dispatch(cmd, &p_lin,  ds_wv,   D / 32);
    cmd_dispatch(cmd, &p_rope, ds_rope, N_HEADS);
    cmd_dispatch(cmd, &p_attn, ds_att,  N_HEADS);
    cmd_dispatch(cmd, &p_qnt,  ds_qatt, 1);
    cmd_dispatch(cmd, &p_lin,  ds_wo,   D / 32);
    cmd_dispatch(cmd, &p_add,  ds_add1, D / 64);
    cmd_dispatch(cmd, &p_rms,  ds_rms2, 1);
    cmd_dispatch(cmd, &p_qnt,  ds_q2,   1);
    cmd_dispatch(cmd, &p_lin,  ds_wg,   D_FF / 32);
    cmd_dispatch(cmd, &p_lin,  ds_wu,   D_FF / 32);
    cmd_dispatch(cmd, &p_swig, ds_swig, D_FF / 64);
    cmd_dispatch(cmd, &p_qnt,  ds_qff,  1);
    cmd_dispatch(cmd, &p_lin,  ds_wd,   D / 32);
    cmd_dispatch(cmd, &p_add,  ds_add2, D / 64);
    cmd_dispatch(cmd, &p_qnt,  ds_qo,   1);
    cmd_dispatch(cmd, &p_lin,  ds_wlm,  VOCAB / 32);
    VK_CHECK(asif_end_storage_commands(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT));

    VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmd };
    Buf *scratch[] = { &b_x1, &b_q, &b_k, &b_v, &b_attn, &b_o, &b_hmid, &b_x2,
                       &b_gate, &b_up, &b_ffn, &b_down, &b_qsc, &b_qqs };
    uint32_t tok = 42, checked = 0;
    for (uint32_t pos = 0; pos < STEPS; pos++) {
        memcpy(b_hin.mapped, m.emb + tok * D, D * sizeof(float));
        *(RopeKvParams *)bp_rope.mapped    = (RopeKvParams){ N_HEADS, MAX_T, pos, 0 };
        *(CausalAttnParams *)bp_att.mapped = (CausalAttnParams){ N_HEADS, MAX_T, pos + 1u, 0 };
        for (size_t i = 0; i < sizeof(scratch) / sizeof(scratch[0]); i++)
            memset(scratch[i]->mapped, 0, scratch[i]->size);
        memset(b_hout.mapped, 0xff, b_hout.size);
        memset(b_log.mapped, 0xff, b_log.size);
        VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));
        VK_CHECK(vkQueueWaitIdle(queue));

        check_llm_rows("autoreg hidden", 1, pos + 1, 1, D, b_hout.mapped, ref.hidden + pos * D);
        check_llm_rows("autoreg logits", 1, pos + 1, 1, VOCAB, b_log.mapped, ref.logits + pos * VOCAB);
        check_cache("K", pos + 1, b_Kc.mapped, ref.k);
        check_cache("V", pos + 1, b_Vc.mapped, ref.v);
        tok = greedy_argmax(b_log.mapped, VOCAB);
        if (tok != ref.tokens[pos]) {
            fprintf(stderr, "FAIL autoreg token submit=%u got=%u expected=%u\n",
                    pos + 1, tok, ref.tokens[pos]);
            return 1;
        }
        checked++;
    }
    if (checked != STEPS) {
        fprintf(stderr, "FAIL autoreg checked %u of %u steps\n", checked, STEPS);
        return 1;
    }
    printf("PASS Vulkan autoreg [%s] steps=%u hidden=%u logits=%u tokens=%u"
           " cache_words_per_step=%u vs scalar reference\n",
           props.deviceName, checked, checked * D, checked * VOCAB, checked, 2 * CACHE);

    vkDestroyCommandPool(dev, cpool, NULL);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    free_pipe(dev, &p_rms); free_pipe(dev, &p_qnt); free_pipe(dev, &p_lin);
    free_pipe(dev, &p_rope); free_pipe(dev, &p_attn); free_pipe(dev, &p_add); free_pipe(dev, &p_swig);
    Buf *all_b[] = { &b_n1, &b_n2, &W_q.sc, &W_q.qs, &W_k.sc, &W_k.qs, &W_v.sc, &W_v.qs,
                     &W_o.sc, &W_o.qs, &W_gate.sc, &W_gate.qs, &W_up.sc, &W_up.qs,
                     &W_down.sc, &W_down.qs, &W_lm.sc, &W_lm.qs, &b_Kc, &b_Vc,
                     &b_hin, &b_x1, &b_q, &b_k, &b_v, &b_attn, &b_o, &b_hmid, &b_x2,
                     &b_gate, &b_up, &b_ffn, &b_down, &b_hout, &b_log, &b_qsc, &b_qqs,
                     &bp_rms, &bp_qd, &bp_qff, &bp_lq, &bp_lff, &bp_ldn, &bp_llm,
                     &bp_rope, &bp_att, &bp_epd, &bp_epf };
    for (size_t i = 0; i < sizeof(all_b) / sizeof(all_b[0]); i++) free_buf(dev, all_b[i]);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return 0;
}
