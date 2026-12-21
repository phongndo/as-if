#ifndef ASIF_VULKAN_LLM_CHECK_H
#define ASIF_VULKAN_LLM_CHECK_H

#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(float) == sizeof(uint32_t) && FLT_RADIX == 2 &&
               FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128, "binary32 floats required");

static inline uint32_t llm_word(const float *p) {
    uint32_t u;
    memcpy(&u, p, sizeof(u));
    return u;
}

/* FNV over words for the quantdot and transformer fixtures. The historical
 * softmax digest instead visits each byte and uses a different offset. */
static inline uint64_t fnv1a_word32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= llm_word(a + i);
        h *= 1099511628211ULL;
    }
    return h;
}

/* These fixtures have finite binary32 references. Fill the entire output
 * allocation with 0xff before each submit. Active words must be overwritten
 * and the unused suffix of a smaller batch must remain untouched. */
static inline void check_llm_rows(const char *name, size_t batch, size_t submit,
                                  size_t capacity, size_t width,
                                  const float *actual, const float *reference) {
    for (size_t i = 0; i < capacity * width; i++) {
        int active = i < batch * width;
        uint32_t got = llm_word(actual + i);
        uint32_t want = active ? llm_word(reference + i) : UINT32_MAX;
        const char *why;
        if (active && (want & 0x7f800000u) == 0x7f800000u)
            why = "nonfinite reference";
        else if (got == want)
            continue;
        else if (!active)
            why = "inactive write";
        else
            why = got == UINT32_MAX ? "output sentinel" : "word mismatch";
        fprintf(stderr, "FAIL %s B=%zu submit=%zu row=%zu col=%zu %s"
                        " got=%08" PRIx32 " expected=%08" PRIx32 "\n",
                name, batch, submit, i / width, i % width, why, got, want);
        exit(1);
    }
}
#endif
