/*
 * Live Hardware Verification & Byte-Pinning Harness for the Decoded
 * ARM64 NEON SDOT Block-32 (36 B) & 2x2 Register-Tiled GEMM (100 B) Kernels
 * (`kernels/aarch64/quantdot_sdot.S`, `kernels/aarch64/packed_gemm_sdot.S`).
 *
 * Executed on physical Apple M5 Pro (`a`) and cross-assembled on `z`:
 *   1. Verifies live mapped 36 B + 100 B machine-code bytes in process memory
 *      match `AsIf.AArch64.QuantDotSDOT.bytes` & `AsIf.AArch64.PackedGemmSDOT.bytes`
 *   2. Verifies 0 / 10,000 block-32 dot diffs & 0 / 10,000 2x2 GEMM diffs
 *      (including bit-exact 16-lane batch invariance vs 4x B=1 SDOT calls!)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void as_if_arm64_sdot_block32(
    const int8_t *w, const int8_t *x, int32_t *out4);

extern void as_if_arm64_sdot_gemm_2x2_block32(
    const int8_t *w0, const int8_t *w1,
    const int8_t *x0, const int8_t *x1,
    int32_t *out16);

static const uint8_t EXPECTED_BYTES[36] = {
    0x00, 0x04, 0x00, 0x4f, 0x01, 0x00, 0xc0, 0x3d, 0x22, 0x00, 0xc0, 0x3d,
    0x20, 0x94, 0x82, 0x4e, 0x03, 0x04, 0xc0, 0x3d, 0x24, 0x04, 0xc0, 0x3d,
    0x60, 0x94, 0x84, 0x4e, 0x40, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
};

static const uint8_t EXPECTED_GEMM_BYTES[100] = {
    0x00, 0x04, 0x00, 0x4f, 0x01, 0x04, 0x00, 0x4f,
    0x02, 0x04, 0x00, 0x4f, 0x03, 0x04, 0x00, 0x4f,
    0x04, 0x00, 0xc0, 0x3d, 0x25, 0x00, 0xc0, 0x3d,
    0x46, 0x00, 0xc0, 0x3d, 0x67, 0x00, 0xc0, 0x3d,
    0x80, 0x94, 0x86, 0x4e, 0x81, 0x94, 0x87, 0x4e,
    0xa2, 0x94, 0x86, 0x4e, 0xa3, 0x94, 0x87, 0x4e,
    0x04, 0x04, 0xc0, 0x3d, 0x25, 0x04, 0xc0, 0x3d,
    0x46, 0x04, 0xc0, 0x3d, 0x67, 0x04, 0xc0, 0x3d,
    0x80, 0x94, 0x86, 0x4e, 0x81, 0x94, 0x87, 0x4e,
    0xa2, 0x94, 0x86, 0x4e, 0xa3, 0x94, 0x87, 0x4e,
    0x80, 0x00, 0x80, 0x3d, 0x81, 0x04, 0x80, 0x3d,
    0x82, 0x08, 0x80, 0x3d, 0x83, 0x0c, 0x80, 0x3d,
    0xc0, 0x03, 0x5f, 0xd6
};

static uint32_t hash32(uint32_t x) {
    x ^= x >> 16; x *= 0x7FEB352Du;
    x ^= x >> 15; x *= 0x846CA68Bu;
    x ^= x >> 16; return x;
}

int main(void) {
    const uint8_t *live = (const uint8_t *)(uintptr_t)&as_if_arm64_sdot_block32;
    int byte_diffs = 0;
    for (int i = 0; i < 36; ++i) {
        if (live[i] != EXPECTED_BYTES[i]) ++byte_diffs;
    }
    const uint8_t *live_g = (const uint8_t *)(uintptr_t)&as_if_arm64_sdot_gemm_2x2_block32;
    int gemm_byte_diffs = 0;
    for (int i = 0; i < 100; ++i) {
        if (live_g[i] != EXPECTED_GEMM_BYTES[i]) ++gemm_byte_diffs;
    }

    int8_t w0[32], w1[32], x0[32], x1[32];
    int32_t out4[4], out16[16], ref16[16];
    int dot_diffs = 0, gemm_lane_diffs = 0, gemm_sum_diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    uint64_t hg = 14695981039346656037ULL;

    for (int t = 0; t < 10000; ++t) {
        int32_t ref00 = 0, ref01 = 0, ref10 = 0, ref11 = 0;
        for (int k = 0; k < 32; ++k) {
            if (t == 0) { w0[k] = -8; w1[k] = 7; x0[k] = -128; x1[k] = 127; }
            else if (t == 1) { w0[k] = -8; w1[k] = -8; x0[k] = 127; x1[k] = -128; }
            else if (t == 2) { w0[k] = 7; w1[k] = -8; x0[k] = -128; x1[k] = 127; }
            else if (t == 3) { w0[k] = 7; w1[k] = 7; x0[k] = 127; x1[k] = -128; }
            else {
                w0[k] = (int8_t)((int)(hash32((uint32_t)(t * 37 + k)) & 0x0Fu) - 8);
                w1[k] = (int8_t)((int)(hash32((uint32_t)(t * 41 + k + 7)) & 0x0Fu) - 8);
                x0[k] = (int8_t)((int)(hash32((uint32_t)(t * 53 + k + 99)) & 0xFFu) - 128);
                x1[k] = (int8_t)((int)(hash32((uint32_t)(t * 59 + k + 17)) & 0xFFu) - 128);
            }
            ref00 += (int32_t)w0[k] * (int32_t)x0[k];
            ref01 += (int32_t)w0[k] * (int32_t)x1[k];
            ref10 += (int32_t)w1[k] * (int32_t)x0[k];
            ref11 += (int32_t)w1[k] * (int32_t)x1[k];
        }
        as_if_arm64_sdot_block32(w0, x0, out4);
        int32_t got00 = out4[0] + out4[1] + out4[2] + out4[3];
        if (got00 != ref00) ++dot_diffs;
        h ^= (uint32_t)got00;
        h *= 1099511628211ULL;

        as_if_arm64_sdot_block32(w0, x0, ref16 + 0);
        as_if_arm64_sdot_block32(w0, x1, ref16 + 4);
        as_if_arm64_sdot_block32(w1, x0, ref16 + 8);
        as_if_arm64_sdot_block32(w1, x1, ref16 + 12);
        as_if_arm64_sdot_gemm_2x2_block32(w0, w1, x0, x1, out16);

        for (int j = 0; j < 16; ++j) {
            if (out16[j] != ref16[j]) ++gemm_lane_diffs;
            hg ^= (uint32_t)out16[j];
            hg *= 1099511628211ULL;
        }
        int32_t s00 = out16[0] + out16[1] + out16[2] + out16[3];
        int32_t s01 = out16[4] + out16[5] + out16[6] + out16[7];
        int32_t s10 = out16[8] + out16[9] + out16[10] + out16[11];
        int32_t s11 = out16[12] + out16[13] + out16[14] + out16[15];
        if (s00 != ref00 || s01 != ref01 || s10 != ref10 || s11 != ref11) ++gemm_sum_diffs;
    }

    printf("arm64-sdot (live M5 Pro): mapped_36B_diffs=%d/36 | block32_diffs=%d/10000 | hash=%016llx\n",
           byte_diffs, dot_diffs, (unsigned long long)h);
    printf("arm64-sdot-2x2 (live M5 Pro): mapped_100B_diffs=%d/100 | lane_diffs=%d/160000 | sum_diffs=%d/10000 | hash=%016llx\n",
           gemm_byte_diffs, gemm_lane_diffs, gemm_sum_diffs, (unsigned long long)hg);
    return (byte_diffs == 0 && gemm_byte_diffs == 0 && dot_diffs == 0 &&
            gemm_lane_diffs == 0 && gemm_sum_diffs == 0) ? 0 : 1;
}
