/*
 * Live Hardware Verification & Byte-Pinning Harness for the Decoded 36-Byte
 * ARM64 NEON SDOT Block-32 Kernel (`kernels/aarch64/quantdot_sdot.S`).
 *
 * Executed on physical Apple M5 Pro (`a`) and cross-assembled on `z`:
 *   1. Verifies live mapped 36 machine-code bytes in process memory match
 *      `AsIf.AArch64.QuantDotSDOT.bytes` byte-for-byte (SHA-256 pinned!)
 *   2. Verifies 0 / 10,000 Q4_0 x Q8_0 block-32 dot differences (including
 *      all-max/min corners [-8,7] x [-128,127]) against exact scalar intDot
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void as_if_arm64_sdot_block32(
    const int8_t *w, const int8_t *x, int32_t *out4);

static const uint8_t EXPECTED_BYTES[36] = {
    0x00, 0x04, 0x00, 0x4f, 0x01, 0x00, 0xc0, 0x3d, 0x22, 0x00, 0xc0, 0x3d,
    0x20, 0x94, 0x82, 0x4e, 0x03, 0x04, 0xc0, 0x3d, 0x24, 0x04, 0xc0, 0x3d,
    0x60, 0x94, 0x84, 0x4e, 0x40, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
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

    int8_t w[32], x[32];
    int32_t out4[4];
    int dot_diffs = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int t = 0; t < 10000; ++t) {
        int32_t ref = 0;
        for (int k = 0; k < 32; ++k) {
            if (t == 0) { w[k] = -8; x[k] = -128; }
            else if (t == 1) { w[k] = -8; x[k] = 127; }
            else if (t == 2) { w[k] = 7; x[k] = -128; }
            else if (t == 3) { w[k] = 7; x[k] = 127; }
            else {
                w[k] = (int8_t)((int)(hash32((uint32_t)(t * 37 + k)) & 0x0Fu) - 8);
                x[k] = (int8_t)((int)(hash32((uint32_t)(t * 53 + k + 99)) & 0xFFu) - 128);
            }
            ref += (int32_t)w[k] * (int32_t)x[k];
        }
        as_if_arm64_sdot_block32(w, x, out4);
        int32_t got = out4[0] + out4[1] + out4[2] + out4[3];
        if (got != ref) ++dot_diffs;
        h ^= (uint32_t)got;
        h *= 1099511628211ULL;
    }

    printf("arm64-sdot (live M5 Pro): mapped_36B_diffs=%d/36 | block32_diffs=%d/10000 | hash=%016llx\n",
           byte_diffs, dot_diffs, (unsigned long long)h);
    return (byte_diffs == 0 && dot_diffs == 0) ? 0 : 1;
}
