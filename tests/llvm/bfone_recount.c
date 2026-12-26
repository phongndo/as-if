// Recount BF16 FMA errors over every ordered triple of finite inputs, without
// the kernel's or the Lean proof's arithmetic.
//
// A fused result depends on the factors only through their exact product
// p * 2^(e - 266) with p odd. Group the factor pairs by (p, e), then run every
// addend once per group. TwoSum of the exact binary64 product and the addend
// gives the residual, which rounds the sum to odd. That sum then rounds once
// to BF16 in integers.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { Products = 255 * 255 + 1, Exponents = 540 };
static uint32_t pairs[Products][Exponents];
static uint8_t tag[65536];
static uint16_t representative[55];

// Only the tag, formed before seeing either factor, may reach the repair.
static void messages(void) {
  for (unsigned c = 0; c < 65536; ++c) {
    unsigned m = c & 0x7fff, g = (m + 895) / 1152;
    tag[c] = !m || g >= 27 ? 0 : 1 + 2*g + (c >> 15);
  }
  for (unsigned j = 0; j < 54; ++j)
    representative[j+1] = ((j & 1) << 15) + 128 * (9 * (j >> 1) + 2);
}

static float from_bf(uint32_t h) { float x; h <<= 16; memcpy(&x, &h, 4); return x; }
static uint32_t bits(float x) { uint32_t w; memcpy(&w, &x, 4); return w; }

// Round a binary64 value that is exact or rounded to odd. Ties go to even.
static inline uint32_t to_bf(uint64_t w) {
  uint32_t sign = (uint32_t)(w >> 63) << 15;
  w &= INT64_MAX;
  int e = (int)(w >> 52) - 1023;
  uint64_t m = (w & ((1ull << 52) - 1)) | (w >> 52 ? 1ull << 52 : 0);
  int shift = e >= -126 ? 45 : 45 - 126 - e;
  if (shift > 62) shift = 62;
  uint64_t q = m >> shift, rest = m & ((1ull << shift) - 1), half = 1ull << (shift - 1);
  q += (rest > half) | ((rest == half) & (q & 1));
  q += e >= -126 ? (uint64_t)(e + 126) << 7 : 0;
  return sign | (uint32_t)(q > 0x7f80 ? 0x7f80 : q);
}

static inline uint32_t twice(uint32_t r) { return (r + 32767 + ((r >> 16) & 1)) >> 16; }

// The rule under test, from docs/bfone.md.
static inline uint32_t once(uint32_t r, uint32_t c) {
  uint32_t m = r & 0x7fffffff, d = (c & 0x7fff) << 16;
  int far = d && d + 0x08000000 <= m;
  uint32_t up = far ? (r >> 31) == (c >> 15) : (r >> 16) & 1;
  return (r + 32767 + up) >> 16;
}

// Find BF16 factors of p * 2^(e - 266).
static int split(int p, int e, float *a, float *b) {
  for (int u = 1; u < 256; u += 2) {
    if (p % u || p / u >= 256) continue;
    int v = p / u, room_u = 253 + __builtin_clz(u) - 24, room_v = 253 + __builtin_clz(v) - 24;
    int low = e > room_v ? e - room_v : 0, high = e < room_u ? e : room_u;
    if (low > high) continue;
    *a = (float)ldexp(u, low - 133);
    *b = (float)ldexp(v, e - low - 133);
    return (double)*a * (double)*b == ldexp(p, e - 266);
  }
  return 0;
}

int main(void) {
  uint64_t products = 0, triples = 0, double_errors = 0, rule_errors = 0, tag_errors = 0;
  messages();
  for (int x = 1; x < 0x7f80; x++)
    for (int y = 1; y < 0x7f80; y++) {
      int ex = x >> 7, ey = y >> 7;
      int p = ((x & 127) | (ex ? 128 : 0)) * ((y & 127) | (ey ? 128 : 0));
      int t = __builtin_ctz(p);
      pairs[p >> t][(ex ? ex - 1 : 0) + (ey ? ey - 1 : 0) + t]++;
    }
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : products, triples, double_errors, rule_errors, tag_errors)
  for (int p = 1; p < Products; p += 2)
    for (int e = 0; e < Exponents; e++) {
      uint64_t n = 4ull * pairs[p][e], two = 0, one = 0, sent = 0, visited = 0;
      float a, b;
      if (!n) continue;
      if (!split(p, e, &a, &b)) abort();
      double exact = (double)a * (double)b;
#pragma omp simd reduction(+ : two, one, sent, visited)
      for (uint32_t c = 0; c < 65536; c++) {
        double z = from_bf(c), s = exact + z, t = s - exact;
        double rest = (exact - (s - t)) + (z - t);
        uint64_t w;
        memcpy(&w, &s, 8);
        w += (rest != 0 && !(w & 1)) * ((rest > 0) == (s > 0) ? 1 : -1);
        uint32_t want = s == 0 ? 0 : to_bf(w), r = bits(fmaf(a, b, from_bf(c)));
        uint32_t finite = (c & 0x7fff) < 0x7f80;
        visited += finite;
        two += finite & (twice(r) != want);
        one += finite & (once(r, c) != want);
        sent += finite & (once(r, representative[tag[c]]) != want);
      }
      products += n;
      triples += n * visited;
      double_errors += n * two;
      rule_errors += n * one;
      tag_errors += n * sent;
    }
  // Count the omitted zero factors independently. Both signs of zero are
  // finite, and the four pairs with two zero factors occur in both sets.
  // Their sums are representable in both formats, including signed zero.
  const uint64_t finite = 2 * 0x7f80, nonzero = finite - 2;
  const uint64_t zero_pairs = 2 * finite + 2 * finite - 4;
  const uint64_t all = finite * finite * finite;
  if (products != nonzero * nonzero || triples + zero_pairs * finite != all) {
    fprintf(stderr, "BF16 FMA coverage mismatch: %llu nonzero-product pairs, "
                    "%llu weighted finite triples\n",
            (unsigned long long)products, (unsigned long long)triples);
    return 1;
  }
  printf("BF16 FMA recount triples=%llu double-rounding errors=%llu one-FMA errors=%llu\n",
         (unsigned long long)all, (unsigned long long)double_errors, (unsigned long long)rule_errors);
  printf("BF16 FMA addend-only 55-message errors=%llu\n", (unsigned long long)tag_errors);
  return double_errors != 732836715056ull || rule_errors != 0 || tag_errors != 0;
}
