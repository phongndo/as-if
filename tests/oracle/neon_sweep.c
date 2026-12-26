// Compare every NEON function with the scalar core on all 2^32 inputs, and
// print a digest of the scalar results.
//
// The interval ledgers cover the scalar core as built for x86-64. An Arm build
// is another binary, so agreement with the Arm scalar core is not enough. The
// digest of a function sums mix(input, result) over all inputs modulo 2^64. The
// x86-64 build of this file prints the same digests for ledger-checked code,
// and ports_record.py requires them to match. mix is a bijection, so one
// differing result always changes the sum. Two or more changes can cancel.
//
// use: neon_sweep THREADS [FUNCTION [vector|scalar|signal WORD]]
// vector and scalar flip one low bit, signal plants the same signaling
// NaN on both paths. --controls tests just the comparison.
#include "../sweep_threads.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdatomic.h>
#include <string.h>

#ifdef __aarch64__
#include "../../kernels/aarch64/math_core_neon.h"
#define FUNCTION(name) {#name, as_if_##name##_neon},
#else
#define FUNCTION(name) {#name},
#endif

static const struct {
  const char *name;
#ifdef __aarch64__
  float32x4_t (*run)(float32x4_t);
#endif
} table[] = {
#include "functions.inc"
};
#undef FUNCTION
enum { Count = sizeof table / sizeof *table, Chunk = 1 << 16, Threads = 256 };

float candidate(unsigned index, float x);

static unsigned id;
static int plant; // 1 vector, 2 scalar, 3 signaling on both paths
static uint32_t planted;
static _Atomic uint32_t next;
static _Atomic uint64_t inputs, wrong, digest;

// The splitmix64 finalizer, a bijection on 64-bit words.
static uint64_t mix(uint64_t z) {
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
  z = (z ^ z >> 27) * 0x94d049bb133111ebu;
  return z ^ z >> 31;
}

static int nearest_gradual(void) {
#ifdef __aarch64__
  // FPCR: rounding mode, FZ, FZ16, AH and FIZ must be clear.
  return !(__builtin_arm_rsr64("fpcr") & (3u << 22 | 1u << 24 | 1u << 19 | 3u));
#else
  return fegetround() == FE_TONEAREST && !(__builtin_ia32_stmxcsr() & 0xe040);
#endif
}

static int agrees(uint32_t want, uint32_t got) {
  uint32_t mag = want & 0x7fffffffu;
  if (mag <= 0x7f800000u)
    return want == got;
  return mag >= 0x7fc00000u && (got & 0x7fffffffu) >= 0x7fc00000u;
}

static int controls(void) {
  static const struct {
    uint32_t want, got;
    int equal;
  } cases[] = {
      {0, 0, 1},
      {0, 0x80000000u, 0},
      {0x7f800000u, 0x7f800000u, 1},
      {0x7f800000u, 0x7fc00000u, 0},
      {0x3f800000u, 0x3f800001u, 0},
      {0x7fc00000u, 0xffffffffu, 1},
      {0x7f800001u, 0x7f800001u, 0},
      {0xffbfffffu, 0xffbfffffu, 0},
      {0xffbfffffu, 0x7fc00000u, 0},
  };
  size_t n = sizeof cases / sizeof *cases;
  for (size_t i = 0; i < n; i++)
    if (agrees(cases[i].want, cases[i].got) != cases[i].equal ||
        agrees(cases[i].got, cases[i].want) != cases[i].equal)
      return 1;
  printf("Port comparator checked %zu ordered pairs including identical "
         "signaling NaNs\n",
         n * 2);
  return 0;
}

static void *work(void *unused) {
  (void)unused;
  if (!nearest_gradual())
    return &id; // Leaves the slot incomplete, which sweep_join rejects.
  for (uint32_t chunk; (chunk = next++) < 1u << 16;) {
    uint64_t bad = 0, sum = 0;
    uint32_t in[4], got[4], want[4];
    for (uint32_t i = 0; i < Chunk; i += 4) {
      for (uint32_t k = 0; k < 4; k++) {
        float x;
        in[k] = chunk * Chunk + i + k;
        memcpy(&x, &in[k], 4);
        x = candidate(id, x);
        memcpy(&want[k], &x, 4);
        want[k] ^= plant == 2 && in[k] == planted;
      }
#ifdef __aarch64__
      vst1q_u32(got, vreinterpretq_u32_f32(
                         table[id].run(vreinterpretq_f32_u32(vld1q_u32(in)))));
#else
      memcpy(got, want, sizeof got);
#endif
      for (unsigned k = 0; k < 4; k++) {
        got[k] ^= plant == 1 && in[k] == planted;
        if (plant == 3 && in[k] == planted)
          got[k] = want[k] = 0x7f800001u;
        int nan = (want[k] & 0x7fffffff) >= 0x7fc00000;
        if (!agrees(want[k], got[k]))
          if (!bad++)
            fprintf(stderr, "%s x=%08x vector=%08x scalar=%08x\n",
                    table[id].name, in[k], got[k], want[k]);
        sum += mix((uint64_t)in[k] << 32 | (nan ? 0x7fc00000u : want[k]));
      }
    }
    inputs += Chunk;
    wrong += bad;
    digest += sum;
  }
  return NULL;
}

int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "--controls"))
    return controls();
  static SweepThread pool[Threads];
  int threads = argc > 1 ? atoi(argv[1]) : 0, failed = 0, ran = 0;
  if (threads < 1 || threads > Threads || argc == 4 || argc > 5)
    return 2;
  if (argc == 5) {
    char *end;
    plant = !strcmp(argv[3], "vector")   ? 1
            : !strcmp(argv[3], "scalar") ? 2
            : !strcmp(argv[3], "signal") ? 3
                                         : 0;
    planted = (uint32_t)strtoul(argv[4], &end, 16);
    if (!plant || *end)
      return 2;
  }
  for (id = 0; id < Count; id++) {
    if (argc > 2 && strcmp(argv[2], table[id].name))
      continue;
    next = 0;
    inputs = wrong = digest = 0;
    for (int t = 0; t < threads; t++)
      sweep_start(&pool[t], work, NULL);
    for (int t = 0; t < threads; t++)
      sweep_join(&pool[t]);
    printf("%s inputs=%" PRIu64 " wrong=%" PRIu64 " scalar=%016" PRIx64 "\n",
           table[id].name, inputs, wrong, digest);
    fflush(stdout);
    failed |= inputs != 1ull << 32 || wrong;
    ran++;
  }
  return failed || !ran;
}
