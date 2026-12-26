// Compare every AVX-512 function with the scalar core on all 2^32 inputs.
// The scalar side is candidate.c, compiled with the flags of the interval
// ledgers. Usage: oracle-vector-sweep THREADS [FUNCTION].
#include "../../kernels/x86_64/math_core_avx512.h"
#include "../sweep_threads.h"
#include <fenv.h>
#include <inttypes.h>
#include <string.h>

static const struct {
  const char *name;
  __m512 (*run)(__m512);
} table[] = {
#define FUNCTION(name) {#name, as_if_##name##_avx512},
#include "functions.inc"
#undef FUNCTION
};
enum {
  Count = sizeof table / sizeof *table,
  Chunk = 1 << 16,
  Chunks = 1 << 16,
  Lanes = 16,
  Threads = 256
};

float candidate(unsigned index, float x);

typedef struct {
  uint64_t checked, wrong;
} Counts;
static Counts counts[Threads];
static unsigned id, threads;
static const uint64_t Domain = UINT64_C(1) << 32;

// Equal signaling NaNs must fail too. Only quiet NaNs ignore sign and payload.
static int agree(uint32_t want, uint32_t got) {
  uint32_t a = want & 0x7fffffffu, b = got & 0x7fffffffu;
  return (a <= 0x7f800000u && want == got) ||
         (a >= 0x7fc00000u && b >= 0x7fc00000u);
}

static void *work(void *arg) {
  Counts *out = arg;
  unsigned t = (unsigned)(out - counts);
  if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xe040)) {
    fputs("Sweep requires round to nearest and gradual underflow\n", stderr);
    return out;
  }
  uint64_t checked = 0, bad = 0;
  for (uint64_t chunk = t; chunk < Chunks; chunk += threads) {
    uint64_t start = chunk * Chunk;
    for (uint64_t i = start; i < start + Chunk; i += Lanes) {
      uint32_t in[Lanes], got[Lanes];
      for (unsigned k = 0; k < Lanes; k++)
        in[k] = (uint32_t)(i + k);
      _mm512_storeu_si512(
          got, _mm512_castps_si512(
                   table[id].run(_mm512_castsi512_ps(_mm512_loadu_si512(in)))));
      for (unsigned k = 0; k < Lanes; k++) {
        // Count actual comparisons. Each worker can visit only a prefix
        // of its own disjoint sequence of chunks t, t + threads, ...
        uint64_t expected =
            (checked / Chunk * threads + t) * Chunk + checked % Chunk;
        if (expected >= Domain || in[k] != expected) {
          fprintf(stderr,
                  "Incomplete sweep (%s worker %u expected word %" PRIu64
                  ", got %" PRIu32 ")\n",
                  table[id].name, t, expected, in[k]);
          exit(EXIT_FAILURE);
        }
        float x;
        uint32_t want;
        memcpy(&x, &in[k], 4);
        x = candidate(id, x);
        memcpy(&want, &x, 4);
        if (!agree(want, got[k]) && !bad++)
          fprintf(stderr, "%s x=%08x vector=%08x scalar=%08x\n", table[id].name,
                  in[k], got[k], want);
        checked++;
      }
    }
  }
  *out = (Counts){checked, bad};
  return NULL;
}

int main(int argc, char **argv) {
  static SweepThread pool[Threads];
  if (argc < 2 || argc > 3)
    return 2;
  char *end;
  unsigned long n = strtoul(argv[1], &end, 10);
  if (*argv[1] < '0' || *argv[1] > '9' || *end || !n || n > Threads)
    return 2;
  threads = (unsigned)n;
  int failed = 0, ran = 0;
  for (id = 0; id < Count; id++) {
    if (argc == 3 && strcmp(argv[2], table[id].name))
      continue;
    uint64_t inputs = 0, wrong = 0;
    for (unsigned t = 0; t < threads; t++) {
      counts[t] = (Counts){0};
      sweep_start(&pool[t], work, &counts[t]);
    }
    for (unsigned t = 0; t < threads; t++) {
      sweep_join(&pool[t]);
      inputs += counts[t].checked;
      wrong += counts[t].wrong;
    }
    if (inputs != Domain) {
      fprintf(stderr,
              "Incomplete sweep (%s compared %" PRIu64 " of %" PRIu64 ")\n",
              table[id].name, inputs, Domain);
      return 1;
    }
    printf("%s avx512 all threads=%u lanes=%d inputs=%" PRIu64 " wrong=%" PRIu64
           "\n",
           table[id].name, threads, Lanes, inputs, wrong);
    fflush(stdout);
    failed |= wrong != 0;
    ran++;
  }
  if (!ran) {
    fprintf(stderr, "Unknown function %s\n", argv[2]);
    return 2;
  }
  return failed;
}
