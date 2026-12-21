// Compare every AVX-512 function with the scalar core on all 2^32 inputs.
// The scalar side is candidate.c, compiled with the flags of the interval
// ledgers, so equality carries their verdict over to this vector build.
#include "../sweep_threads.h"
#include "../../kernels/x86_64/math_core_avx512.h"
#include <inttypes.h>
#include <stdatomic.h>
#include <string.h>

static const struct {
  const char *name;
  __m512 (*run)(__m512);
} table[] = {
#define FUNCTION(name) {#name, as_if_##name##_avx512},
#include "functions.inc"
#undef FUNCTION
};
enum { Count = sizeof table / sizeof *table, Chunk = 1 << 16, Threads = 256 };

float candidate(unsigned index, float x);

static unsigned id;
static _Atomic uint32_t next;
static _Atomic uint64_t inputs, wrong;

static void *work(void *unused) {
  (void)unused;
  for (uint32_t chunk; (chunk = next++) < 1u << 16;) {
    uint64_t bad = 0;
    for (uint32_t i = 0; i < Chunk; i += 16) {
      uint32_t in[16], got[16];
      for (uint32_t k = 0; k < 16; k++)
        in[k] = chunk * Chunk + i + k;
      _mm512_storeu_si512(got, _mm512_castps_si512(table[id].run(
                                   _mm512_castsi512_ps(_mm512_loadu_si512(in)))));
      for (unsigned k = 0; k < 16; k++) {
        float x;
        uint32_t want;
        memcpy(&x, &in[k], 4);
        x = candidate(id, x);
        memcpy(&want, &x, 4);
        // NaNs agree by class. Both must be quiet.
        int nan = (want & 0x7fffffff) >= 0x7fc00000 && (got[k] & 0x7fffffff) >= 0x7fc00000;
        if (!nan && want != got[k] && !bad++)
          fprintf(stderr, "%s x=%08x vector=%08x scalar=%08x\n", table[id].name,
                  in[k], got[k], want);
      }
    }
    inputs += Chunk;
    wrong += bad;
  }
  return NULL;
}

int main(int argc, char **argv) {
  static SweepThread pool[Threads];
  int threads = argc > 1 ? atoi(argv[1]) : 0, failed = 0;
  if (threads < 1 || threads > Threads)
    return 2;
  for (id = 0; id < Count; id++) {
    if (argc > 2 && strcmp(argv[2], table[id].name))
      continue;
    next = 0;
    inputs = wrong = 0;
    for (int t = 0; t < threads; t++)
      sweep_start(&pool[t], work, NULL);
    for (int t = 0; t < threads; t++)
      sweep_join(&pool[t]);
    printf("%s inputs=%" PRIu64 " wrong=%" PRIu64 "\n", table[id].name, inputs, wrong);
    fflush(stdout);
    failed |= inputs != 1ull << 32 || wrong;
  }
  return failed;
}
