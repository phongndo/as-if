// Run every math function on all 2^32 inputs on a GPU and digest the results.
//
// math_core.py writes math_core_device.h, the scalar core with only device
// qualifiers added. The digest is the one of tests/oracle/neon_sweep.c, and
// tests/oracle/ports_record.py compares it with the ledger-checked x86-64 one.
//
// use: math_core [FUNCTION [WORD]]
// With WORD, the low result bit at that input is flipped before hashing.
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <math.h>
#ifdef __CUDACC__
#include <cuda_runtime.h>
#define __builtin_clz __clz
#else
#define __device__ // Host build: tests the driver's own logic and the qualifiers.
#endif
#include "math_core_device.h"

typedef unsigned long long Word;
struct Totals {
  Word digest, inputs;
};
enum { Block = 256, Grid = 4096, Each = 256 }; // 2^28 inputs in one launch.

__device__ static inline Word mix(Word z) {
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ z >> 27) * 0x94d049bb133111ebull;
  return z ^ z >> 31;
}

template <typename F>
__device__ static inline Totals slice(uint32_t first, int plant, uint32_t word) {
  Totals t = {0, 0};
  for (uint32_t i = 0; i < Each; i++) {
    uint32_t x = first + i, w = asif_mc_f2u(F::at(asif_mc_u2f(x)));
    if (plant && x == word)
      w ^= 1;
    // One word for all quiet NaNs. A signaling NaN keeps its own.
    if ((w & 0x7fffffffu) >= 0x7fc00000u)
      w = 0x7fc00000u;
    t.digest += mix((Word)x << 32 | w);
    t.inputs++;
  }
  return t;
}

#define FUNCTION(name)                                                                   \
  struct at_##name {                                                                     \
    __device__ static float at(float x) { return as_if_##name##_cr(x); }                 \
  };
#include "functions.inc"
#undef FUNCTION

#ifdef __CUDACC__
#define GPU(x)                                                                           \
  do {                                                                                   \
    cudaError_t e = (x);                                                                 \
    if (e != cudaSuccess) {                                                              \
      fprintf(stderr, "line %d: %s\n", __LINE__, cudaGetErrorString(e));                 \
      exit(1);                                                                           \
    }                                                                                    \
  } while (0)

template <typename F>
__global__ void sweep(uint32_t base, int plant, uint32_t word, Totals *sum) {
  uint32_t thread = blockIdx.x * (uint32_t)Block + threadIdx.x;
  Totals t = slice<F>(base + thread * Each, plant, word);
  atomicAdd(&sum->digest, t.digest);
  atomicAdd(&sum->inputs, t.inputs);
}

template <typename F> static Totals run(int plant, uint32_t word) {
  Totals *sum, t = {0, 0};
  GPU(cudaMalloc(&sum, sizeof *sum));
  GPU(cudaMemcpy(sum, &t, sizeof t, cudaMemcpyHostToDevice));
  for (uint32_t launch = 0; launch < 16; launch++) {
    sweep<F><<<Grid, Block>>>(launch << 28, plant, word, sum);
    GPU(cudaGetLastError());
  }
  GPU(cudaDeviceSynchronize());
  GPU(cudaMemcpy(&t, sum, sizeof t, cudaMemcpyDeviceToHost));
  GPU(cudaFree(sum));
  return t;
}
#else
template <typename F> static Totals run(int plant, uint32_t word) {
  Totals t = {0, 0};
  for (uint32_t i = 0; i < 1u << 24; i++) {
    Totals s = slice<F>(i * Each, plant, word);
    t.digest += s.digest;
    t.inputs += s.inputs;
  }
  return t;
}
#endif

static const struct {
  const char *name;
  Totals (*run)(int, uint32_t);
} table[] = {
#define ENTRY(name) {#name, run<at_##name>},
#ifdef ONLY // One function, for a control built from an altered header.
#define EXPANDED(name) ENTRY(name)
    EXPANDED(ONLY)
#else
#define FUNCTION(name) ENTRY(name)
#include "functions.inc"
#undef FUNCTION
#endif
};

int main(int argc, char **argv) {
  char *end = nullptr;
  const int plant = argc == 3;
  const uint32_t word = plant ? (uint32_t)strtoul(argv[2], &end, 16) : 0;
  if (argc > 3 || (plant && *end))
    return 2;
  int ran = 0;
  for (auto &f : table) {
    if (argc > 1 && strcmp(argv[1], f.name))
      continue;
    Totals t = f.run(plant, word);
    printf("%s inputs=%" PRIu64 " scalar=%016" PRIx64 "\n", f.name, (uint64_t)t.inputs,
           (uint64_t)t.digest);
    fflush(stdout);
    ran++;
  }
  return !ran;
}
