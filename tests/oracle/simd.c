// Cross-check the real dispatch paths, including mixed fallback lanes.
#include "vectors.h"

#if defined(__AVX512F__) && !defined(SCALAR)
#include "../../kernels/x86_64/math_core_avx512.h"
typedef __m512 vector;
#define FUNCTION(name) as_if_##name##_avx512,
#elif defined(__aarch64__) && !defined(SCALAR)
#include "../../kernels/aarch64/math_core_neon.h"
typedef float32x4_t vector;
#define FUNCTION(name) as_if_##name##_neon,
#else
#include "../../kernels/x86_64/math_core_cr.h"
typedef float vector;
#define FUNCTION(name) as_if_##name##_cr,
#endif

static vector (*const functions[Count])(vector) = {
#include "functions.inc"
};
#undef FUNCTION

static int run(unsigned id, unsigned n) {
  // Arrays are padded to Block. Ignore surplus lanes in the final vector.
  enum { width = sizeof(vector) / sizeof(float) };
  _Static_assert(Block % width == 0, "incomplete vector");
  for (unsigned j = n; j % width; j++)
    inputs[j] = 0x3f000000u;
  for (unsigned j = 0; j < n; j += width) {
    vector x;
    memcpy(&x, &inputs[j], sizeof(x));
    vector y = functions[id](x);
    memcpy(&outputs[j], &y, sizeof(y));
  }
  return 0;
}

int main(void) {
  printf("binary32 lanes=%zu\n", sizeof(vector) / sizeof(float));
  return run_vectors(run);
}
