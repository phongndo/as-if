// Exercise the exact leaves that tools/check_text.py reads from this image.
// Ignore status flags, exception classes and the results of out-of-domain
// lanes.
#include "../colab/root_oracle.h"
#include "live.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>

extern "C" __m256 as_if_wide_root8(__m256);
extern "C" const unsigned char as_if_wide_root8_end[];
extern "C" __m256 as_if_wide_parallel8(__m256);
extern "C" const unsigned char as_if_wide_parallel8_end[];

namespace {
using namespace root_oracle;
unsigned checked;

void test(const unsigned (&inputs)[8]) {
  __m256 in;
  std::memcpy(&in, inputs, sizeof in);
  __m256 out = as_if_wide_root8(in);
  __m256 other = as_if_wide_parallel8(in);
  unsigned words[8], parallel[8];
  std::memcpy(words, &out, sizeof words);
  std::memcpy(parallel, &other, sizeof parallel);
  for (int i = 0; i < 8; ++i) {
    unsigned x = inputs[i], y = words[i];
    if (!x || x >= inf)
      continue;
    if (parallel[i] != y || !valid(x, y)) {
      std::fprintf(stderr, "wide root lane %d x=%08x serial=%08x parallel=%08x\n",
                   i, x, y, parallel[i]);
      std::exit(1);
    }
    ++checked;
  }
}

void range(unsigned start, unsigned end) {
  for (unsigned n = start; n < end; n += 8)
    test({n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7});
}
} // namespace

int main(int argc, char **argv) {
  if (argc == 3 && !std::strcmp(argv[1], "--text") &&
      !std::strcmp(argv[2], "as_if_wide_root8"))
    return dump_live_text(uintptr_t(&as_if_wide_root8),
                          uintptr_t(as_if_wide_root8_end));
  if (argc == 3 && !std::strcmp(argv[1], "--text") &&
      !std::strcmp(argv[2], "as_if_wide_parallel8"))
    return dump_live_text(uintptr_t(&as_if_wide_parallel8),
                          uintptr_t(as_if_wide_parallel8_end));
  // Require all exceptions masked, RN-even, FTZ and DAZ off.
  if ((_mm_getcsr() & 0xffc0) != 0x1f80)
    return 2;
  if (argc == 2 && !std::strcmp(argv[1], "--full")) {
    range(0, inf);
    if (checked != inf - 1)
      return 1;
  } else if (argc == 1) {
    range(0, unit);
    range(0x3f800000, 0x40800000);
    for (unsigned base = unit; base < inf; base += unit) {
      test({base, base + 1, base + 2, base + unit - 1, 0xff800000, 0x7f800001,
            0x80000000, 0});
      test({0x7fc00000, inf, 0x80000000, 0x80000001, base + 0x3a18e3,
            base + 0x7ffffe, base + unit - 1, base});
    }
    if (checked != 3 * unit - 1 + 254 * 8)
      return 1;
  } else {
    return 2;
  }
  std::printf("serial and parallel wide root AVX-512 positive finite=%u integer failures=0\n",
              checked);
}
