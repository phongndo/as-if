// Direct differential between two glibc processes, with no SIMD candidate.
// Send SSE2 output words to a consumer using the default FMA dispatch.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

static int environment(void) {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

static uint32_t call(uint32_t u) {
  float x, y;
  memcpy(&x, &u, sizeof u);
  y = expf(x);
  memcpy(&u, &y, sizeof u);
  return u;
}

static uint64_t bound(const char *s) {
  if (!*s || strlen(s) > 9 || strspn(s, "0123456789abcdef") != strlen(s))
    exit(2);
  return strtoull(s, NULL, 16);
}

enum { BLOCK = 16384 };

int main(int argc, char **argv) {
  Dl_info lib;
  if (!environment() || !dladdr(expf, &lib))
    return 2;
  uintptr_t address = (uintptr_t)expf - (uintptr_t)lib.dli_fbase;
  if (argc == 1) {
    printf("%s %" PRIxPTR "\n", lib.dli_fname, address);
    return 0;
  }
  if (argc != 5 || bound(argv[2]) != address)
    return 2;
  int send = !strcmp(argv[1], "send");
  if (!send && strcmp(argv[1], "compare"))
    return 2;
  uint64_t lo = bound(argv[3]), hi = bound(argv[4]);
  if (lo >= hi || hi > UINT64_C(0x100000000))
    return 2;

  uint64_t header[3] = {address, lo, hi};
  uint32_t buf[BLOCK];
  if (send) {
    if (fwrite(header, sizeof header, 1, stdout) != 1)
      return 2;
  } else if (fread(header, sizeof header, 1, stdin) != 1 ||
             header[0] == address || header[1] != lo || header[2] != hi)
    return 2;

  uint64_t sum = 0, other = 0, diff = 0, n = 0;
  // Include comparisons across shard boundaries. Along the negative
  // words from -0 to -inf the result must be nonnegative and decreasing
  // or equal. Both zero inputs must return exactly 1.
  uint32_t prev =
      (lo > 0x80000000 && lo <= 0xff800000) ? call(lo - 1) : 0x3f800000;
  for (uint64_t base = lo; base < hi; base += BLOCK) {
    size_t len = hi - base > BLOCK ? BLOCK : hi - base;
    if (!send && fread(buf, sizeof *buf, len, stdin) != len)
      return 2;
    for (size_t j = 0; j < len; ++j) {
      uint32_t x = base + j, y = call(x);
      if ((x & 0x7fffffff) == 0 && y != 0x3f800000)
        return 3;
      if (x >= 0x80000000 && x <= 0xff800000) {
        if (y > prev || y > 0x3f800000)
          return 3;
        prev = y;
      }
      if (send)
        buf[j] = y;
      else {
        if (y != buf[j]) {
          if (++diff > 32)
            return 4;
          printf("%08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n", x, buf[j], y);
        }
        other += buf[j];
      }
      sum += y;
      ++n;
    }
    if (send && fwrite(buf, sizeof *buf, len, stdout) != len)
      return 2;
  }
  if (!send) {
    if (getchar() != EOF || ferror(stdin))
      return 2;
    printf("%" PRIx64 " %" PRIx64 " %" PRIu64 " %" PRIu64 " %016" PRIx64
           " %016" PRIx64 "\n",
           lo, hi, n, diff, other, sum);
  }
  return !environment() || fflush(stdout) || ferror(stdout);
}
