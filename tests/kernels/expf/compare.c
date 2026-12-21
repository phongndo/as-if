// Each shard contains 2^23 positions. In mixed mode a bijection of the
// high nine bits places different signs and exponents in adjacent lanes.
// Each binary reads its own inputs, independent of the caller's manifest.
#define _POSIX_C_SOURCE 200809L
#include "methods.h"
#include <fcntl.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <xmmintrin.h>

enum { RANGE = 1 << 23, BLOCK = 2048, LANES = 16 };

static int environment(void) {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

static uint64_t bound(const char *s) {
  if (!*s || strlen(s) > 9 || strspn(s, "0123456789abcdef") != strlen(s))
    exit(2);
  return strtoull(s, NULL, 16);
}

static const uint32_t *open_truth(const char *dir, uint32_t base) {
  uint32_t mag = base & 0x7fffffff;
  if (mag < 0x32800000 || mag >= 0x43000000)
    return NULL;
  char path[4096];
  int len = snprintf(path, sizeof path, "%s/%08" PRIx32 ".u32", dir, base);
  if (len < 0 || (size_t)len >= sizeof path)
    exit(2);
  int fd = open(path, O_RDONLY);
  struct stat st;
  if (fd < 0 || fstat(fd, &st) || st.st_size != RANGE * sizeof(uint32_t))
    exit(2);
  void *m = mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  if (m == MAP_FAILED || close(fd))
    exit(2);
  return m;
}

struct stats {
  uint64_t errors, different, sum;
  uint32_t max_distance, witness, result, correct;
};

static void check(struct stats *s, uint32_t x, uint32_t y, uint32_t cr,
                  uint32_t host) {
  s->sum += y;
  s->different += y != host;
  if (y != cr) {
    ++s->errors;
    uint32_t gap = y > cr ? y - cr : cr - y;
    if (s->max_distance < gap) {
      s->max_distance = gap;
      s->witness = x;
      s->result = y;
      s->correct = cr;
    }
  }
}

struct method {
  const char *name;
  exp_array *run;
  struct stats count;
};

#define ITEM(f) {#f, run_##f, {0}},
static struct method methods[] = {EXP_METHODS(ITEM)};
#undef ITEM

static void emit(const char *name, struct stats s) {
  printf("%s %" PRIu64 " %" PRIu64 " %016" PRIx64 " %" PRIu32 " %08" PRIx32
         " %08" PRIx32 " %08" PRIx32 "\n",
         name, s.errors, s.different, s.sum, s.max_distance, s.witness,
         s.result, s.correct);
}

int main(int argc, char **argv) {
  if (argc != 5 || !environment() || methods[0].run != run_host)
    return 2;
  int mixed = !strcmp(argv[2], "mixed");
  if (!mixed && strcmp(argv[2], "ordered"))
    return 2;
  uint64_t lo = bound(argv[3]), hi = bound(argv[4]);
  if (lo >= hi || hi > UINT64_C(0x100000000) || (lo | hi) % LANES ||
      lo / RANGE != (hi - 1) / RANGE)
    return 2;
  uint32_t mask[LANES];
  const uint32_t *reference[LANES];
  for (uint32_t lane = 0; lane < LANES; ++lane) {
    mask[lane] = mixed ? lane * UINT32_C(0x9e000000) : 0;
    uint32_t base = (lo ^ mask[lane]) & ~(RANGE - 1u);
    reference[lane] = lane && !mixed ? reference[0] : open_truth(argv[1], base);
  }
  uint64_t count = 0, active = 0, sum = 0;
  for (uint64_t base = lo; base < hi; base += BLOCK) {
    uint32_t raw[BLOCK], truth[BLOCK], host[BLOCK], poison[BLOCK];
    _Alignas(64) float x[BLOCK], y[BLOCK];
    size_t len = hi - base < BLOCK ? hi - base : BLOCK;
    for (size_t j = 0; j < len; ++j) {
      size_t lane = j % LANES;
      uint32_t u = (uint32_t)(base + j) ^ mask[lane];
      raw[j] = u;
      poison[j] = 0x80000000; // -0 is never a valid exponential output
      if (reference[lane]) {
        truth[j] = reference[lane][u % RANGE];
        ++active;
      } else {
        uint32_t mag = u & 0x7fffffff;
        truth[j] = mag < 0x32800000   ? 0x3f800000
                   : mag > 0x7f800000 ? u | 0x00400000
                   : u >> 31          ? 0
                                      : 0x7f800000;
      }
      sum += truth[j];
      ++count;
    }
    size_t bytes = len * sizeof(float);
    memcpy(x, raw, bytes);
    for (size_t i = 0; i < sizeof methods / sizeof methods[0]; ++i) {
      memcpy(y, poison, bytes);
      methods[i].run(x, y, len);
      if (!environment() || memcmp(x, raw, bytes))
        return 3;
      if (i == 0)
        memcpy(host, y, bytes);
      for (size_t j = 0; j < len; ++j) {
        uint32_t out;
        memcpy(&out, y + j, sizeof out);
        if (out == poison[j])
          return 4;
        check(&methods[i].count, raw[j], out, truth[j], host[j]);
      }
    }
  }
  printf("%s %" PRIx64 " %" PRIx64 " %" PRIu64 " %" PRIu64 " %016" PRIx64 "\n",
         argv[2], lo, hi, count, active, sum);
  int failed = 0;
  for (size_t i = 0; i < sizeof methods / sizeof methods[0]; ++i) {
    const char *name = methods[i].name;
    struct stats s = methods[i].count;
    emit(name, s);
    if ((!strncmp(name, "fma", 3) && s.different) ||
        (!strncmp(name, "rn", 2) && s.errors))
      failed = 1;
  }
  return fflush(stdout) || ferror(stdout) || failed;
}
