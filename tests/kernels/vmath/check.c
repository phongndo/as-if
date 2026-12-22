// Compare the vector kernels with the scalar core, bit for bit, NaNs included.
// usage: check list DIRECTORY | sample STRIDE THREADS | all THREADS [FUNCTION]
//
//   list    the hard words of DIRECTORY/FUNCTION.pairs, all special words, and
//           every word that an earlier version of a kernel got wrong
//   sample  every STRIDE-th word
//   all     all 2^32 words
#include "../../sweep_threads.h"
#include "functions.h"
#include "kernels.h"
#include <inttypes.h>
#include <stdatomic.h>

static const struct {
  const char *name;
  void (*run)(const float *, float *);
} table[] = {
#define ROW(name, value) {#name, name##_run},
    VMATH_FUNCTIONS(ROW)};
enum { Count = sizeof table / sizeof *table, Chunk = 1 << 16, Threads = 256 };

// 26 special words, then 21 that an earlier version of a kernel got wrong: tanh
// was not odd, erf drifted between fitted words, gelu missed the subnormal
// ties, softplus was not yet tuned. The last defeats 0.5 x erfc(-x sqrt(1/2)).
static const uint32_t fixed[] = {
    0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x00000002, 0x80000002,
    0x00000003, 0x80000003, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
    0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
    0x7fc00000, 0xffc00000, 0x7f800001, 0xff800001, 0x7fffffff, 0xffffffff,
    0x7fa00000, 0xffc12345, 0xb9b89ba2, 0xbabc6065, 0xbac37de2, 0xbafc9f57,
    0xbb2f8394, 0x3eee0566, 0x3fa1b1d3, 0x3fa1d0e7, 0x3fa24d04, 0x3fa4398d,
    0x3fa466e8, 0x3fa4b698, 0x334aa765, 0xb34aa765, 0x37b0a46f, 0xb36fa396,
    0xbe6064b3, 0xbfcaf9d5, 0xc0e875b8, 0x000003fd, 0x000013f1, 0xc13ced3a};

static unsigned id, scalar;
static uint64_t stride;
static uint32_t *words;
static _Atomic uint64_t next, inputs, wrong;
static uint64_t total;

static void *work(void *unused) {
  (void)unused;
  for (uint64_t at; (at = atomic_fetch_add(&next, Chunk)) < total;) {
    uint64_t bad = 0, end = at + Chunk < total ? at + Chunk : total;
    for (uint64_t i = at; i < end; i += Lanes) {
      float in[Lanes], got[Lanes];
      unsigned used = end - i < Lanes ? (unsigned)(end - i) : Lanes;
      for (unsigned k = 0; k < Lanes; k++) {
        uint64_t j = i + (k < used ? k : 0);
        in[k] = from_word(words ? words[j] : (uint32_t)(j * stride));
      }
      table[id].run(in, got);
      for (unsigned k = 0; k < used; k++) {
        uint32_t want = to_word(candidate(scalar, in[k]));
        if (want != to_word(got[k]) && bad++ < 4)
          fprintf(stderr, "%s %s x=%08x vector=%08x scalar=%08x\n",
                  table[id].name, ISA, to_word(in[k]), to_word(got[k]), want);
      }
    }
    inputs += end - at;
    wrong += bad;
  }
  return NULL;
}

static void load(const char *directory, const char *name) {
  char path[512];
  snprintf(path, sizeof path, "%s/%s.pairs", directory, name);
  FILE *f = fopen(path, "rb");
  if (!f || fseek(f, 0, SEEK_END)) {
    perror(path);
    exit(2);
  }
  long pairs = ftell(f) / 8;
  uint32_t pair[2];
  rewind(f);
  words = malloc((size_t)pairs * 4 + sizeof fixed);
  if (pairs < 100 || !words)
    exit(2);
  memcpy(words, fixed, sizeof fixed);
  total = sizeof fixed / sizeof *fixed;
  while (fread(pair, 4, 2, f) == 2)
    words[total++] = pair[0];
  fclose(f);
}

int main(int argc, char **argv) {
  static SweepThread pool[Threads];
  int list = argc > 2 && !strcmp(argv[1], "list");
  int sample = argc > 3 && !strcmp(argv[1], "sample");
  int all = argc > 2 && !strcmp(argv[1], "all");
  int threads = list ? 1 : atoi(argc > 2 + sample ? argv[2 + sample] : "0");
  const char *only = argc > 3 + sample ? argv[3 + sample] : NULL;
  int failed = 0, ran = 0;
  if (list + sample + all != 1 || threads < 1 || threads > Threads)
    return 2;
  stride = sample ? strtoull(argv[2], 0, 0) : 1;
  if (!stride)
    return 2;
  for (id = 0; id < Count; id++) {
    if (only && strcmp(only, table[id].name))
      continue;
    scalar = scalar_index(table[id].name);
    total = ((1ull << 32) + stride - 1) / stride;
    if (list)
      load(argv[2], table[id].name);
    next = inputs = wrong = 0;
    for (int t = 0; t < threads; t++)
      sweep_start(&pool[t], work, NULL);
    for (int t = 0; t < threads; t++)
      sweep_join(&pool[t]);
    printf("%s %s inputs=%" PRIu64 " wrong=%" PRIu64 "\n", table[id].name, ISA,
           inputs, wrong);
    fflush(stdout);
    failed |= inputs != total || wrong;
    ran++;
    free(words);
    words = NULL;
  }
  return failed || !ran;
}
