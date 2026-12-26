// Compare the vector kernels with the scalar core, bit for bit, NaNs included.
// usage: check MODE [FUNCTION]
// MODE is list DIRECTORY, sample STRIDE THREADS or all THREADS.
//
//   list    the hard words of DIRECTORY/FUNCTION.pairs, all special words, and
//           every word that an earlier version of a kernel got wrong
//   sample  every STRIDE-th word
//   all     all 2^32 words
#include "../../sweep_threads.h"
#include "functions.h"
#include "kernels.h"
#include <fenv.h>
#include <inttypes.h>

static const struct {
  const char *name;
  void (*run)(const float *, float *);
} table[] = {
#define ROW(name, value) {#name, name##_run},
    VMATH_FUNCTIONS(ROW)};
enum { Count = sizeof table / sizeof *table, Chunk = 1 << 16, Threads = 256 };

// 26 special words, then 21 that an earlier version of a kernel got wrong: tanh
// was not odd, erf drifted between fitted words, gelu missed the subnormal
// ties, softplus was not yet tuned. One more defeats 0.5 x erfc(-x sqrt(1/2)).
static const uint32_t fixed[] = {
    0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x00000002, 0x80000002,
    0x00000003, 0x80000003, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
    0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
    0x7fc00000, 0xffc00000, 0x7f800001, 0xff800001, 0x7fffffff, 0xffffffff,
    0x7fa00000, 0xffc12345, 0xb9b89ba2, 0xbabc6065, 0xbac37de2, 0xbafc9f57,
    0xbb2f8394, 0x3eee0566, 0x3fa1b1d3, 0x3fa1d0e7, 0x3fa24d04, 0x3fa4398d,
    0x3fa466e8, 0x3fa4b698, 0x334aa765, 0xb34aa765, 0x37b0a46f, 0xb36fa396,
    0xbe6064b3, 0xbfcaf9d5, 0xc0e875b8, 0x000003fd, 0x000013f1, 0xc13ced3a};

static unsigned id, scalar, threads;
static uint64_t stride, total;
static uint32_t *words;
typedef struct {
  uint64_t checked, wrong;
} Counts;
static Counts counts[Threads];

// Worker t owns chunks t, t + threads, ... . Every comparison must match
// the next index of that sequence and its actual input word. These disjoint
// prefixes cover the domain exactly when their lengths sum to total.
static void *work(void *arg) {
  Counts *out = arg;
  unsigned t = (unsigned)(out - counts);
  // Check both the C rounding mode and the SIMD rounding, FTZ and DAZ bits.
  if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xe040)) {
    fputs("Sweep requires round to nearest and gradual underflow\n", stderr);
    return out;
  }
  uint64_t checked = 0, bad = 0;
  for (uint64_t chunk = t; chunk * Chunk < total; chunk += threads) {
    uint64_t at = chunk * Chunk, end = at + Chunk < total ? at + Chunk : total;
    for (uint64_t i = at; i < end; i += Lanes) {
      float in[Lanes], got[Lanes];
      unsigned used = end - i < Lanes ? (unsigned)(end - i) : Lanes;
      for (unsigned k = 0; k < Lanes; k++) {
        uint64_t j = i + (k < used ? k : 0);
        in[k] = from_word(words ? words[j] : (uint32_t)(j * stride));
        got[k] = from_word(0x7f800001); // No scalar result is a signaling NaN.
      }
      table[id].run(in, got);
      for (unsigned k = 0; k < used; k++) {
        uint64_t expected =
            (checked / Chunk * threads + t) * Chunk + checked % Chunk;
        if (expected >= total || i + k != expected) {
          fprintf(stderr,
                  "Incomplete sweep (%s %s worker %u expected index %" PRIu64
                  ", got index %" PRIu64 ")\n",
                  table[id].name, ISA, t, expected, i + k);
          exit(EXIT_FAILURE);
        }
        uint32_t word = words ? words[expected] : (uint32_t)(stride * expected);
        if (to_word(in[k]) != word) {
          fprintf(stderr,
                  "Incomplete sweep (%s %s index %" PRIu64
                  " expected word %08x, got %08x)\n",
                  table[id].name, ISA, expected, word, to_word(in[k]));
          exit(EXIT_FAILURE);
        }
        uint32_t want = to_word(candidate(scalar, in[k]));
        if (want != to_word(got[k]) && bad++ < 4)
          fprintf(stderr, "%s %s x=%08x vector=%08x scalar=%08x\n",
                  table[id].name, ISA, to_word(in[k]), to_word(got[k]), want);
        checked++;
      }
    }
  }
  *out = (Counts){checked, bad};
  return NULL;
}

static void load(const char *directory, const char *name) {
  char path[512];
  int length = snprintf(path, sizeof path, "%s/%s.pairs", directory, name);
  if (length < 0 || (size_t)length >= sizeof path)
    exit(2);
  FILE *f = fopen(path, "rb");
  if (!f || fseek(f, 0, SEEK_END)) {
    perror(path);
    exit(2);
  }
  long bytes = ftell(f);
  if (bytes < 800 || bytes % 8 || (uint64_t)bytes / 8 > UINT32_MAX) {
    fprintf(stderr, "Invalid pair list %s\n", path);
    exit(2);
  }
  size_t pairs = (size_t)bytes / 8;
  uint32_t pair[2];
  rewind(f);
  words = malloc(pairs * sizeof *words + sizeof fixed);
  if (!words)
    exit(2);
  memcpy(words, fixed, sizeof fixed);
  total = sizeof fixed / sizeof *fixed;
  for (size_t n = 0; n < pairs; n++) {
    if (fread(pair, sizeof pair, 1, f) != 1) {
      fprintf(stderr, "Short pair list %s\n", path);
      exit(2);
    }
    words[total++] = pair[0];
  }
  fclose(f);
}

static uint64_t number(const char *s, uint64_t limit) {
  char *end;
  uint64_t n = strtoull(s, &end, limit == Threads ? 10 : 0);
  if (*s < '0' || *s > '9' || *end || !n || n > limit)
    exit(2);
  return n;
}

int main(int argc, char **argv) {
  static SweepThread pool[Threads];
  int list = argc > 2 && !strcmp(argv[1], "list");
  int sample = argc > 3 && !strcmp(argv[1], "sample");
  int all = argc > 2 && !strcmp(argv[1], "all");
  const char *only = argc > 3 + sample ? argv[3 + sample] : NULL;
  int failed = 0, ran = 0;
  if (list + sample + all != 1 || argc > 4 + sample)
    return 2;
  threads = list ? 1 : (unsigned)number(argv[2 + sample], Threads);
  stride = sample ? number(argv[2], 1ull << 32) : 1;
  for (id = 0; id < Count; id++) {
    if (only && strcmp(only, table[id].name))
      continue;
    scalar = scalar_index(table[id].name);
    if (scalar == sizeof scalar_names / sizeof *scalar_names)
      return 2;
    total = ((1ull << 32) + stride - 1) / stride;
    if (list)
      load(argv[2], table[id].name);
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
    if (inputs != total) {
      fprintf(stderr,
              "Incomplete sweep (%s %s compared %" PRIu64 " of %" PRIu64 ")\n",
              table[id].name, ISA, inputs, total);
      return 1;
    }
    printf("%s %s", table[id].name, ISA);
    if (all)
      printf(" all threads=%u lanes=%d", threads, Lanes);
    printf(" inputs=%" PRIu64 " wrong=%" PRIu64 "\n", inputs, wrong);
    fflush(stdout);
    failed |= wrong != 0;
    ran++;
    free(words);
    words = NULL;
  }
  return failed || !ran;
}
