// Execute a test suite with early refusal. Unlike the census this driver
// never computes the rest of a failed call. It receives selected sites
// and test inputs, but no expected failure masks.
#include "shift_probe.h"
#include <fenv.h>
#include <limits.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

static jmp_buf stop;
static char policy[SITES + 2];

// Multiplication in a double-width unsigned type tests representability
// before conversion to signed, even if all high bits of the final shift
// would be lost. A successful signed shift has the original unsigned bits.
static inline uint32_t probe32(unsigned i, uint32_t x, uint64_t n) {
  if (n >= 32 || i >= SITES)
    abort();
  if (policy[i] == '0')
    return x << n;
  if (x * (UINT64_C(1) << n) > INT32_MAX)
    longjmp(stop, 1);
  return (uint32_t)((int32_t)x << n);
}

static inline uint64_t probe64(unsigned i, uint64_t x, uint64_t n) {
  if (n >= 64 || i >= SITES)
    abort();
  if (policy[i] == '0')
    return x << n;
  if ((__uint128_t)x * (UINT64_C(1) << n) > INT64_MAX)
    longjmp(stop, 1);
  return (uint64_t)((int64_t)x << n);
}

#include <shifted.h>

static float (*const entry[])(float) = {
#define FUNCTION(name) as_if_##name##_cr,
#include "functions.inc"
#undef FUNCTION
};
_Static_assert(sizeof(entry) / sizeof(*entry) == Shift_pair, "entry table");

static _Noreturn void fail(const char *why) {
  fprintf(stderr, "%s\n", why);
  exit(1);
}

// A missing call can look like a valid zero bit. Count completions on
// both exit paths, separately from the loop that writes the verdicts.
static unsigned completed;
static int finish(unsigned id, int refused) {
  if (id != completed)
    fail("missing or reordered entry");
  ++completed;
  return refused;
}

static int refuses(unsigned id, uint32_t word, int damage) {
  if (setjmp(stop))
    return finish(id, 1);
  float x = asif_mc_u2f(word);
  if (id == Shift_pair) {
    float s = asif_mc_u2f(0x7f800001), c = asif_mc_u2f(0xff800001);
    as_if_sincosf_cr(x, &s, &c);
    if (asif_mc_f2u(s) != asif_mc_f2u(candidate(Shift_sinf, x)) ||
        asif_mc_f2u(c) != asif_mc_f2u(candidate(Shift_cosf, x)))
      fail("paired result changed");
  } else {
    uint32_t actual = asif_mc_f2u(entry[id](x));
    if (damage && id == Shift_exp2f)
      actual ^= 1;
    if (actual != asif_mc_f2u(candidate(id, x)))
      fail("scalar result changed");
  }
  return finish(id, 0);
}

static void environment(void) {
  if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xffc0) != 0x1f80)
    fail("wrong floating point mode");
}

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  int damage = !strcmp(argv[1], "damage");
  int suppress = !strcmp(argv[1], "suppress");
  int drop = !strcmp(argv[1], "drop");
  int merged = !strcmp(argv[1], "ask");
  int single = !strcmp(argv[1], "call");
  if ((!single && !merged && !damage && !suppress && !drop && strcmp(argv[1], "compare")) ||
      (merged && argc != 3) || (single && argc != 4))
    return 2;
  unsigned first = 0;
  if (single) {
    char *end;
    unsigned long id = strtoul(argv[2], &end, 10);
    if (*end || end == argv[2] || id >= Entries)
      fail("bad entry");
    first = (unsigned)id;
  }
  const unsigned limit = single ? first + 1 : Entries;
  const int start = single ? 3 : 2;
  uint32_t *inputs = calloc(argc, sizeof(*inputs));
  if (!inputs)
    fail("no input storage");
  for (int i = start; i < argc; ++i) {
    char *end;
    unsigned long n = strtoul(argv[i], &end, 16);
    if (*end || strlen(argv[i]) != 8 || n > UINT32_MAX)
      fail("bad input");
    inputs[i] = (uint32_t)n;
  }
  environment();
  while (fgets(policy, sizeof policy, stdin)) {
    if (strspn(policy, "01") != SITES || policy[SITES] != '\n')
      fail("bad policy");
    if (suppress)
      policy[87] = '0'; // Drop the requested check on tgammaf(-0).
    for (int k = start; k < argc; ++k) {
      unsigned char out[(Entries + 7) / 8] = {0};
      int pass = 1;
      completed = first;
      for (unsigned id = first; id < limit; ++id) {
        if (drop && id == Shift_logf)
          continue;
        if (refuses(id, inputs[k], damage)) {
          out[id / 8] |= 1u << (id % 8);
          pass = 0;
        }
      }
      if (completed != limit)
        fail("incomplete verdicts");
      // A call or conjunction yields a pass bit. A vector reports refusals.
      if (merged || single) {
        if (fputc(pass, stdout) == EOF)
          fail("incomplete write");
      } else if (fwrite(out, 1, sizeof out, stdout) != sizeof out) {
        fail("incomplete write");
      }
    }
  }
  free(inputs);
  environment();
  if (ferror(stdin) || fflush(stdout))
    fail("incomplete verdicts");
  return 0;
}
