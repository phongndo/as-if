// The reference translation unit never includes the candidate header.
#include "domain.h"
#include <bit>
#include <cfenv>
#include <charconv>
#include <cinttypes>
#include <cstdio>
#include <cstring>
#include <limits>
#include <mpfr.h>
#include <string_view>
#ifdef __x86_64__
#include <xmmintrin.h>
#endif

using namespace reference;
extern "C" float candidate(unsigned index, float x);
static_assert(std::numeric_limits<float>::is_iec559 && sizeof(float) == 4);
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);

static uint32_t bits(float x) { return std::bit_cast<uint32_t>(x); }

struct Endpoints {
  mpfr_t lo, hi;
  Endpoints() {
    mpfr_init2(lo, 96);
    mpfr_init2(hi, 96);
  }
  ~Endpoints() {
    mpfr_clear(lo);
    mpfr_clear(hi);
  }
  bool enclose(Function f, float x) {
    Ball y = real(f, x);
    if (!arb_is_finite(y.v))
      return false;
    mpfr_set_prec(lo, precision);
    mpfr_set_prec(hi, precision);
    arb_get_interval_mpfr(lo, hi, y.v);
    return !mpfr_nan_p(lo) && !mpfr_nan_p(hi) && mpfr_lessequal_p(lo, hi);
  }
};

static std::optional<float> expected(Function f, float x, bool trace) {
  precision = 0;
  if (auto result = special(f, x))
    return result;
  static Endpoints bounds;
  std::optional<float> direct, via;
  for (precision = 96; precision <= 3072; precision *= 2) {
    if (!bounds.enclose(f, x))
      continue;
    float a = mpfr_get_flt(bounds.lo, MPFR_RNDN);
    float b = mpfr_get_flt(bounds.hi, MPFR_RNDN);
    if (bits(a) != bits(b))
      continue;
    if (trace) {
      direct = a;
      double u = mpfr_get_d(bounds.lo, MPFR_RNDN);
      double v = mpfr_get_d(bounds.hi, MPFR_RNDN);
      // Rounding twice is also monotone. This observable may settle even
      // when the intermediate double lies on a rounding boundary.
      if (bits(float(u)) == bits(float(v)))
        via = float(u);
      if (std::bit_cast<uint64_t>(u) != std::bit_cast<uint64_t>(v))
        continue;
      mpfr_printf("enclosure=[%.26RDe,%.26RUe] rn64=%a via64=%08x ", bounds.lo,
                  bounds.hi, u, bits(float(u)));
    }
    return a;
  }
  precision /= 2;
  if (direct) {
    printf("rn64=unresolved via64=");
    if (via)
      printf("%08x ", bits(*via));
    else
      printf("unresolved ");
  }
  return direct;
}

static bool dump, vectors;
static uint64_t n = 0, wrong = 0, unknown = 0, refined = 0, snan = 0;
static void check(Function f, uint32_t word, bool trace = false) {
  float x = std::bit_cast<float>(word);
  auto want = expected(f, x, trace);
  n++;
  if (precision > 96)
    refined++;
  if (vectors) {
    if (want)
      printf("%s %08x %08x\n", names[f], word, bits(*want));
    else {
      fprintf(stderr, "%s %08x unresolved\n", names[f], word);
      unknown++;
    }
    return;
  }
  uint32_t got = bits(candidate(f, x));
  bool mismatch = false;
  if (!want)
    unknown++;
  else if (std::isnan(*want)) {
    mismatch = (got & 0x7fffffff) <= 0x7f800000;
    snan += !mismatch && !(got & 0x400000);
  } else
    mismatch = got != bits(*want);
  wrong += mismatch;
  if (dump || trace || !want || mismatch) {
    printf("%s %08x got=%08x want=%08x precision=%ld %s\n", names[f], word, got,
           want ? bits(*want) : 0, precision,
           !want      ? "unresolved"
           : mismatch ? "mismatch"
                      : "match");
  }
}

static void usage() {
  fprintf(stderr, "use: oracle FUNCTION HEX_WORD | FUNCTION HEX_BEGIN "
                  "HEX_END_EXCLUSIVE | [--vectors | --dump] < (function hexword) ...\n");
  std::exit(2);
}

static Function lookup(const char *name) {
  for (int i = 0; i < Count; i++)
    if (!strcmp(name, names[i]))
      return Function(i);
  usage();
  std::abort();
}

static uint64_t parse(std::string_view s, uint64_t limit) {
  uint64_t w;
  auto [p, ec] = std::from_chars(s.data(), s.data() + s.size(), w, 16);
  if (ec != std::errc{} || p != s.data() + s.size() || w > limit)
    usage();
  return w;
}

int main(int argc, char **argv) {
  if (fegetround() != FE_TONEAREST
#ifdef __x86_64__
      || (_mm_getcsr() & 0xe040)
#endif
  ) {
    fprintf(stderr, "requires round-to-nearest and gradual underflow\n");
    return 2;
  }
  dump = argc == 2 && !strcmp(argv[1], "--dump");
  vectors = argc == 2 && !strcmp(argv[1], "--vectors");
  if (argc == 1 || dump || vectors) {
    char name[64], input[32];
    int rc;
    while ((rc = scanf("%63s %31s", name, input)) == 2)
      check(lookup(name), parse(input, UINT32_MAX));
    if (rc != EOF || ferror(stdin) || !n)
      usage();
  } else if (argc == 3 || argc == 4) {
    Function f = lookup(argv[1]);
    auto begin = parse(argv[2], UINT32_MAX);
    auto end = argc == 3 ? begin + 1 : parse(argv[3], 1ULL << 32);
    if (end <= begin)
      usage();
    for (auto i = begin; i < end; ++i)
      check(f, i, argc == 3);
  } else
    usage();
  if (vectors) {
    if (unknown || fflush(stdout) || ferror(stdout))
      return 1;
    printf("end %" PRIu64 "\n", n);
    return fflush(stdout) || ferror(stdout);
  }
  printf("checked=%" PRIu64 " wrong=%" PRIu64 " unresolved=%" PRIu64
         " refined=%" PRIu64 " signaling_outputs=%" PRIu64 "\n",
         n, wrong, unknown, refined, snan);
  return (wrong || unknown) ? 1 : 0;
}
