// Compare the scalar core with the second reference in second.h.
//
// A full sweep cannot call MPFR 2^32 times. Consecutive binary32 words are
// equally spaced, so each block of them is covered by one polynomial through
// MPFR values at some of its words, checked at others and split when a check
// fails. A result counts as equal only if the polynomial value, widened by its
// margin, rounds to the candidate's word at both ends. Every other input goes
// to MPFR at 160 to 5,120 bits. The margins are measured by `second check`, not
// proved.
//
// use: second words [MASK] < (function hexword) ...   compare and report
//      second check COUNT THREADS                      measure the margins
//      second sweep THREADS FUNCTION [WORD [MASK]]     all inputs of a function
// MASK, 1 by default, plants an error: it is xored into the candidate's result
// for every row of `words`, or for the input WORD of a sweep, which then covers
// only the block of 2^16 inputs around WORD.
#include "second.h"
#include "../sweep_threads.h"
#include <atomic>
#include <bit>
#include <cfenv>
#include <cinttypes>
#include <cstdio>
#include <cstring>
#include <xmmintrin.h>

using namespace second;
extern "C" float candidate(unsigned index, float x);

static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};
static uint32_t bits(float x) { return std::bit_cast<uint32_t>(x); }
static float real(uint32_t w) { return std::bit_cast<float>(w); }
static bool isNaN(uint32_t w) { return (w & 0x7fffffff) > 0x7f800000; }

// ---------------------------------------------------------------- one input

static std::optional<float> decide(Function f, float x) {
  if (auto r = special(f, x))
    return r;
  for (mpfr_prec_t p = 160; p <= 5120; p *= 2) {
    Real y = eval(f, x, p);
    if (mpfr_nan_p(y.v))
      return std::nullopt;
    if (exact || mpfr_inf_p(y.v) || mpfr_zero_p(y.v))
      return mpfr_get_flt(y.v, MPFR_RNDN);
    Precise more(p + 64);
    Real slack = scale(one<mpfr_abs>(y), -long(p / 2));
    float lo = mpfr_get_flt((y - slack).v, MPFR_RNDN);
    float hi = mpfr_get_flt((y + slack).v, MPFR_RNDN);
    if (bits(lo) == bits(hi))
      return lo;
  }
  return std::nullopt;
}

// ----------------------------------------------- Bessel functions at large x

// frac(2^k / (2 pi)) as a 128-bit fraction. An input is an integer below 2^24
// times 2^k, so its phase in turns follows by exact integer multiplication.
using u128 = unsigned __int128;
static u128 turns[128];
static double phase[2][6], modulus[2][6];
static void waveTables() {
  Precise p(512);
  for (int k = 0; k < 128; k++) {
    Real t = scale(Real(1) / scale(pi(), 1), k), low;
    mpfr_frac(t.v, t.v, MPFR_RNDN);
    t = scale(t, 64);
    uint64_t hi = mpfr_get_uj(t.v, MPFR_RNDZ);
    mpfr_frac(low.v, t.v, MPFR_RNDN);
    turns[k] = u128(hi) << 64 | mpfr_get_uj(scale(low, 64).v, MPFR_RNDZ);
  }
  for (int order = 0; order < 2; order++)
    for (int k = 0; k < 6; k++) {
      modulus[order][k] = mpfr_get_d(Phase::get(order).modulus[k].v, MPFR_RNDN);
      phase[order][k] =
          mpfr_get_d((Phase::get(order).phase[k] / double(2 * k - 1)).v, MPFR_RNDN);
    }
}
constexpr double Wave = 0x1p23; // Integers from here on.
struct Approximate {
  double value, margin;
};
static Approximate wave(int order, float x, bool second) {
  uint32_t w = bits(x);
  int k = int(w >> 23) - 150;
  u128 at = turns[k] * ((w & 0x7fffff) | 0x800000);
  at -= u128(2 * order + 1) << 125; // (order/2 + 1/4) pi is (2 order + 1)/8 turn
  double u = 1 / double(x), uu = u * u, m = 0, t = 0;
  for (int i = 5; i > 0; i--) {
    m = (m + modulus[order][i]) * uu;
    t = t * uu + phase[order][i];
  }
  at -= u128((__int128)(t * u / (2 * M_PI) * 0x1p100)) << 28;
  __int128 s = (__int128)at; // in [-1/2, 1/2) turn
  bool negative = second && s < 0;
  u128 a = s < 0 ? -u128(s) : u128(s);
  const u128 quarter = u128(1) << 126;
  u128 d; // sin of this angle, at most a quarter turn, is the wanted factor.
  if (second)
    d = a > quarter ? 2 * quarter - a : a;
  else {
    negative = a > quarter;
    d = negative ? a - quarter : quarter - a;
  }
  double scaleUp = std::sqrt((1 + m) * 2 * u / M_PI);
  double r = scaleUp * std::sin(double(d) * (2 * M_PI * 0x1p-128));
  return {negative ? -r : r, std::abs(r) * 0x1p-44 + scaleUp * 0x1p-72};
}

// ------------------------------------------------------------- one block

static __float128 size(__float128 x) { return x < 0 ? -x : x; }
enum { Bits = 16, Nodes_ = 14, Checks = 4, Smallest = 5 };
struct Fit { // Interpolation matrix from node values to monomials in t.
  uint32_t at[Nodes_], check[Checks];
  __float128 inverse[Nodes_][Nodes_];
};
static Fit fits[Bits + 1];

static void prepare() {
  waveTables();
  for (int b = Smallest; b <= Bits; b++) {
    Fit &fit = fits[b];
    const double half = double(1u << (b - 1));
    __float128 m[Nodes_][2 * Nodes_];
    for (int i = 0; i < Nodes_; i++) {
      double c = -std::cos(M_PI * (i + 0.5) / int(Nodes_));
      fit.at[i] = uint32_t(std::lround((c + 1) / 2 * ((1u << b) - 1)));
      if (i && fit.at[i] <= fit.at[i - 1])
        std::abort();
      __float128 t = (fit.at[i] - half) / half, p = 1;
      for (int j = 0; j < Nodes_; j++, p *= t) {
        m[i][j] = p;
        m[i][Nodes_ + j] = i == j;
      }
    }
    for (int i = 0; i < Nodes_; i++) { // Gauss-Jordan with row pivoting
      int best = i;
      for (int j = i + 1; j < Nodes_; j++)
        if (size(m[j][i]) > size(m[best][i]))
          best = j;
      for (int j = 0; j < 2 * Nodes_; j++)
        std::swap(m[i][j], m[best][j]);
      __float128 d = 1 / m[i][i];
      for (int j = 0; j < 2 * Nodes_; j++)
        m[i][j] *= d;
      for (int k = 0; k < Nodes_; k++)
        if (k != i) {
          __float128 q = m[k][i];
          for (int j = 0; j < 2 * Nodes_; j++)
            m[k][j] -= q * m[i][j];
        }
    }
    for (int i = 0; i < Nodes_; i++)
      for (int j = 0; j < Nodes_; j++)
        fit.inverse[i][j] = m[i][Nodes_ + j];
    const uint32_t n = 1u << b;
    const uint32_t check[Checks] = {0, n - 1, (fit.at[6] + fit.at[7]) / 2,
                                    (fit.at[1] + fit.at[2]) / 2 + (n > 256)};
    memcpy(fit.check, check, sizeof check);
  }
}

struct Tally {
  uint64_t inputs = 0, wrong = 0, unknown = 0, slow = 0, nodes = 0, signaling = 0;
};
struct Job {
  Function f;
  const uint32_t *got; // The candidate's words for a whole block.
  uint32_t base;       // The block's first word.
  Tally *n;
};

static void judge(const Job &job, uint32_t w) {
  uint32_t got = job.got[w - job.base];
  auto want = decide(job.f, real(w));
  job.n->slow++;
  if (!want) {
    if (!job.n->unknown++)
      fprintf(stderr, "%s x=%08x unresolved got=%08x\n", names[job.f], w, got);
  } else if (isNaN(bits(*want)) ? !isNaN(got) : got != bits(*want)) {
    if (!job.n->wrong++)
      fprintf(stderr, "%s x=%08x got=%08x want=%08x\n", names[job.f], w, got, bits(*want));
  } else if (isNaN(got))
    job.n->signaling += !(got & 0x400000);
}

static double twoDoubles(const Real &v, __float128 &q) {
  double hi = mpfr_get_d(v.v, MPFR_RNDN);
  Precise p(mpfr_get_prec(v.v));
  q = hi;
  if (std::isfinite(hi))
    q += mpfr_get_d((v - Real(hi)).v, MPFR_RNDN);
  return hi;
}

struct Poly {
  double c[Nodes_], low, margin; // The constant term is c[0] + low.
};
enum Shape { Split, Smooth, Over, Under };

// Cover the words [w, w + 2^b), all in one binade and with no special value.
static Shape cover(Function f, uint32_t w, int b, Poly &p, Tally &n) {
  const Fit &fit = fits[b];
  __float128 y[Nodes_ + Checks], c[Nodes_];
  double big = 0;
  int over = 0, under = 0, sign = 0;
  for (int i = 0; i < Nodes_ + Checks; i++) {
    uint32_t at = w + (i < Nodes_ ? fit.at[i] : fit.check[i - Nodes_]);
    Real v = eval(f, real(at), 104);
    n.nodes++;
    if (mpfr_nan_p(v.v))
      return Split;
    double d = twoDoubles(v, y[i]);
    sign += mpfr_signbit(v.v) ? -1 : 1;
    over += std::abs(d) >= 0x1p130;
    under += std::abs(d) <= 0x1p-160;
    big = std::max(big, std::abs(d));
  }
  // Functions here that leave binary32 do so monotonically over a block.
  const bool constant = std::abs(sign) == Nodes_ + Checks;
  p.c[0] = sign < 0 ? -1 : 1;
  if (over == Nodes_ + Checks && constant)
    return Over;
  if (under == Nodes_ + Checks && constant)
    return Under;
  if (!(big < 0x1p400))
    return Split;
  for (int j = 0; j < Nodes_; j++) {
    c[j] = 0;
    for (int i = 0; i < Nodes_; i++)
      c[j] += fit.inverse[j][i] * y[i];
    p.c[j] = double(c[j]);
  }
  p.low = double(c[0] - p.c[0]);
  const double half = double(1u << (b - 1));
  for (int i = 0; i < Checks; i++) {
    __float128 t = (fit.check[i] - half) / half, v = c[Nodes_ - 1];
    for (int j = Nodes_ - 2; j >= 0; j--)
      v = v * t + c[j];
    if (size(v - y[Nodes_ + i]) > __float128(big) * 0x1p-54)
      return Split;
  }
  double sum = 0;
  for (int j = 1; j < Nodes_; j++)
    sum += std::abs(p.c[j]);
  p.margin = big * 0x1p-51 + sum * 0x1p-50;
  return Smooth;
}

static inline double value(const Poly &p, double t) {
  double v = p.c[Nodes_ - 1];
  for (int j = Nodes_ - 2; j > 0; j--)
    v = std::fma(v, t, p.c[j]);
  return p.c[0] + (p.low + v * t);
}

// Writes 1 for each result that both ends of the widened value confirm.
static void compare(const Poly &p, const uint32_t *got, uint8_t *same, uint32_t n) {
  const double half = n / 2.0;
  for (uint32_t i = 0; i < n; i++) {
    double v = value(p, (double(int32_t(i)) - half) / half);
    double e = p.margin + std::abs(v) * 0x1p-50;
    uint32_t lo = bits(float(v - e)), hi = bits(float(v + e));
    same[i] = (lo == got[i]) & (hi == got[i]);
  }
}

static void block(const Job &job, uint32_t w, int b) {
  const uint32_t n = 1u << b, a = w & 0x7fffffff;
  const uint32_t *got = job.got + (w - job.base);
  const Function f = job.f;
  if (a >= 0x7f800000) { // NaN, apart from one infinity
    for (uint32_t i = 0; i < n; i++)
      if ((w + i & 0x7fffffff) == 0x7f800000 || !isNaN(got[i]))
        judge(job, w + i);
      else
        job.n->signaling += !(got[i] & 0x400000);
    return;
  }
  const float first = real(w), last = real(w + n - 1);
  auto one = special(f, first), two = special(f, last);
  // Outside a domain both ends are NaN. A domain here is an interval, except
  // for the gamma functions, whose NaNs are isolated below 2^23.
  if (one && two && std::isnan(*one) && std::isnan(*two) &&
      (f != F_digammaf || a >= 0x4b000000)) {
    for (uint32_t i = 0; i < n; i++)
      if (!isNaN(got[i]))
        judge(job, w + i);
      else
        job.n->signaling += !(got[i] & 0x400000);
    return;
  }
  const bool bessel = f == F_j0f || f == F_j1f || f == F_y0f || f == F_y1f;
  if (bessel && a >= bits(float(Wave))) {
    const bool odd = f == F_j1f && (w >> 31), second = f == F_y0f || f == F_y1f;
    for (uint32_t i = 0; i < n; i++) {
      auto [v, e] = wave(f == F_j1f || f == F_y1f, real(a + i), second);
      v = odd ? -v : v;
      if (bits(float(v - e)) != got[i] || bits(float(v + e)) != got[i])
        judge(job, w + i);
    }
    return;
  }
  Poly p;
  Shape shape = one || two ? Split : cover(f, w, b, p, *job.n);
  if (shape == Split) {
    if (b == Smallest)
      for (uint32_t i = 0; i < n; i++)
        judge(job, w + i);
    else
      for (int i = 0, by = b >= Smallest + 2 ? 2 : 1; i < 1 << by; i++)
        block(job, w + (uint32_t(i) << (b - by)), b - by);
  } else if (shape == Smooth) {
    uint8_t same[1 << Bits];
    compare(p, got, same, n);
    for (uint32_t i = 0; i < n; i++)
      if (!same[i])
        judge(job, w + i);
  } else {
    uint32_t want = bits(float(p.c[0] * (shape == Over ? INFINITY : 0.)));
    for (uint32_t i = 0; i < n; i++)
      if (got[i] != want)
        judge(job, w + i);
  }
}

// ----------------------------------------------------------------- drivers

static bool nearest() {
  return fegetround() == FE_TONEAREST && !(_mm_getcsr() & 0xe040);
}

static struct {
  Function f;
  bool plant;
  uint32_t word, mask, end = 1u << (32 - Bits);
  std::atomic<uint32_t> next;
  std::atomic<uint64_t> inputs, wrong, unknown, slow, nodes, signaling;
} sweep;

static void *sweepWork(void *) {
  if (!nearest())
    return &sweep;
  static thread_local uint32_t got[1 << Bits];
  for (uint32_t chunk; (chunk = sweep.next++) < sweep.end;) {
    const uint32_t base = chunk << Bits;
    for (uint32_t i = 0; i < 1u << Bits; i++)
      got[i] = bits(candidate(sweep.f, real(base + i)));
    if (sweep.plant)
      got[sweep.word - base] ^= sweep.mask;
    Tally n;
    block({sweep.f, got, base, &n}, base, Bits);
    sweep.inputs += 1u << Bits;
    sweep.wrong += n.wrong;
    sweep.unknown += n.unknown;
    sweep.slow += n.slow;
    sweep.nodes += n.nodes;
    sweep.signaling += n.signaling;
  }
  mpfr_free_cache();
  return nullptr;
}

// Deterministic words: all binades of both signs, then hashed words.
static uint32_t sample(uint32_t i) {
  uint64_t z = (i + 1) * 0x9e3779b97f4a7c15u;
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
  z = (z ^ z >> 27) * 0x94d049bb133111ebu;
  return uint32_t(z ^ z >> 31);
}
static struct {
  uint32_t count;
  std::atomic<uint32_t> next;
  std::atomic<int> failed;
  double lost[Count], poly[Count], direct[Count]; // Worst, under a lock.
  pthread_mutex_t lock;
} study;

// For each function: the bits lost by eval at 104 bits against 1,024 bits,
// and the largest error of the two fast paths as a share of their margins.
static void *checkWork(void *) {
  if (!nearest())
    return &study;
  for (uint32_t id; (id = study.next++) < uint32_t(Count) * 64;) {
    const Function f = Function(id / 64);
    if (!covered(f))
      continue;
    double lost = 0, poly = 0, direct = 0;
    for (uint32_t i = id % 64; i < study.count; i += 64) {
      const uint32_t w = sample(i), a = w & 0x7fffffff;
      const float x = real(w);
      if (special(f, x))
        continue;
      Real v = eval(f, x, 104), good = eval(f, x, 1024);
      if (mpfr_nan_p(v.v) || mpfr_nan_p(good.v)) {
        fprintf(stderr, "%s x=%08x gives NaN\n", names[f], w);
        study.failed = 1;
        continue;
      }
      Precise more(1100);
      auto distance = [&](const Real &u) {
        return mpfr_get_d(one<mpfr_abs>(u - good).v, MPFR_RNDN);
      };
      double size = std::abs(mpfr_get_d(good.v, MPFR_RNDN));
      if (std::isfinite(size) && size > 0x1p-400) {
        double e = distance(v) / size;
        lost = std::max(lost, e ? 104 + std::log2(e) : 0);
      }
      const bool j = f == F_j0f || f == F_j1f, y = f == F_y0f || f == F_y1f;
      if ((j || y) && a >= bits(float(Wave))) {
        auto [got, e] = wave(f == F_j1f || f == F_y1f, real(a), y);
        if (f == F_j1f && (w >> 31))
          got = -got;
        direct = std::max(direct, distance(Real(got)) / e);
        continue;
      }
      for (int b = Bits; b >= Smallest; b--) {
        const uint32_t base = w >> b << b;
        Poly p;
        Tally n;
        if (special(f, real(base)) || special(f, real(base + (1u << b) - 1)))
          continue;
        Shape s = cover(f, base, b, p, n);
        if (s == Split)
          continue;
        if (s == Smooth) {
          const double half = double(1u << (b - 1));
          double got = value(p, (double(w - base) - half) / half);
          double e = p.margin + std::abs(got) * 0x1p-50;
          poly = std::max(poly, distance(Real(got)) / e);
        }
        break;
      }
    }
    pthread_mutex_lock(&study.lock);
    study.lost[f] = std::max(study.lost[f], lost);
    study.poly[f] = std::max(study.poly[f], poly);
    study.direct[f] = std::max(study.direct[f], direct);
    pthread_mutex_unlock(&study.lock);
  }
  mpfr_free_cache();
  return nullptr;
}

static void run(void *(*work)(void *), int threads) {
  static SweepThread pool[256];
  if (threads < 1 || threads > 256)
    std::exit(2);
  for (int t = 0; t < threads; t++)
    sweep_start(&pool[t], work, nullptr);
  for (int t = 0; t < threads; t++)
    sweep_join(&pool[t]);
}

static int lookup(const char *name) {
  for (int i = 0; i < Count; i++)
    if (!strcmp(name, names[i]))
      return i;
  return Count;
}

int main(int argc, char **argv) {
  prepare();
  const char *mode = argc > 1 ? argv[1] : "";
  if (!strcmp(mode, "words") && argc <= 3) {
    const uint32_t mask = argc > 2 ? uint32_t(strtoul(argv[2], nullptr, 16)) : 0;
    char name[64];
    uint32_t w;
    uint64_t n = 0, wrong = 0, unknown = 0;
    while (scanf("%63s %" SCNx32, name, &w) == 2) {
      Function f = Function(lookup(name));
      if (f == Count)
        return 2;
      if (!covered(f))
        continue;
      uint32_t got = bits(candidate(f, real(w))) ^ mask;
      auto want = decide(f, real(w));
      n++;
      if (!want || (isNaN(bits(*want)) ? !isNaN(got) : got != bits(*want))) {
        (want ? wrong : unknown)++;
        printf("%s %08x got=%08x want=%08x%s\n", name, w, got, want ? bits(*want) : 0,
               want ? "" : " unresolved");
      }
    }
    printf("checked=%" PRIu64 " wrong=%" PRIu64 " unresolved=%" PRIu64 "\n", n, wrong,
           unknown);
    return !n || wrong || unknown || !feof(stdin);
  }
  if (!strcmp(mode, "check") && argc == 4) {
    study.count = uint32_t(atoi(argv[2]));
    pthread_mutex_init(&study.lock, nullptr);
    run(checkWork, atoi(argv[3]));
    int bad = study.failed;
    for (int f = 0; f < Count; f++)
      if (covered(Function(f))) {
        printf("%s samples=%" PRIu32 " lost_bits=%.1f polynomial=%.3f wave=%.3f\n",
               names[f], study.count, study.lost[f], study.poly[f], study.direct[f]);
        // decide() spends half its bits on the margin, and cover() relies on
        // about 54 of the 104 + 40 it asks for.
        bad |= study.lost[f] > 40 || study.poly[f] > 0.5 || study.direct[f] > 0.5;
      }
    return bad;
  }
  if (!strcmp(mode, "sweep") && argc >= 4 && argc <= 6) {
    sweep.f = Function(lookup(argv[3]));
    if (!covered(sweep.f))
      return 2;
    sweep.plant = argc > 4;
    sweep.word = argc > 4 ? uint32_t(strtoul(argv[4], nullptr, 16)) : 0;
    sweep.mask = argc > 5 ? uint32_t(strtoul(argv[5], nullptr, 16)) : 1;
    if (sweep.plant) {
      sweep.next = sweep.word >> Bits;
      sweep.end = sweep.next + 1;
    }
    run(sweepWork, atoi(argv[2]));
    printf("%s inputs=%" PRIu64 " wrong=%" PRIu64 " unresolved=%" PRIu64
           " signaling=%" PRIu64 " mpfr=%" PRIu64 " nodes=%" PRIu64 "\n",
           names[sweep.f], sweep.inputs.load(), sweep.wrong.load(),
           sweep.unknown.load(), sweep.signaling.load(), sweep.slow.load(),
           sweep.nodes.load());
    const uint64_t all = sweep.plant ? 1ull << Bits : 1ull << 32;
    return sweep.inputs != all || sweep.wrong || sweep.unknown || sweep.signaling;
  }
  fprintf(stderr, "see the comment at the top of second.cpp\n");
  return 2;
}
