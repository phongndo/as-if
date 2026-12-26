// Compare the scalar core with the second reference in second.h.
//
// A full sweep cannot call MPFR 2^32 times. Consecutive binary32 words are
// equally spaced, so each block of them is covered by one polynomial through
// MPFR values at some of its words, checked at others and split when a check
// fails. A result counts as equal only if the polynomial value, widened by its
// margin, rounds to the candidate's word at both ends. Other paths handle
// extreme values, special cases and the Bessel tail, or evaluate the formula
// at 160 to 5,120 bits. The margins are empirical. Count each route.
//
// use: second words [MASK] < (function hexword) ...   compare and report
//      second midpoints < (function x candidate) ...  signs at rounding boundaries
//      second check COUNT THREADS                      measure the margins
//      second sweep THREADS FUNCTION [WORD [MASK]]     all inputs of a function
//      second fault NAME                             negative control
// MASK, 1 by default, plants an error: it is xored into the candidate's result
// for every row of `words`, or for the input WORD of a sweep, which then covers
// only the block of 2^16 inputs around WORD.
#include "second.h"
#include "second_bounds.h"
#include "../sweep_threads.h"
#include <atomic>
#include <bit>
#include <charconv>
#include <cfenv>
#include <cinttypes>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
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

static std::optional<float> formulaResult(Function f, float x) {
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

static std::optional<float> decide(Function f, float x) {
  if (auto r = special(f, x))
    return r;
  return formulaResult(f, x);
}

// Fault modes operate on a single chunk or on a small margin sample.
// Use the same loops as the full run. An unvisited word can otherwise
// look exactly like a successful comparison.
enum Fault {
  Clean,
  OmitInput,
  RepeatInput,
  OmitTest,
  RepeatTest,
  OmitFit,
  OmitSample,
  NonfiniteMargin,
  RepeatChunk,
  SharedNode,
  RepeatSample,
  Faults
};
static Fault fault;

[[noreturn]] static void incomplete(const char *why) {
  fprintf(stderr, "Incomplete second reference (%s)\n", why);
  fflush(stderr);
  std::_Exit(1);
}

// ----------------------------------------------- Bessel functions at large x

// Truncate the MPFR approximation to frac(2^k / (2 pi)) to 128 bits.
// The integer multiplication modulo 2^128 is exact for this table.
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

static int nextBits(int b) { return b - (b >= Smallest + 2 ? 2 : 1); }

// At 32 words the rounded outer nodes are the endpoints. The old check
// positions there repeated three nodes and left just one independent test.
static void holdout(Fit &fit, int i, uint32_t preferred, uint32_t n) {
  auto unused = [&](uint32_t w) {
    for (uint32_t node : fit.at)
      if (w == node)
        return false;
    for (int j = 0; j < i; ++j)
      if (w == fit.check[j])
        return false;
    return true;
  };
  for (uint32_t d = 0; d < n; ++d) {
    if (preferred >= d && unused(preferred - d)) {
      fit.check[i] = preferred - d;
      break;
    }
    if (preferred + d < n && unused(preferred + d)) {
      fit.check[i] = preferred + d;
      break;
    }
  }
  if (fault == SharedNode && n == 32 && !i)
    fit.check[i] = fit.at[0];
  if (fit.check[i] >= n || !unused(fit.check[i]))
    incomplete("repeated interpolation node");
}

static void prepare() {
  waveTables();
  for (int b = Bits; b >= Smallest; b = nextBits(b)) {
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
    for (int i = 0; i < Checks; ++i)
      holdout(fit, i, check[i], n);
  }
}

enum Route { Formula, Special, NaNBlock, Interpolation, Extreme, PhaseWave, Routes };
struct Tally {
  uint64_t inputs = 0, wrong = 0, unknown = 0, nodes = 0, signaling = 0;
  uint64_t route[Routes] = {}, raw = 0, quiet = 0;
};
struct Job {
  Function f;
  const uint32_t *got; // The candidate's words for a whole block.
  uint32_t base;       // The block's first word.
  Tally *n;

  void finish(uint32_t w, Route route) const {
    if (n->inputs >= (1u << Bits) || w != base + n->inputs)
      incomplete("comparison order");
    const uint32_t output = got[w - base];
    n->raw += output;
    if (isNaN(output)) {
      if (output & 0x400000)
        ++n->quiet;
      else
        ++n->signaling;
    }
    ++n->route[route];
    ++n->inputs;
  }
};

static void judge(const Job &job, uint32_t w) {
  uint32_t got = job.got[w - job.base];
  auto want = special(job.f, real(w));
  Route route = want ? Special : Formula;
  if (!want)
    want = formulaResult(job.f, real(w));
  if (!want) {
    if (!job.n->unknown++)
      fprintf(stderr, "%s x=%08x unresolved got=%08x\n", names[job.f], w, got);
  } else if (isNaN(bits(*want)) ? !isNaN(got) : got != bits(*want)) {
    if (!job.n->wrong++)
      fprintf(stderr, "%s x=%08x got=%08x want=%08x\n", names[job.f], w, got, bits(*want));
  }
  job.finish(w, route);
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
    if (fault == OmitFit && i + 1 == n)
      continue;
    same[i] = (lo == got[i]) & (hi == got[i]);
  }
}

static void block(const Job &job, uint32_t w, int b) {
  const uint32_t n = 1u << b, a = w & 0x7fffffff;
  const uint32_t *got = job.got + (w - job.base);
  const Function f = job.f;
  if (a >= 0x7f800000) { // NaN, apart from one infinity
    for (uint32_t i = 0; i < n; i++)
      if (((w + i) & 0x7fffffff) == 0x7f800000 || !isNaN(got[i]))
        judge(job, w + i);
      else
        job.finish(w + i, NaNBlock);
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
        job.finish(w + i, NaNBlock);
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
      else
        job.finish(w + i, PhaseWave);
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
      for (int i = 0; i < 1 << (b - nextBits(b)); i++)
        block(job, w + (uint32_t(i) << nextBits(b)), nextBits(b));
  } else if (shape == Smooth) {
    uint8_t same[1 << Bits];
    memset(same, 2, n); // Distinguish an unwritten lane from either verdict.
    compare(p, got, same, n);
    for (uint32_t i = 0; i < n; i++) {
      if (same[i] > 1)
        incomplete("unwritten polynomial verdict");
      if (!same[i])
        judge(job, w + i);
      else
        job.finish(w + i, Interpolation);
    }
  } else {
    uint32_t want = bits(float(p.c[0] * (shape == Over ? INFINITY : 0.)));
    for (uint32_t i = 0; i < n; i++)
      if (got[i] != want)
        judge(job, w + i);
      else
        job.finish(w + i, Extreme);
  }
}

// ----------------------------------------------------------------- drivers

static bool nearest() {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

static struct {
  Function f;
  bool plant;
  uint32_t word, mask, end = 1u << (32 - Bits);
  std::atomic<uint32_t> next;
  std::atomic<uint64_t> inputs, wrong, unknown, nodes, signaling, route[Routes];
  std::atomic<uint64_t> raw[64], quiet;
  std::atomic<uint64_t> boundsCount, rejected, ties, positive, negative;
  std::atomic<bool> completed[1u << (32 - Bits)];
} sweep;

// Compare all ordinary inputs of the six algebraic functions again,
// independently of the reference's route or the polynomial verdict.
// Keep the count and the two tie witnesses separate from the route sum.
static void checkBounds(Function f, uint32_t base, const uint32_t *got) {
  // The least positive subnormal is ordinary for all six functions.
  if (!bounds::applies(f, 1))
    return;
  uint32_t tested = 0, rejected = 0;
  for (uint32_t i = 0; i < 1u << Bits; ++i) {
    const uint32_t w = base + i;
    if (!bounds::applies(f, w))
      continue;
    ++tested;
    if ((got[i] & 0x7fffffff) >= 0x7f800000) {
      ++rejected;
      continue;
    }
    const auto v = bounds::decide(f, w, got[i]);
    if (!v.accept)
      ++rejected;
    else if (!v.lower || !v.upper) {
      ++sweep.ties;
      (w >> 31 ? sweep.negative : sweep.positive) |= w;
    }
  }
  sweep.boundsCount += tested;
  sweep.rejected += rejected;
}

static void *sweepWork(void *) {
  if (!nearest())
    return &sweep;
  static thread_local uint32_t got[1 << Bits];
  for (uint32_t chunk; (chunk = sweep.next++) < sweep.end;) {
    const uint32_t base = chunk << Bits;
    uint32_t calls = 0;
    for (uint32_t i = 0; i < 1u << Bits; i++) {
      if (fault == OmitInput && i + 1 == (1u << Bits))
        continue;
      float x = real(base + i - (fault == RepeatInput && i == 1));
      if (bits(x) != base + calls)
        incomplete("argument order");
      got[i] = bits(candidate(sweep.f, x));
      ++calls;
    }
    if (calls != (1u << Bits))
      incomplete("missing candidate");
    if (sweep.plant)
      got[sweep.word - base] ^= sweep.mask;
    Tally n;
    Job job{sweep.f, got, base, &n};
    if (fault != OmitTest)
      block(job, base, Bits);
    if (fault == RepeatTest)
      judge(job, base);
    if (n.inputs != calls)
      incomplete("missing comparison");
    checkBounds(sweep.f, base, got);
    if (sweep.completed[chunk].exchange(true))
      incomplete("duplicate chunk");
    if (!nearest())
      incomplete("floating-point mode");
    sweep.raw[base >> 26] += n.raw;
    sweep.quiet += n.quiet;
    sweep.inputs += n.inputs;
    sweep.wrong += n.wrong;
    sweep.unknown += n.unknown;
    for (int r = 0; r < Routes; ++r)
      sweep.route[r] += n.route[r];
    sweep.nodes += n.nodes;
    sweep.signaling += n.signaling;
  }
  mpfr_free_cache();
  return nullptr;
}

// One deterministic set shared by all functions. SplitMix64, low 32 bits.
static uint32_t sample(uint32_t i) {
  uint64_t z = (i + 1) * 0x9e3779b97f4a7c15u;
  z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
  z = (z ^ z >> 27) * 0x94d049bb133111ebu;
  return uint32_t(z ^ z >> 31);
}
struct Peak {
  uint32_t count = 0, first = 0;
  double worst = 0;

  void add(double value, uint32_t w, uint32_t n = 1) {
    if (!n)
      return;
    if (!std::isfinite(value) || value < 0)
      incomplete("invalid margin");
    if (!count || value > worst || (value == worst && w < first)) {
      worst = value;
      first = w;
    }
    count += n;
  }

  void merge(const Peak &other) { add(other.worst, other.first, other.count); }

  void report(const char *label) const {
    printf(" %s=%" PRIu32 ",%a,%08x", label, count, worst, first);
  }
};

struct Sample {
  uint32_t visited = 0, special = 0, extreme = 0, split = 0;
  uint64_t words = 0, ordered = 0;
  Peak lost, poly, direct;

  void merge(const Sample &row) {
    visited += row.visited;
    words += row.words;
    ordered += row.ordered;
    special += row.special;
    extreme += row.extreme;
    split += row.split;
    lost.merge(row.lost);
    poly.merge(row.poly);
    direct.merge(row.direct);
  }
};

constexpr uint32_t Lanes = 64;
static struct {
  uint32_t count;
  std::atomic<uint32_t> next;
  Sample rows[Count][Lanes];
} study;

static bool agrees(uint32_t got, float want) {
  return isNaN(bits(want)) ? isNaN(got) && (got & 0x400000) : bits(want) == got;
}

static void checkSample(Function f, uint32_t w, Sample &row, uint32_t lane) {
  const uint32_t index = lane + row.visited * Lanes;
  if (w != sample(index))
    incomplete("sample word");
  ++row.visited;
  row.words += w;
  row.ordered += uint64_t(w) * (index + 1);
  const uint32_t a = w & 0x7fffffff;
  const float x = real(w);
  uint32_t got = bits(candidate(f, x));
  if (auto limit = special(f, x)) {
    if (!agrees(got, *limit))
      incomplete("special sample");
    ++row.special;
    return;
  }
  Real v = eval(f, x, 104), good = eval(f, x, 1024);
  if (mpfr_nan_p(v.v) || mpfr_nan_p(good.v) ||
      !agrees(got, mpfr_get_flt(good.v, MPFR_RNDN))) {
    fprintf(stderr, "%s x=%08x got=%08x fails high precision check\n", names[f], w, got);
    incomplete("formula sample");
  }
  Precise more(1100);
  auto distance = [&](const Real &u) {
    return mpfr_get_d(one<mpfr_abs>(u - good).v, MPFR_RNDN);
  };
  // A diagnostic for agreement between these evaluations only. They
  // share identities, far tails and, for algebraic results, a fixed grid.
  double size = std::abs(mpfr_get_d(good.v, MPFR_RNDN));
  if (std::isfinite(size) && size > 0x1p-400) {
    double e = distance(v) / size;
    row.lost.add(e ? std::max(104 + std::log2(e), 0.) : 0., w);
  }
  const bool j = f == F_j0f || f == F_j1f, y = f == F_y0f || f == F_y1f;
  if ((j || y) && a >= bits(float(Wave))) {
    auto [approx, e] = wave(f == F_j1f || f == F_y1f, real(a), y);
    if (f == F_j1f && (w >> 31))
      approx = -approx;
    row.direct.add(distance(Real(approx)) / e, w);
    return;
  }
  for (int b = Bits; b >= Smallest; b = nextBits(b)) {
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
      double approx = value(p, (double(w - base) - half) / half);
      double e = p.margin + std::abs(approx) * 0x1p-50;
      row.poly.add(fault == NonfiniteMargin ? NAN : distance(Real(approx)) / e, w);
    } else {
      if (got != bits(float(p.c[0] * (s == Over ? INFINITY : 0.))))
        incomplete("extreme sample");
      ++row.extreme;
    }
    return;
  }
  ++row.split;
}

static void *checkWork(void *) {
  if (!nearest())
    return &study;
  for (uint32_t id; (id = study.next++) < uint32_t(Count) * Lanes;) {
    const Function f = Function(id / Lanes);
    if (!covered(f))
      continue;
    const uint32_t lane = id % Lanes;
    Sample &row = study.rows[f][lane];
    for (uint32_t i = lane; i < study.count; i += Lanes) {
      if (fault == OmitSample && !i)
        continue;
      if (i != lane + row.visited * Lanes)
        incomplete("sample order");
      checkSample(f, sample(fault == RepeatSample && i == 1 ? 0 : i), row, lane);
    }
  }
  mpfr_free_cache();
  return nearest() ? nullptr : &study;
}

static void run(void *(*work)(void *), unsigned threads) {
  static SweepThread pool[256];
  if (threads < 1 || threads > 256)
    std::exit(2);
  if (threads > 1 && !mpfr_buildopt_tls_p())
    incomplete("thread-local MPFR required");
  for (unsigned t = 0; t < threads; t++)
    sweep_start(&pool[t], work, nullptr);
  for (unsigned t = 0; t < threads; t++)
    sweep_join(&pool[t]);
}

static int lookup(const char *name) {
  for (int i = 0; i < Count; i++)
    if (!strcmp(name, names[i]))
      return i;
  return Count;
}

static int studyMargins(uint32_t count, unsigned threads) {
  study.count = count;
  run(checkWork, threads);
  for (int f = 0; f < Count; ++f) {
    if (!covered(Function(f)))
      continue;
    Sample s;
    for (uint32_t lane = 0; lane < Lanes; ++lane) {
      const Sample &row = study.rows[f][lane];
      if (row.visited != (count + Lanes - 1 - lane) / Lanes)
        incomplete("missing sample");
      s.merge(row);
    }
    if (s.visited != count ||
        s.special + s.poly.count + s.direct.count + s.extreme + s.split != count)
      incomplete("sample accounting");
    printf("%s samples=%u special=%u extreme=%u split=%u", names[f], s.visited, s.special,
           s.extreme, s.split);
    printf(" words=%016" PRIx64 " ordered=%016" PRIx64, s.words, s.ordered);
    s.lost.report("precision_delta");
    s.poly.report("polynomial");
    s.direct.report("wave");
    printf("\n");
    if (s.lost.worst > 40 || s.poly.worst > 0.5 || s.direct.worst > 0.5)
      return 1;
  }
  return 0;
}

static uint32_t wordAt(const char *p) {
  uint32_t w;
  auto r = std::from_chars(p, p + 8, w, 16);
  if (r.ec != std::errc() || r.ptr != p + 8)
    incomplete("word record");
  return w;
}

static int compareWords(uint32_t mask, bool boundaries) {
  uint64_t n = 0, wrong = 0, unknown = 0;
  std::string line;
  while (std::getline(std::cin, line)) {
    const auto i = line.find(' ');
    if (i == std::string::npos || line.size() != i + (boundaries ? 18 : 9) ||
        line.find('\0') != std::string::npos || (boundaries && line[i + 9] != ' '))
      incomplete("word record");
    line[i] = '\0';
    const char *name = line.c_str();
    const auto f = Function(lookup(name));
    if (!covered(f))
      return 2;
    const uint32_t w = wordAt(name + i + 1);
    if (boundaries) {
      const uint32_t got = wordAt(name + i + 10);
      printf("%s %08x %08x ", name, w, got);
      if (!bounds::applies(f, w))
        puts("outside");
      else if ((got & 0x7fffffff) >= 0x7f800000)
        puts("nonfinite");
      else {
        const auto v = bounds::decide(f, w, got);
        printf("lower=%d upper=%d accept=%d\n", v.lower, v.upper, v.accept);
      }
      ++n;
      continue;
    }
    uint32_t got = bits(candidate(f, real(w))) ^ mask;
    auto want = decide(f, real(w));
    n++;
    if (!want || !agrees(got, *want)) {
      (want ? wrong : unknown)++;
      printf("%s %08x got=%08x want=%08x%s\n", name, w, got, want ? bits(*want) : 0,
             want ? "" : " unresolved");
    }
  }
  if (std::cin.bad() || !std::cin.eof() || !n)
    incomplete("word record");
  if (boundaries)
    return 0;
  printf("checked=%" PRIu64 " wrong=%" PRIu64 " unresolved=%" PRIu64 "\n", n, wrong,
         unknown);
  return wrong || unknown || !nearest();
}

static int compareRange(unsigned threads) {
  uint32_t first = sweep.plant ? sweep.word >> Bits : 0;
  sweep.next = first;
  if (sweep.plant)
    sweep.end = first + 1;
  if (fault == RepeatChunk)
    sweep.completed[first] = true;
  run(sweepWork, threads);
  for (uint32_t i = first; i < sweep.end; ++i)
    if (!sweep.completed[i])
      incomplete("missing chunk");
  uint64_t routes = 0;
  for (auto &counter : sweep.route)
    routes += counter.load();
  if (routes != sweep.inputs)
    incomplete("route accounting");
  printf("%s inputs=%" PRIu64 " wrong=%" PRIu64 " unresolved=%" PRIu64 " signaling=%" PRIu64
         " formula=%" PRIu64 " nodes=%" PRIu64 " special=%" PRIu64 " nan_block=%" PRIu64
         " polynomial=%" PRIu64 " extreme=%" PRIu64 " wave=%" PRIu64,
         names[sweep.f], sweep.inputs.load(), sweep.wrong.load(), sweep.unknown.load(),
         sweep.signaling.load(), sweep.route[Formula].load(), sweep.nodes.load(),
         sweep.route[Special].load(), sweep.route[NaNBlock].load(),
         sweep.route[Interpolation].load(), sweep.route[Extreme].load(),
         sweep.route[PhaseWave].load());
  printf(" boundaries=%" PRIu64 " rejected=%" PRIu64 " ties=%" PRIu64
         " tie_positive=%" PRIu64 " tie_negative=%" PRIu64,
         sweep.boundsCount.load(), sweep.rejected.load(), sweep.ties.load(),
         sweep.positive.load(), sweep.negative.load());
  if (!sweep.plant) {
    printf(" quiet=%" PRIu64 " raw=", sweep.quiet.load());
    for (auto &sum : sweep.raw)
      printf("%016" PRIx64, sum.load());
  }
  printf("\n");
  const uint64_t all = sweep.plant ? 1ull << Bits : 1ull << 32;
  return sweep.inputs != all || sweep.wrong || sweep.unknown || sweep.signaling || sweep.rejected;
}

static unsigned number(const char *text, int radix = 10) {
  unsigned n;
  const char *end = text + strlen(text);
  auto result = std::from_chars(text, end, n, radix);
  if (result.ec != std::errc() || result.ptr != end)
    std::exit(2);
  return n;
}

int main(int argc, char **argv) {
  const char *mode = argc > 1 ? argv[1] : "";
  if (!nearest())
    incomplete("floating-point mode");
  if (!strcmp(mode, "fault") && argc == 3) {
    static const char *const modes[] = {"input",  "repeat",    "omit",  "duplicate", "fit",
                                        "sample", "nonfinite", "chunk", "node", "resample"};
    static_assert(sizeof modes / sizeof modes[0] == Faults - 1);
    for (unsigned i = 0; i < Faults - 1; ++i)
      if (!strcmp(argv[2], modes[i]))
        fault = Fault(i + 1);
    if (!fault)
      return 2;
    prepare();
    if (fault == OmitSample || fault == RepeatSample || fault == NonfiniteMargin)
      return studyMargins(fault == OmitSample ? 1 : 64, 1);
    sweep.f = F_sigmoidf;
    sweep.plant = true;
    sweep.word = 0x3f800000;
    return compareRange(1);
  }
  if (!strcmp(mode, "words") && argc <= 3)
    return compareWords(argc > 2 ? number(argv[2], 16) : 0, false);
  if (!strcmp(mode, "midpoints") && argc == 2)
    return compareWords(0, true);
  prepare();
  if (!strcmp(mode, "check") && argc == 4) {
    const uint32_t count = number(argv[2]);
    if (!count || count > UINT32_MAX - Lanes)
      return 2;
    return studyMargins(count, number(argv[3]));
  }
  if (!strcmp(mode, "sweep") && argc >= 4 && argc <= 6) {
    sweep.f = Function(lookup(argv[3]));
    if (!covered(sweep.f))
      return 2;
    sweep.plant = argc > 4;
    sweep.word = argc > 4 ? number(argv[4], 16) : 0;
    sweep.mask = argc > 5 ? number(argv[5], 16) : 1;
    return compareRange(number(argv[2]));
  }
  fprintf(stderr, "see the comment at the top of second.cpp\n");
  return 2;
}
