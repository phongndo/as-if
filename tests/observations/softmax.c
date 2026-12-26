/* Least maximizing index of finite binary32 logits after serial softmax.
 * Compare two distinct references, division and rounded reciprocal scaling.
 * --all visits shifted arguments including both zeros and -infinity.
 * --rows exchanges binary arrays with softmax_row.py. The C reference
 * shares the repository exponential with the direct fallback. */
#include "../../kernels/x86_64/math_core_cr.h"
#include "../sweep_threads.h"
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdbool.h>
#ifdef __SSE__
#include <xmmintrin.h>
#endif

#ifdef __FAST_MATH__
#error "softmax requires individual binary32 operations"
#endif
_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
                   FLT_MIN_EXP == -125 && FLT_MAX_EXP == 128 &&
                   FLT_EVAL_METHOD == 0,
               "requires binary32 evaluation");

enum {
  Half = 0x3f000000,
  One = 0x3f800000,
  Domain = 0x7f800002,
  Threads = 256
};
static const float G0 = 0x1p-25f, G1 = 0x1.8p-24f;
static const uint32_t cuts[] = {0x33000000, 0x33c00000, 0x34200000, 0x34600001,
                                0x34900001, 0x34b00001, 0x34d00002, 0x34f00003};
enum { CutCount = sizeof cuts / sizeof *cuts };

static void require(bool ok, const char *msg) {
  if (!ok) {
    fprintf(stderr, "softmax: %s\n", msg);
    exit(EXIT_FAILURE);
  }
}

static void environment(void) {
  require(fegetround() == FE_TONEAREST, "requires nearest-even");
#ifdef __SSE__
  require((_mm_getcsr() & 0xffc0u) == 0x1f80u,
          "requires nearest-even, masked exceptions and gradual underflow");
#endif
  volatile float tiny = asif_mc_u2f(1);
  require(asif_mc_f2u(tiny + tiny) == 2, "requires gradual underflow");
}

typedef enum { Invalid, Accepted, PairOnly, Search, Serial } Path;
typedef struct {
  Path path;
  size_t peak, winner;
  float sum; // Zero when the decision does not evaluate the denominator.
} Decision;

/* PeakTest.guard and Reciprocal.guard take an actual maximizing word and
 * the first numerical index. Keep the original sign on a zero tie. The
 * callback lets the test count evaluations on the fallback path. */
static Decision decide_row(const float *x, size_t n, bool scaled,
                           float (*weight)(float)) {
  if (!n || !x)
    return (Decision){0};
  size_t k = 0;
  for (size_t i = 0; i < n; ++i) {
    if (!isfinite(x[i]))
      return (Decision){0};
    if (x[i] > x[k])
      k = i;
  }
  float m = x[k], radius = scaled || n == 2 ? 0.5f : 1.0f;
  if (k == 0 || m <= -radius || m > radius)
    return (Decision){Accepted, k, k, 0};
  if (n == 2)
    return (Decision){PairOnly, k, x[1] - x[0] > G0, 0};

  // The peak qualifies for both cuts. Only earlier positions can win.
  size_t wide = k, narrow = k;
  for (size_t i = 0; i < k; ++i) {
    float gap = m - x[i];
    if (!scaled && wide == k && gap <= G1)
      wide = i;
    if (gap <= G0) {
      narrow = i;
      break;
    }
  }
  if (scaled || wide == narrow)
    return (Decision){Search, k, narrow, 0};

  // Direct division needs the serial sum in the ambiguous case. Include
  // every suffix term even after finding both candidate indices.
  float d = 0;
  for (size_t i = 0; i < n; ++i)
    d += weight(x[i] - m);
  bool ties = 0x1.fffffep-1f / d == 1.0f / d;
  return (Decision){Serial, k, ties ? wide : narrow, d};
}

// Only the serial test driver calls the instrumented decision procedure.
static size_t calls;
static float counted_exp(float z) {
  ++calls;
  return as_if_expf_cr(z);
}

static Decision verify(const float *x, size_t n, bool scaled, size_t k,
                       size_t winner, bool disagree, float d) {
  // Independently classify the guard using sign and magnitude bits.
  uint32_t p = asif_mc_f2u(x[k]), limit = scaled || n == 2 ? Half : One;
  bool safe = !k || (p >> 31 ? (p & 0x7fffffff) >= limit : p > limit);
  Path expected = safe                  ? Accepted
                  : n == 2              ? PairOnly
                  : scaled || !disagree ? Search
                                        : Serial;
  calls = 0;
  Decision a = decide_row(x, n, scaled, counted_exp);
  if (a.peak != k || a.winner != winner || a.path != expected ||
      calls != (expected == Serial ? n : 0) ||
      asif_mc_f2u(a.sum) != (expected == Serial ? asif_mc_f2u(d) : 0)) {
    fprintf(stderr,
            "softmax row n=%zu scaled=%d peak=%08x k=%zu/%zu "
            "winner=%zu/%zu path=%d/%d exp=%zu sum=%08x ref=%08x\n",
            n, scaled, p, a.peak, k, a.winner, winner, a.path, expected, calls,
            asif_mc_f2u(a.sum), asif_mc_f2u(d));
    exit(EXIT_FAILURE);
  }
  return a;
}

typedef struct {
  float p, q;
} Pair;

/* Keep the two divisions separate from the exponential's early return of 1. */
static __attribute__((noinline)) Pair normalize(float a, float b) {
  float d = a + b;
  return (Pair){a / d, b / d};
}

static __attribute__((noinline)) Pair scale(float a, float b) {
  float r = 1.0f / (a + b);
  return (Pair){a * r, b * r};
}

static bool matches(Pair v, float gap) {
  return 0 <= v.p && v.p <= 1 && 0 <= v.q && v.q <= 1 &&
         (v.p < v.q) == (gap > G0) && (v.q < v.p) == (gap < -G0) &&
         (v.p != v.q || v.p == 0.5f);
}

static unsigned pairs;

static Pair check_pair(uint32_t u, uint32_t v) {
  float x = asif_mc_u2f(u), y = asif_mc_u2f(v);
  require(isfinite(x) && isfinite(y), "nonfinite logit");
  float peak = x < y ? y : x;
  float a = as_if_expf_cr(x - peak), b = as_if_expf_cr(y - peak);
  Pair out = normalize(a, b), scaled = scale(a, b);
  float gap = y - x; // May overflow for finite inputs.
  if (!matches(out, gap) || !matches(scaled, gap)) {
    fprintf(stderr,
            "softmax pair %08x %08x gap=%08x direct=%08x,%08x "
            "scaled=%08x,%08x\n",
            u, v, asif_mc_f2u(gap), asif_mc_f2u(out.p), asif_mc_f2u(out.q),
            asif_mc_f2u(scaled.p), asif_mc_f2u(scaled.q));
    exit(EXIT_FAILURE);
  }
  float input[] = {x, y};
  verify(input, 2, false, x < y, out.p < out.q, false, a + b);
  verify(input, 2, true, x < y, scaled.p < scaled.q, false, a + b);
  pairs++;
  return out;
}

typedef struct {
  uint32_t weight;
  unsigned band;
  bool second;
} Gap;

static Gap check_gap(float shifted) {
  float a = as_if_expf_cr(shifted);
  uint32_t word = asif_mc_f2u(a);
  Pair v = normalize(a, 1.0f), scaled = scale(a, 1.0f);
  // The interval of the observed weight determines all eight comparisons.
  uint32_t gap = asif_mc_f2u(shifted) & 0x7fffffff;
  unsigned band = word < One - CutCount || word > One ? CutCount : One - word;
  if (word > One || (band && gap <= cuts[band - 1]) ||
      (band < CutCount && gap > cuts[band]) ||
      (word >= One - 1) != (shifted >= -G1) || !matches(v, -shifted) ||
      !matches(scaled, -shifted)) {
    fprintf(stderr,
            "softmax shift=%08x exp=%08x direct=%08x,%08x scaled=%08x,%08x\n",
            asif_mc_f2u(shifted), word, asif_mc_f2u(v.p), asif_mc_f2u(v.q),
            asif_mc_f2u(scaled.p), asif_mc_f2u(scaled.q));
    exit(EXIT_FAILURE);
  }
  return (Gap){word, band, v.p < v.q};
}

static uint32_t finite_word(void) {
  static uint32_t x = 0x6a09e667;
  do {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
  } while ((x & 0x7fffffffu) >= 0x7f800000u);
  return x;
}

static void sample(void) {
  static const struct {
    uint32_t x, y, gap, p, q;
  } cases[] = {
      {0, 0x80000000, 0x80000000, Half, Half},
      {0x80000000, 0, 0, Half, Half},
      {0x007fffff, 0x00800000, 1, Half, Half},
      {0x80800000, 0x807fffff, 1, Half, Half},
      {0x80000001, 1, 2, Half, Half},
      {0x3e7fffff, 0x3e800000, 0x32800000, Half, Half},
      {0x3e7ffffe, 0x3e800000, 0x33000000, Half, Half},
      {0x3e7ffffd, 0x3e800000, 0x33400000, Half - 1, Half},
      // Exactly 2^-25 + 2^-49 rounds down to the even boundary.
      {0xa7000000, 0x33000000, 0x33000000, Half, Half},
      {0xa7000001, 0x33000000, 0x33000001, Half - 1, Half},
      {0xf2ffffff, 0x7f7fffff, 0x7f7fffff, 0, One},
      {0xf3000000, 0x7f7fffff, 0x7f800000, 0, One},
      {0x7f7fffff, 0xff7fffff, 0xff800000, One, 0},
      {0xff7fffff, 0x7f7fffff, 0x7f800000, 0, One},
      {0, 0x42d20000, 0x42d20000, 0, One},
      {0x33800000, 0, 0xb3800000, Half, Half - 1},
  };
  for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) {
    uint32_t x = cases[i].x, y = cases[i].y;
    Pair v = check_pair(x, y);
    require(asif_mc_f2u(asif_mc_u2f(y) - asif_mc_u2f(x)) == cases[i].gap &&
                asif_mc_f2u(v.p) == cases[i].p &&
                asif_mc_f2u(v.q) == cases[i].q,
            "incorrect subtraction or probability witness");
  }
  for (unsigned i = 0; i < 65536; i++) {
    uint32_t x = finite_word(), y = finite_word();
    check_pair(x, y);
    check_pair(y, x);
    check_pair(x, x ^ 1);
    check_pair(x ^ 1, x);
  }
  unsigned wrong[4] = {0};
  for (int i = -4096; i <= 4096; i++) {
    uint32_t u = 0x33000000 + i, v = 0x33c00000 + i;
    check_pair(0, u);
    check_pair(u, 0);
    check_pair(0, u | 0x80000000u);
    check_pair(u | 0x80000000u, 0);
    Gap first = check_gap(-asif_mc_u2f(u));
    Gap next = check_gap(-asif_mc_u2f(v));
    wrong[0] += first.second != (u > 0x32ffffff);
    wrong[1] += first.second != (u > 0x33000001);
    wrong[2] += (next.weight >= One - 1) != (v <= 0x33bfffff);
    wrong[3] += (next.weight >= One - 1) != (v <= 0x33c00001);
  }
  for (unsigned i = 0; i < 4; i++)
    require(wrong[i] == 1, "expected one disagreement per displaced threshold");
  require(pairs == 294932, "incomplete pair sample");
  // The pair decision agrees even when the smaller probability differs.
  float a = as_if_expf_cr(-0.25f);
  require(asif_mc_f2u(normalize(a, 1).p) == 0x3ee02a67 &&
              asif_mc_f2u(scale(a, 1).p) == 0x3ee02a68,
          "indistinguishable pair normalizations");
}

typedef struct {
  Decision direct, scaled;
  float d;
} Row;

// Full reference. Reverse traversal with >= picks the first maximum.
// Capture all three arrays so the Python oracle can check individual words.
static Row check_row(const float *x, size_t n, float *work) {
  require(n != 0, "empty row");
  size_t k = n - 1;
  for (size_t i = n; i-- > 0;) {
    require(isfinite(x[i]), "nonfinite row");
    if (x[i] >= x[k])
      k = i;
  }
  float *w = work, *p = work + n, *q = work + 2 * n;
  float d = 0;
  size_t narrow = n, wide = n;
  for (size_t i = 0; i < n; ++i) {
    w[i] = as_if_expf_cr(x[i] - x[k]);
    require(asif_mc_f2u(w[i]) <= One, "invalid exponential");
    if (w[i] == 1 && narrow == n)
      narrow = i;
    if (asif_mc_f2u(w[i]) >= One - 1 && wide == n)
      wide = i;
    d += w[i];
  }
  require(wide <= narrow && narrow <= k && w[k] == 1 && d >= 1 && d <= 0x1p24f,
          "invalid serial normalizer");
  float reciprocal = 1.0f / d;
  size_t a = 0, b = 0;
  for (size_t i = 0; i < n; ++i) {
    p[i] = w[i] / d;
    q[i] = w[i] * reciprocal;
    if (p[i] > p[a])
      a = i;
    if (q[i] > q[b])
      b = i;
  }
  Decision direct = verify(x, n, false, k, a, wide != narrow, d);
  Decision scaled = verify(x, n, true, k, b, wide != narrow, d);
  return (Row){direct, scaled, d};
}

static void triples(void) {
  float u = as_if_expf_cr(-0x1p-24f), v = as_if_expf_cr(-0x1.2p-20f);
  float left = (u + 1) + v, right = u + (1 + v);
  require(asif_mc_f2u(left) == 0x403ffffc && asif_mc_f2u(right) == 0x403ffffb &&
              u / left == 1 / left && u / right < 1 / right,
          "wrong winner after regrouping");
  // x = -2^-24 and y = +0. Only z changes. All four z are strictly below x.
  static const struct {
    uint32_t z, c, d, p, q, r, winner;
  } cases[] = {
      {0xbe800000, 0x3f475f7d, 0x4031d7df, 0x3eb8408c, 0x3eb8408d, 0x3e8f7ee7,
       1},
      {0xbe000000, 0x3f61eb51, 0x40387ad4, 0x3eb19fb0, 0x3eb19fb0, 0x3e9cc0a0,
       0},
      {0xb5000000, 0x3f7ffff8, 0x403ffffe, 0x3eaaaaac, 0x3eaaaaac, 0x3eaaaaa7,
       0},
      {0xb4800000, 0x3f7ffffc, 0x403fffff, 0x3eaaaaab, 0x3eaaaaac, 0x3eaaaaa9,
       1},
  };
  unsigned winners[sizeof cases / sizeof *cases], count = 0;
  for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) {
    float x = -0x1p-24f, y = 0, z = asif_mc_u2f(cases[i].z);
    require(z < x && x < y && y - x > G0, "invalid top two logits");
    float a = as_if_expf_cr(x - y), b = as_if_expf_cr(y - y);
    float c = as_if_expf_cr(z - y), ab = a + b, d = ab + c;
    float p = a / d, q = b / d, r = c / d;
    unsigned winner = p < q;
    if ((winner ? q : p) < r)
      winner = 2;
    require(asif_mc_f2u(a) == One - 1 && asif_mc_f2u(b) == One && ab == 2 &&
                asif_mc_f2u(c) == cases[i].c && asif_mc_f2u(d) == cases[i].d &&
                asif_mc_f2u(p) == cases[i].p && asif_mc_f2u(q) == cases[i].q &&
                asif_mc_f2u(r) == cases[i].r && winner == cases[i].winner,
            "incorrect three-logit witness");
    float row[] = {x, y, z}, work[9];
    Row check = check_row(row, 3, work);
    require(check.direct.winner == winner && check.scaled.winner == 1 &&
                check.direct.path == Serial && check.scaled.path == Search,
            "three-logit decision");
    winners[count++] = winner;
  }
  require(count == 4, "incomplete three-logit sample");
  printf("softmax pairs=%u displaced_thresholds=4 triples=%u "
         "winners=%u,%u,%u,%u\n",
         pairs, count, winners[0], winners[1], winners[2], winners[3]);
}

typedef struct {
  unsigned direct[Serial + 1], scaled[Serial + 1], changed;
} Panel;

static void observe(Panel *p, const float *x, size_t n) {
  float work[12];
  require(n <= 4, "panel extent");
  Row r = check_row(x, n, work);
  p->direct[r.direct.path]++;
  p->scaled[r.scaled.path]++;
  p->changed += r.direct.winner != r.scaled.winner;
}

static void panel(void) {
  static const uint32_t alphabet[] = {
      0,          0x80000000, 0x80000001, 0xb2ffffff, 0xb3000000, 0xb3000001,
      0xb3800000, 0xb3bfffff, 0xb3c00000, 0xb3c00001, 0xb4800000, 0xb5000000,
      0xb5900000, 0xc3000000, 0x7f7fffff, 0xff7fffff};
  enum { Size = sizeof alphabet / sizeof *alphabet };
  Panel p = {0};
  unsigned count = 0;
  for (unsigned n = 1, limit = Size; n <= 4; n++, limit *= Size) {
    for (unsigned code = 0; code < limit; code++) {
      float x[4];
      unsigned v = code;
      for (unsigned j = 0; j < n; ++j, v /= Size)
        x[j] = asif_mc_u2f(alphabet[v % Size]);
      observe(&p, x, n);
      count++;
    }
  }
  // The positive endpoint is ambiguous. Its negative is safe. Challenge
  // both radii and both neighboring words with a numerical predecessor.
  static const uint32_t centers[] = {Half, One, 0xbf000000, 0xbf800000};
  for (unsigned i = 0; i < 4; i++)
    for (int j = -1; j <= 1; j++) {
      uint32_t m = centers[i] + j;
      float peak = asif_mc_u2f(m);
      float prev = asif_mc_u2f(m + (m >> 31 ? 1 : -1));
      float x[] = {prev, peak, peak - 0x1p-21f};
      observe(&p, x, 2);
      observe(&p, x, 3);
      count += 2;
    }
  calls = 0;
  for (unsigned mode = 0; mode < 2; ++mode) {
    require(decide_row(NULL, 0, mode, counted_exp).path == Invalid,
            "accepted empty row");
    static const uint32_t nonfinite[] = {0x7f800000, 0xff800000, 0x7fc00000};
    for (unsigned i = 0; i < 3; ++i) {
      float x[] = {1, 0, asif_mc_u2f(nonfinite[i])};
      require(decide_row(x, 3, mode, counted_exp).path == Invalid,
              "accepted nonfinite row");
    }
  }
  require(!calls && count == 69928 && p.changed == 3872 &&
              p.direct[Accepted] == 32123 && p.direct[PairOnly] == 106 &&
              p.direct[Search] == 23583 && p.direct[Serial] == 14116 &&
              p.scaled[Accepted] == 32129 && p.scaled[PairOnly] == 106 &&
              p.scaled[Search] == 37693 && !p.scaled[Serial],
          "incomplete row panel");
  printf("softmax rows=%u direct=%u,%u,%u,%u scaled=%u,%u,%u,%u changed=%u\n",
         count, p.direct[Accepted], p.direct[PairOnly], p.direct[Search],
         p.direct[Serial], p.scaled[Accepted], p.scaled[PairOnly],
         p.scaled[Search], p.scaled[Serial], p.changed);
}

// Private pipe protocol for softmax_row.py, native endian on both ends.
// Each complete readout row gets an ordinal, decisions and full reference.
static void readout(void) {
  enum { N = 49152 };
  static float x[N], work[3 * N];
  uint32_t rows = 0;
  size_t bytes;
  while ((bytes = fread(x, 1, sizeof x, stdin)) != 0) {
    require(bytes == sizeof x, "short readout row");
    Row r = check_row(x, N, work);
    uint32_t header[] = {rows,
                         (uint32_t)r.direct.peak,
                         asif_mc_f2u(x[r.direct.peak]),
                         (uint32_t)r.direct.winner,
                         (uint32_t)r.scaled.winner,
                         r.direct.path,
                         r.scaled.path,
                         asif_mc_f2u(r.d)};
    require(fwrite(header, sizeof header, 1, stdout) == 1 &&
                fwrite(work, sizeof work, 1, stdout) == 1,
            "readout result write");
    rows++;
  }
  require(rows && feof(stdin) && !ferror(stdin) && fflush(stdout) == 0,
          "readout stream");
}

// D = m / 2^23. The rounded peak is q / 2^24 with 2^23 < q <= 2^24.
// Compare (1 - t / 2^24) / D with the midpoint (2q - 1) / 2^25
// below the peak. The integer side never uses a floating division.
static void denominators(void) {
  enum { Unit = 1 << 23 };
  unsigned checked = 0, ties[3] = {0}, scaled_ties[3] = {0};
  for (uint32_t m = Unit; m < 2 * Unit; m++) {
    float d = asif_mc_u2f(One + m - Unit), peak = 1.0f / d;
    uint64_t n = UINT64_C(1) << 47;
    uint64_t q = n / m, rem = n % m;
    q += 2 * rem > m || (2 * rem == m && (q & 1));
    require(q > Unit && q <= 2 * Unit && asif_mc_f2u(peak) == Half + q - Unit,
            "incorrect rounded peak");
    uint64_t midpoint = (2 * q - 1) * m;
    for (unsigned t = 0; t < 3; t++) {
      require(checked == (m - Unit) * 3 + t,
              "unexpected denominator or weight");
      uint64_t lhs = (uint64_t)(2 * Unit - t) << 24;
      bool want = lhs > midpoint || (lhs == midpoint && !(q & 1));
      float w = asif_mc_u2f(One - t), v = w / d;
      float scaled = w * peak;
      require((scaled == peak) == (t == 0) && scaled > 0 && scaled <= peak &&
                  (t != 1 || asif_mc_f2u(scaled) + 1 == asif_mc_f2u(peak)),
              "incorrect rounded reciprocal product");
      scaled_ties[t] += scaled == peak;
      if (!(v > 0 && v <= peak) || (v == peak) != want || (t == 2 && want)) {
        fprintf(stderr, "softmax d=%08x t=%u peak=%08x quotient=%08x\n",
                asif_mc_f2u(d), t, asif_mc_f2u(peak), asif_mc_f2u(v));
        exit(EXIT_FAILURE);
      }
      ties[t] += v == peak;
      checked++;
    }
  }
  // At D = 2^126 the peak is the smallest normal, so its predecessor
  // is subnormal. Outside the bound, D = 2^127 even ties for t = 2.
  static const uint32_t edges[][4] = {
      {0x7e7ffffe, 0x00800001, 0x00800001, 0x00800000},
      {0x7e7fffff, 0x00800001, 0x00800000, 0x007fffff},
      {0x7e800000, 0x00800000, 0x00800000, 0x007fffff},
      {0x7f000000, 0x00400000, 0x00400000, 0x00400000},
  };
  unsigned bounds = 0;
  for (size_t i = 0; i < sizeof edges / sizeof *edges; i++)
    for (unsigned t = 0; t < 3; t++) {
      require(asif_mc_f2u(asif_mc_u2f(One - t) / asif_mc_u2f(edges[i][0])) ==
                  edges[i][1 + t],
              "incorrect denominator boundary");
      bounds++;
    }
  require(checked == 3 * Unit && ties[0] == Unit && ties[1] == 2574030 &&
              !ties[2] && bounds == 12 && scaled_ties[0] == Unit &&
              !scaled_ties[1] && !scaled_ties[2],
          "incorrect denominator counts");
  printf(
      "softmax denominators=%u prev_ties=%u prevprev_ties=%u edge_cases=%u\n",
      checked / 3, ties[1], ties[2], bounds / 3);
}

// These are supplied denominators, independent of any actual row length.
// Cross every example with both sides of each adjacent exponential cut.
static void external(void) {
  static const uint32_t ds[] = {One, 0x7e800000, 0x7f000000, 0x7f500000,
                                0x7f7fffff};
  enum { Tiers = sizeof ds / sizeof *ds };
  unsigned direct = 0, scaled = 0;
  for (unsigned k = 0; k < CutCount; k++) {
    require(!k || cuts[k - 1] < cuts[k], "unordered exponential cuts");
    for (unsigned after = 0; after < 2; after++) {
      Gap g = check_gap(-asif_mc_u2f(cuts[k] + after));
      require(g.weight == One - k - after, "wrong adjacent exponential");
      float w = asif_mc_u2f(g.weight);
      for (unsigned j = 0; j < CutCount; j++) {
        float d = asif_mc_u2f(0x7f7ffffc - j), peak = 1.0f / d;
        require(asif_mc_f2u(peak) == 0x00200001 &&
                    (w / d == peak) == (k + after <= j),
                "wrong external direct class");
        direct++;
      }
      for (unsigned j = 0; j < Tiers; j++) {
        float r = 1.0f / asif_mc_u2f(ds[j]);
        require(asif_mc_f2u(r) > 0 && (1u << 23) / asif_mc_f2u(r) == j &&
                    (w * r == r) == (k + after <= j),
                "wrong external reciprocal class");
        scaled++;
      }
    }
  }
  require(direct == 128 && scaled == 80, "incomplete external cases");
  printf("softmax external cuts=%u direct=%u scaled=%u\n", CutCount, direct,
         scaled);
}

typedef struct {
  uint64_t checked, second, prev, bands[CutCount + 1];
} Counts;
static Counts totals[Threads];
static unsigned workers;

static void *work(void *arg) {
  Counts *out = arg;
  unsigned id = (unsigned)(out - totals);
  Counts c = {0};
  environment();
  for (uint32_t i = id; i < Domain; i += workers) {
    // Enumerate +0, then -0 through -infinity. Recover the ordinal
    // from the input to detect duplicates and skipped worker entries.
    float x = asif_mc_u2f(i ? 0x80000000u + i - 1 : 0);
    uint32_t word = asif_mc_f2u(x);
    uint64_t rank = word ? (word & 0x7fffffffu) + 1 : 0;
    require((!word || word >> 31) && rank == id + workers * c.checked,
            "unexpected shifted argument");
    Gap g = check_gap(x);
    c.second += g.second;
    c.prev += g.weight == One - 1;
    c.bands[g.band]++;
    c.checked++;
  }
  *out = c;
  return NULL;
}

static void sweep(void) {
  SweepThread pool[Threads];
  Counts total = {0};
  for (unsigned i = 0; i < workers; i++)
    sweep_start(&pool[i], work, &totals[i]);
  for (unsigned i = 0; i < workers; i++) {
    sweep_join(&pool[i]);
    Counts c = totals[i];
    require(c.checked == 1 + (Domain - 1 - i) / workers, "short gap worker");
    total.checked += c.checked;
    total.second += c.second;
    total.prev += c.prev;
    for (unsigned k = 0; k <= CutCount; k++)
      total.bands[k] += c.bands[k];
  }
  require(total.checked == 2139095042 && total.second == 1283457024 &&
              total.prev == 12582912,
          "incorrect shifted counts");
  printf("softmax shifted=%" PRIu64 " ties=%" PRIu64 " second=%" PRIu64
         " prev=%" PRIu64 "\n",
         total.checked, total.checked - total.second, total.second, total.prev);
  for (unsigned k = 0; k <= CutCount; k++) {
    uint32_t begin = k ? cuts[k - 1] + 2 : 0;
    uint32_t end = k < CutCount ? cuts[k] + 2 : Domain;
    require(total.bands[k] == end - begin, "incorrect shifted band count");
  }
  printf("softmax shifted bands=");
  for (unsigned k = 0; k <= CutCount; k++)
    printf("%s%" PRIu64, k ? "," : "", total.bands[k]);
  putchar('\n');
}

int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "--rows")) {
    environment();
    readout();
    return 0;
  }
  if (argc > 3 || (argc > 1 && strcmp(argv[1], "--all"))) {
    fprintf(stderr, "usage: %s [--all [THREADS] | --rows]\n", argv[0]);
    return 2;
  }
  workers = 1;
  if (argc == 3) {
    char *end;
    unsigned long n = strtoul(argv[2], &end, 10);
    if (*argv[2] < '0' || *argv[2] > '9' || *end || !n || n > Threads) {
      fprintf(stderr, "softmax: expected 1 to %d workers\n", Threads);
      return 2;
    }
    workers = (unsigned)n;
  }
  environment();
  sample();
  triples();
  panel();
  denominators();
  external();
  if (argc > 1)
    sweep();
  return 0;
}
