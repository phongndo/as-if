// Independent binary norm enumeration for p=3..24. No divisor search.
// Generate integral hits by primitive triples. For each midpoint and
// fractional binade, search the entire interval of representable X.
// A floating sqrt proposes the nearest numerator in eight lanes. Every
// proposal, even one leading to a miss, is certified by integer arithmetic.
#include "../sweep_threads.h"
#include "norm_rows.h"
#include <algorithm>
#include <atomic>
#include <charconv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>
#include <numeric>
#include <tuple>
#include <vector>

namespace {
using U = uint64_t;
using Big = unsigned __int128;
unsigned p;
U P;
bool omitLast;
constexpr unsigned Batch = 512;
struct Part {
  std::vector<Row> rows;
  U visits = 0;
  U cuts = 0;
};
std::vector<Part> parts;
std::atomic<unsigned> next;

[[noreturn]] void fail(const char *why) {
  fprintf(stderr, "norm-cross: %s\n", why);
  std::_Exit(1);
}

void triples(std::vector<Row> &rows) {
  for (U a = 1; a * a < P; ++a)
    for (U b = a + 1; a * a + b * b < 2 * P; b += 2) {
      if (std::gcd(a, b) != 1)
        continue;
      U k = a * a + b * b, n = b * b - a * a;
      for (U t = 1; t * k < 2 * P && t * n < P; t += 2)
        if (t * k > P)
          rows.push_back(
              {0, unsigned(t * n), unsigned(t * k), unsigned(t * 2 * a * b)});
    }
}

// For residuals below half a unit, both squares are in the same binade
// as k². Round to 2p+5 significant bits, then test the exact squared
// boundaries of the nearest-even root cell.
void check(Part &part, U k, U x, unsigned s, U numerator) {
  if (numerator < P / 2 || numerator >= P)
    fail("binade mismatch");
  const unsigned zeros = std::countr_zero(numerator);
  if (zeros >= s)
    return; // Integer Y was already handled by triples().
  const Big exact = (Big(x * x) << (2 * s)) + numerator * numerator;
  const unsigned drop = 2 * s + std::bit_width(k * k) - (2 * p + 5);
  const Big mask = (Big(1) << drop) - 1;
  Big q = exact >> drop;
  const Big rem = exact & mask;
  if (rem * 2 > mask + 1 || (rem * 2 == mask + 1 && (q & 1)))
    ++q;
  const Big scaled = q << (drop + 2 * (p + 5 - s));
  const Big center = Big(k) << (p + 5);
  if ((center - 1) * (center - 1) <= scaled &&
      scaled <= (center + 1) * (center + 1))
    part.rows.push_back(
        {s - zeros, unsigned(numerator >> zeros), unsigned(k), unsigned(x)});
}

U floorRoot(U t) {
  U r = std::sqrt(double(t));
  if (r * r > t || (r + 1) * (r + 1) <= t)
    fail("integer root bracket");
  return r;
}

// X in [lo,hi), every step-th integer. X² and k² are below 2^50.
// The scaled difference t is below P² and the residual is signed.
template <unsigned step>
void interval(Part &part, U k, U lo, U hi, unsigned s) {
  if (lo >= hi)
    return;
  const U count = (hi - lo + step - 1) / step;
  U certified = 0;
  const auto delta = _mm512_setr_epi64(0, step, 2 * step, 3 * step, 4 * step,
                                       5 * step, 6 * step, 7 * step);
  const auto end = _mm512_set1_epi64(hi);
  const auto square = _mm512_set1_epi64(k * k);
  const auto half = _mm512_set1_epi64(U(1) << (2 * s - 1));
  // At p=10 the last interval contains just one miss. Omitting it
  // changes no output rows, so a table comparison cannot detect it.
  const U stop = omitLast && k == 2 * P - 1 && s == p / 2 - 1 ? lo : hi;
  for (U base = lo; base < stop; base += 8 * step) {
    if (base != lo + step * certified)
      fail("candidate order");
    const auto first = _mm512_set1_epi64(base);
    const auto span = _mm512_add_epi64(first, delta);
    const auto valid = _mm512_cmplt_epi64_mask(span, end);
    const auto x = _mm512_mask_mov_epi64(first, valid, span);
    const auto m = _mm512_sub_epi64(square, _mm512_mul_epu32(x, x));
    const auto t = _mm512_sll_epi64(m, _mm_cvtsi32_si128(2 * s));
    const auto root = _mm512_sqrt_pd(_mm512_cvtepi64_pd(t));
    const auto n = _mm512_cvtpd_epi64(root);
    const auto r = _mm512_sub_epi64(t, _mm512_mul_epu32(n, n));
    // n is the closest integer to sqrt(t) iff -n < t-n² <= n.
    if (_mm512_cmpgt_epu64_mask(n, _mm512_set1_epi64(P)) ||
        _mm512_cmpgt_epi64_mask(r, n) ||
        _mm512_cmple_epi64_mask(r, _mm512_sub_epi64(_mm512_setzero_si512(), n)))
      fail("uncertified proposal");
    certified += std::popcount(valid);
    unsigned hits = valid & _mm512_cmplt_epi64_mask(_mm512_abs_epi64(r), half);
    if (hits) {
      alignas(64) U values[8];
      _mm512_store_si512(values, n);
      for (; hits; hits &= hits - 1) {
        unsigned i = std::countr_zero(hits);
        check(part, k, base + step * i, s, values[i]);
      }
    }
  }
  if (certified != count)
    fail("missing candidate");
  part.visits += certified;
}

void *scan(void *) {
  for (unsigned index; (index = next++) < parts.size();) {
    Part &part = parts[index];
    for (U i = index * Batch; i < std::min<U>((index + 1) * Batch, P / 2);
         ++i) {
      const U k = P + 2 * i + 1;
      ++part.cuts;
      // For a nonintegral hit with P/2 <= Y*2^s < P the integer
      // k²-X² lies in [P²/4^(s+1),P²/4^s). Both endpoints are integers.
      for (unsigned s = 2; s < p / 2; ++s) {
        const U top = P * P >> (2 * s);
        const U lo = floorRoot(k * k - top) + 1,
                hi = floorRoot(k * k - top / 4) + 1;
        interval<1>(part, k, lo, std::min(P, hi), s);
        interval<2>(part, k, (std::max(lo, P) + 1) & ~U(1), hi, s);
      }
    }
  }
  return nullptr;
}

unsigned number(const char *s, unsigned lo, unsigned hi) {
  unsigned n;
  auto end = s + strlen(s);
  auto r = std::from_chars(s, end, n);
  if (r.ec != std::errc() || r.ptr != end || n < lo || n > hi)
    fail("out of range");
  return n;
}
} // namespace

int main(int argc, char **argv) {
  omitLast = argc == 4 && std::strcmp(argv[3], "omit-last") == 0;
  if (argc != 3 && !omitLast)
    fail("expected precision and worker count");
  p = number(argv[1], 3, 24);
  P = U(1) << p;
  unsigned jobs = number(argv[2], 1, 256);
  parts.resize((P / 2 + Batch - 1) / Batch);
  SweepThread pool[256];
  for (unsigned i = 0; i < jobs; ++i)
    sweep_start(pool + i, scan, nullptr);
  std::vector<Row> rows;
  triples(rows);
  const U integral = rows.size();
  U cuts = 0, visits = 0, total = integral;
  for (unsigned i = 0; i < jobs; ++i)
    sweep_join(pool + i);
  for (const auto &part : parts) {
    visits += part.visits;
    cuts += part.cuts;
    total += part.rows.size();
  }
  if (cuts != P / 2)
    fail("missed cut");
  rows.reserve(total);
  for (const auto &part : parts)
    rows.insert(rows.end(), part.rows.begin(), part.rows.end());
  auto key = [](Row r) { return std::tuple{r.d, r.n, r.k, r.x}; };
  std::sort(rows.begin(), rows.end(),
            [&](Row a, Row b) { return key(a) < key(b); });
  if (fwrite(rows.data(), sizeof(Row), rows.size(), stdout) != rows.size() ||
      fflush(stdout) || ferror(stdout))
    fail("output error");
  fprintf(stderr, "p=%u cuts=%llu visits=%llu triples=%llu rows=%llu\n", p,
          (unsigned long long)cuts, (unsigned long long)visits,
          (unsigned long long)integral, (unsigned long long)total);
}
