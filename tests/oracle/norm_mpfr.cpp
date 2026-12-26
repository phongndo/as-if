// Independent nearest-even audit of a sorted binary32 midpoint census.
// Each normalized row is evaluated once. The exact lifts j=d+1..253
// preserve the rounding directions. At overflow the upper neighbor 2^128
// represents rounding to infinity. Counts refer to unordered magnitudes.
#include "../sweep_threads.h"
#include "norm_rows.h"
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <iostream>
#include <mpfr.h>
#include <mutex>
#include <system_error>
#include <tuple>
#include <vector>

namespace {
using Big = __int128;
constexpr auto RN = MPFR_RNDN;
constexpr unsigned P = 1u << 24;
constexpr uint32_t RawX = 0x02003a14, RawY = 0x00005a97;
static_assert(sizeof(long) >= 8);

[[noreturn]] void fail(const char *why) {
  fprintf(stderr, "norm review: %s\n", why);
  std::_Exit(1);
}

enum Field {
  Rows,
  Pairs,
  Ties,
  Wrong,
  Sub,
  Overflow,
  Below,
  Above,
  Minus,
  Plus,
  Count
};
constexpr std::array names{"rows",     "pairs", "ties",  "wrong", "sub",
                           "overflow", "below", "above", "minus", "plus"};
static_assert(names.size() == Count);
using Tally = std::array<uint64_t, Count>;

int sign(Big value) { return (value > 0) - (value < 0); }

// Round a positive numerator over 2^shift to 53 bits on the same grid.
// The integer part is nonzero and fits in 51 bits.
Big sum53(Big exact, unsigned shift) {
  const unsigned bits = std::bit_width(uint64_t(exact >> shift)) + shift;
  if (bits <= 53)
    return exact;
  const Big step = Big(1) << (bits - 53);
  const Big q = exact / step, rem = exact % step;
  return (q + (2 * rem > step || (2 * rem == step && (q & 1)))) * step;
}

struct Audit {
  mpfr_t x, y, xx, yy, sum, root, mid, narrow;

  Audit() {
    mpfr_inits2(53, x, y, xx, yy, sum, root, (mpfr_ptr)0);
    mpfr_init2(mid, 25);
    mpfr_init2(narrow, 24);
  }
  ~Audit() {
    mpfr_clears(x, y, xx, yy, sum, root, mid, narrow, (mpfr_ptr)0);
    mpfr_free_cache2(MPFR_FREE_LOCAL_CACHE);
  }

  void check(Row row, Tally &out) {
    const auto [d, n, k, a] = row;
    if (d > 11 || d == 1 || !(n & 1) || n >= P || !(k & 1) || k <= P ||
        k >= 2 * P || !a || a >= k || ((a & 1) && (!d || a >= P)) ||
        (d && (uint64_t(a) << d) <= n))
      fail("noncanonical input");
    if (mpfr_set_ui(x, a, RN) || mpfr_set_ui_2exp(y, n, -long(d), RN) ||
        mpfr_mul(xx, x, x, RN) || mpfr_mul(yy, y, y, RN))
      fail("inexact leg or product");
    const int add = mpfr_add(sum, xx, yy, RN);
    const int squareRoot = mpfr_sqrt(root, sum, RN);
    if (mpfr_cmp_ui(root, k))
      fail("outside rounding interval");

    const unsigned shift = 2 * d;
    const Big scale = Big(1) << shift;
    const long center = long(k) * k;
    const Big exact = Big(a) * a * scale + Big(n) * n;
    const int side = sign(exact - center * scale);
    const Big rounded = sum53(exact, shift);
    const Big offset = (rounded - center * scale) * 16;
    if (offset != sign(offset) * scale || sign(add) != sign(rounded - exact) ||
        mpfr_cmp_si_2exp(sum, 16 * center + sign(offset), -4) ||
        sign(squareRoot) != -sign(offset))
      fail("rounded sum or root direction");

    // At 25 bits k is representable. The ternary result compares the
    // rounded value with the exact norm, hence the reversed sign.
    const int direction = mpfr_hypot(mid, x, y, RN);
    if (mpfr_cmp_ui(mid, k) || sign(direction) != -side || (!direction) != (!d))
      fail("midpoint or exact tie");
    const int direct = mpfr_hypot(narrow, x, y, RN);
    const bool upper = mpfr_cmp_ui(narrow, k + 1) == 0;
    const bool tieUp = k % 4 == 3;
    if ((!upper && mpfr_cmp_ui(narrow, k - 1)) ||
        sign(direct) != (upper ? 1 : -1) ||
        upper != (side > 0 || (!side && tieUp)))
      fail("direct rounding");
    const int reduced = mpfr_set(narrow, root, RN);
    if (mpfr_cmp_ui(narrow, tieUp ? k + 1 : k - 1) ||
        sign(reduced) != (tieUp ? 1 : -1))
      fail("narrowing");

    const unsigned copies = 253 - d;
    ++out[Rows];
    out[Pairs] += copies;
    out[Ties] += !direction ? copies : 0;
    out[Wrong] += upper != tieUp ? copies : 0;
    // In least-subnormal units the two legs start at a*2^d and n.
    out[Sub] += 24 - std::bit_width(std::min(uint64_t(a) << d, uint64_t(n)));
    out[Overflow] += upper && k == 2 * P - 1;
    out[Below] += direction > 0 ? copies : 0;
    out[Above] += direction < 0 ? copies : 0;
    out[Minus] += offset < 0 ? copies : 0;
    out[Plus] += offset > 0 ? copies : 0;
  }
};

using Batch = std::array<Row, 1024>;
FILE *source;
std::mutex gate;

size_t readBatch(Batch &batch) {
  std::lock_guard lock(gate);
  static Row last{};
  const size_t bytes =
      fread(batch.data(), 1, batch.size() * sizeof(Row), source);
  if (ferror(source) || bytes % sizeof(Row))
    fail("incomplete read");
  auto key = [](Row r) { return std::tuple{r.d, r.n, r.k, r.x}; };
  for (size_t i = 0; i < bytes / sizeof(Row); ++i) {
    if (key(batch[i]) <= key(last))
      fail("row order");
    last = batch[i];
  }
  return bytes / sizeof(Row);
}

void *scan(void *argument) {
  Audit audit;
  Tally out{};
  Batch batch;
  while (const size_t count = readBatch(batch)) {
    const auto before = out[Rows];
    for (size_t i = 0; i < count; ++i)
      audit.check(batch[i], out);
    if (out[Rows] - before != count)
      fail("missing row");
  }
  *static_cast<Tally *>(argument) = out;
  return nullptr;
}

// Reconstruct the first reported host disagreement from raw words, outside
// the census scaling code. The desired result is a normal binary32 number.
uint32_t witness() {
  auto decode = [](mpfr_ptr value, uint32_t word) {
    const long field = word >> 23;
    const unsigned mantissa = (word & 0x7fffff) | (field ? 0x800000 : 0);
    if (mpfr_set_ui_2exp(value, mantissa, field ? field - 150 : -149, RN))
      fail("raw input");
  };
  Audit audit;
  decode(audit.x, RawX);
  decode(audit.y, RawY);
  mpfr_hypot(audit.narrow, audit.x, audit.y, RN);
  const auto word = std::bit_cast<uint32_t>(mpfr_get_flt(audit.narrow, RN));
  if (word != 0x02003a15)
    fail("raw witness");
  return word;
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 3)
    fail("expected table path and threads");
  unsigned jobs;
  auto end = argv[2] + strlen(argv[2]);
  auto parsed = std::from_chars(argv[2], end, jobs);
  if (parsed.ec != std::errc() || parsed.ptr != end || jobs < 1 || jobs > 256)
    fail("threads");
  if (jobs > 1 && !mpfr_buildopt_tls_p())
    fail("thread-safe MPFR required");
  std::error_code ec;
  const auto bytes = std::filesystem::file_size(argv[1], ec);
  if (ec || !bytes || bytes % sizeof(Row))
    fail("record length");
  source = fopen(argv[1], "rb");
  if (!source)
    fail("open table");
  SweepThread pool[256];
  std::vector<Tally> parts(jobs);
  for (unsigned i = 0; i < jobs; ++i)
    sweep_start(pool + i, scan, &parts[i]);
  Tally total{};
  for (unsigned i = 0; i < jobs; ++i) {
    sweep_join(pool + i);
    for (size_t j = 0; j < total.size(); ++j)
      total[j] += parts[i][j];
  }
  if (fclose(source) || total[Rows] != bytes / sizeof(Row))
    fail("missing row");
  const auto want = witness();
  mpfr_free_cache();
  std::cout << "mpfr";
  for (size_t i = 0; i < total.size(); ++i)
    std::cout << ' ' << names[i] << '=' << total[i];
  std::cout << " x=" << RawX << " y=" << RawY << " want=" << want << '\n';
  return !std::cout.flush();
}
