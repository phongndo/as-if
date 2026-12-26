// Enumerate the normalized input pairs whose widened norm is exactly
// a rounding boundary. See docs/norm-cells.md for the reduction.
//
// norm-cells P THREADS > cells.bin
//
// Emit increasing (d,n,k,X) as four little-endian 32-bit integers.
// Narrow precision P includes the leading bit. Wide precision is 2P+5.
// Use only integer arithmetic here. The separate consumer reconstructs
// both floating-point inputs and verifies each boundary.
#include "../sweep_threads.h"
#include "norm_rows.h"
#include <algorithm>
#include <atomic>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <flint/arith.h>
#include <flint/fmpz.h>
#include <flint/fmpz_poly.h>
#include <vector>

namespace {
static_assert(sizeof(ulong) == 8);

struct Block {
  std::vector<Row> rows;
  uint32_t tested = 0;
};

constexpr unsigned Batch = 8192;
uint64_t P;
unsigned batches;
std::vector<Block> parts;
std::atomic<unsigned> next;

[[noreturn]] void fail(const char *reason) {
  fprintf(stderr, "norm-cells: %s\n", reason);
  std::_Exit(1);
}

// Y=n/2^d is the unique leg with a fractional part. At a true tie
// both legs are integral and Y is the unique odd leg. Once Y is fixed,
// k²-X² must be the integer nearest to Y². Each pair of its divisors
// (k-X,k+X) supplies at most one solution.
class Search {
  fmpz_t area;
  fmpz_poly_t divisors;

public:
  Search() {
    fmpz_init(area);
    fmpz_poly_init(divisors);
  }
  ~Search() {
    fmpz_poly_clear(divisors);
    fmpz_clear(area);
  }

  void visit(Block &out, unsigned d, uint64_t n) {
    ++out.tested;
    const uint64_t scale = uint64_t(1) << (2 * d);
    const uint64_t r = (n * n) % scale;
    const uint64_t gap = std::min(r, scale - r);
    if (32 * gap >= 3 * scale)
      return;
    const uint64_t m = (n * n + scale / 2) / scale;
    if (m <= 2 * P || m % 4 == 2)
      return;
    fmpz_set_ui(area, m);
    arith_divisors(divisors, area);
    const slong length = fmpz_poly_length(divisors);
    if (!length || fmpz_poly_get_coeff_ui(divisors, 0) != 1)
      fail("missing divisor");
    uint64_t previous = 0;
    for (slong i = length / 2; i-- > 0;) {
      const uint64_t a = fmpz_poly_get_coeff_ui(divisors, i);
      const uint64_t b = fmpz_poly_get_coeff_ui(divisors, length - 1 - i);
      if (a >= b || a * b != m || b <= previous)
        fail("divisor order or product");
      previous = b;
      if (b >= 4 * P)
        break;
      if ((a + b) % 4 != 2)
        continue;
      const uint64_t k = (a + b) / 2, x = (b - a) / 2;
      if (k <= P || k >= 2 * P || (x >= P && x % 2))
        continue;
      if (k * k >= 2 * P * P && 16 * gap > scale)
        continue;
      out.rows.push_back({d, uint32_t(n), uint32_t(k), uint32_t(x)});
    }
  }
};

void *scan(void *) {
  Search search;
  for (unsigned j; (j = next++) < parts.size();) {
    const unsigned first = (j % batches) * Batch;
    const unsigned end = std::min(first + Batch, unsigned(P / 2));
    for (unsigned i = first; i < end; ++i)
      search.visit(parts[j], j / batches, 2 * i + 1);
  }
  return nullptr;
}

unsigned number(const char *s, unsigned lo, unsigned hi) {
  unsigned n;
  const char *end = s + strlen(s);
  auto r = std::from_chars(s, end, n);
  if (r.ec != std::errc() || r.ptr != end || n < lo || n > hi)
    fail("argument out of range");
  return n;
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 3)
    fail("expected precision and worker count");
  const unsigned p = number(argv[1], 3, 24), threads = number(argv[2], 1, 256);
  P = uint64_t(1) << p;
  // The fractional leg must exceed sqrt(2P). Thus 2d < p-1.
  const unsigned classes = p / 2;
  batches = (P / 2 + Batch - 1) / Batch;
  parts.resize(classes * batches);
  SweepThread pool[256];
  for (unsigned j = 0; j < threads; ++j)
    sweep_start(pool + j, scan, nullptr);
  for (unsigned j = 0; j < threads; ++j)
    sweep_join(pool + j);

  uint64_t total = 0;
  for (unsigned j = 0; j < parts.size(); ++j) {
    const auto &block = parts[j];
    if (block.tested !=
        std::min(Batch, unsigned(P / 2) - (j % batches) * Batch))
      fail("incomplete block");
    if (!block.rows.empty() &&
        fwrite(block.rows.data(), sizeof(Row), block.rows.size(), stdout) !=
            block.rows.size())
      fail("output error");
    total += block.rows.size();
  }
  if (fflush(stdout) || ferror(stdout))
    fail("output error");
  fprintf(stderr, "p=%u denominators=%u candidates=%llu rows=%llu\n", p,
          classes, (unsigned long long)(classes * (P / 2)),
          (unsigned long long)total);
}
