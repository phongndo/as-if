// Check each squared norm on a common grid. This path does not use
// the enumeration's divisors or rounded difference.
#pragma once
#include "norm_rows.h"
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <tuple>
#include <vector>

namespace norms {
constexpr unsigned P = 1u << 24;

[[noreturn]] inline void fail(const char *why) {
  fprintf(stderr, "norm review: %s\n", why);
  std::exit(1);
}

struct Hit {
  bool high;  // larger binary64 sum spacing
  int side;   // exact norm compared with the midpoint
  int offset; // rounded sum minus k², in sixteenths
  bool even;  // parity of the lower binary32 neighbor
  bool upper; // true if rounding selects the upper neighbor

  bool wrong() const { return even == upper; }
};

inline Hit inspect(Row r) {
  auto [d, n, k, x] = r;
  if (d > 11 || n >= P || !(n & 1) || k <= P || k >= 2 * P || !(k & 1) || !x ||
      x >= k || ((x & 1) && (!d || x >= P)))
    fail("noncanonical input");
  const int64_t q = 1 << (2 * d);
  const __int128 m = __int128(k) * k;
  const __int128 delta = (__int128(x) * x - m) * q + __int128(n) * n;
  const bool high = m > (__int128(1) << 49);
  const __int128 gap = delta < 0 ? -delta : delta;
  if (high ? 16 * gap > q : 32 * gap >= 3 * q)
    fail("outside rounding interval");
  const int side = (delta > 0) - (delta < 0);
  if ((side == 0) != (d == 0) || (d && (d == 1 || (uint64_t(x) << d) <= n)))
    fail("inconsistent orientation");
  const int offset = !high && 32 * gap > q ? side : 0;
  const bool even = (k & 2) == 0;
  return {high, side, offset, even, side > 0 || (side == 0 && !even)};
}

// j=e+126, where e is the unbiased exponent of the midpoint. Both legs
// are exact binary32 numbers iff d+1 <= j <= 253. The smallest j can
// put a leg in the subnormal range even when the result is normal.
inline unsigned copies(Row r) { return 253 - r.d; }

inline std::vector<Row> read(const char *file) {
  const auto bytes = std::filesystem::file_size(file);
  if (!bytes || bytes % sizeof(Row))
    fail("record length");
  std::vector<Row> rows(bytes / sizeof(Row));
  FILE *input = fopen(file, "rb");
  if (!input ||
      fread(rows.data(), sizeof(Row), rows.size(), input) != rows.size() ||
      fgetc(input) != EOF || ferror(input) || fclose(input))
    fail("incomplete read");
  auto key = [](Row a) { return std::tuple{a.d, a.n, a.k, a.x}; };
  Row previous{};
  for (const auto &r : rows) {
    if (key(r) <= key(previous))
      fail("row order");
    inspect(r);
    previous = r;
  }
  return rows;
}
} // namespace norms
