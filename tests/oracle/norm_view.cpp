// Count the distinguishable outputs on the fibers of the widened root
// and the widened sum. The two observations differ when the sum is one
// binary64 step away from k² but the rounded root is still k.
#include "norm_table.h"
#include <iostream>
#include <map>

using namespace norms;

namespace {
using Count = uint64_t;
struct Tally {
  Count rows = 0, odd = 0, larger = 0, subnormal = 0, overflow = 0;
  Count sumX = 0, sumN = 0, sumK = 0;
  Row first{};
  void add(Row r) {
    if (!rows++)
      first = r;
    odd += r.x & 1;
    larger += r.n > (uint64_t(r.x) << r.d);
    const int bits =
        std::min(int(std::bit_width(r.x)) + int(r.d), int(std::bit_width(r.n)));
    subnormal += std::max(0, 24 - bits);
    overflow += r.k == 2 * P - 1 && inspect(r).upper;
    sumX += r.x;
    sumN += r.n;
    sumK += r.k;
  }
};

struct Answers {
  Count lower = 0, upper = 0;
  void add(bool up) { ++(up ? upper : lower); }
};

// Each unit here is an unordered pair of positive magnitudes at one
// physical scale. Each such pair accounts for eight signed ordered calls.
struct Cost {
  Count onlyLower = 0, onlyUpper = 0, both = 0, forcedWrong = 0;
  Count inputs = 0, need = 0, errors = 0, best = 0;

  void add(Answers a, unsigned times, bool even) {
    const auto [lo, hi] = a;
    if (!lo && !hi)
      return;
    inputs += times * (lo + hi);
    errors += times * (even ? hi : lo);
    best += times * std::min(lo, hi);
    if (lo && hi) {
      both += times;
      need += times * (lo + hi);
    } else {
      (lo ? onlyLower : onlyUpper) += times;
      if (bool(hi) == even)
        forcedWrong += times;
    }
  }
  void print(const char *view) const {
    std::cout << view << " lower=" << onlyLower << " upper=" << onlyUpper
              << " both=" << both << " forced_wrong=" << forcedWrong
              << " pairs=" << inputs << " ambiguous=" << need
              << " errors=" << errors << " minimum=" << best << '\n';
  }
};

void fibers(std::vector<Row> &rows) {
  std::sort(rows.begin(), rows.end(), [](Row a, Row b) {
    return std::tie(a.k, a.d, a.n) < std::tie(b.k, b.d, b.n);
  });
  Cost root, sum;
  bool witness = false;
  for (size_t i = 0; i < rows.size();) {
    const auto k = rows[i].k;
    Answers all, offsets[3];
    Row examples[3]{};
    while (i < rows.size() && rows[i].k == k) {
      const Row r = rows[i++];
      const Hit hit = inspect(r);
      all.add(hit.upper);
      offsets[1 + hit.offset].add(hit.upper);
      if (!hit.offset && !examples[1 + hit.side].k)
        examples[1 + hit.side] = r;
      if (i < rows.size() && rows[i].k == k && rows[i].d == r.d)
        continue;
      // At j=d+1, all rows with denominator exponent <=d have appeared.
      // They remain the complete fiber until the next exponent enters.
      const unsigned next = i < rows.size() && rows[i].k == k ? rows[i].d : 253;
      root.add(all, next - r.d, hit.even);
      for (const auto &a : offsets)
        sum.add(a, next - r.d, hit.even);
    }
    if (!witness && examples[0].k && examples[1].k && examples[2].k) {
      for (auto r : examples)
        std::cout << "collision k=" << k << " side=" << inspect(r).side
                  << " x=" << r.x << " n=" << r.n << " d=" << r.d << '\n';
      witness = true;
    }
  }
  root.print("root");
  sum.print("sum");
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 2)
    fail("expected table path");
  auto rows = norms::read(argv[1]);
  std::map<std::tuple<unsigned, bool, bool, int, int>, Tally> groups;
  struct Gap {
    Count ties = 0, other = 0, wrong = 0;
  };
  std::map<unsigned, Gap> gaps;
  for (Row r : rows) {
    const auto h = inspect(r);
    groups[{r.d, h.high, h.even, h.side, h.offset}].add(r);
    const auto g = std::abs(int(std::bit_width(r.x)) + int(r.d) -
                            int(std::bit_width(r.n)));
    auto &band = gaps[g];
    (h.side ? band.other : band.ties) += copies(r);
    if (h.wrong())
      band.wrong += copies(r);
  }
  for (const auto &[label, g] : groups) {
    const auto [d, high, even, side, offset] = label;
    std::cout << "group d=" << d << " high=" << high << " even=" << even
              << " side=" << side << " offset=" << offset << " rows=" << g.rows
              << " odd=" << g.odd << " larger=" << g.larger
              << " sub=" << g.subnormal << " overflow=" << g.overflow
              << " sx=" << g.sumX << " sn=" << g.sumN << " sk=" << g.sumK
              << " x=" << g.first.x << " n=" << g.first.n << " k=" << g.first.k
              << '\n';
  }
  for (const auto &[g, band] : gaps)
    std::cout << "gap bits=" << g << " ties=" << band.ties
              << " other=" << band.other << " wrong=" << band.wrong << '\n';
  fibers(rows);
  return !std::cout.flush();
}
