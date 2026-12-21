// Reconstruct the T4 oracle's independent controls from ordered integer
// sweeps. No CUDA or floating-point operations. A positive binary32
// value reduces to x=A/2^23 in [1,4) by an even power of two. Both the
// root and inverse root are normal throughout the original domain.
#include "../colab/root_oracle.h"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

namespace {
using U = __uint128_t;
constexpr unsigned N = 1u << 23;
constexpr U one = U(1) << 73;

void check(bool ok, unsigned a) {
  if (!ok) {
    std::fprintf(stderr, "direct count failed at A=%u\n", a);
    std::exit(1);
  }
}

uint64_t square(unsigned v) { return uint64_t(v) * v; }

struct Count {
  uint64_t tested = 0, above = 0, below = 0;
  unsigned first = ~0u;
  void add(unsigned input, unsigned bits, unsigned staged) {
    ++tested;
    if (bits == staged)
      return;
    first = std::min(first, input);
    if (staged > bits)
      ++above;
    else
      ++below;
  }
  uint64_t mismatches() const { return above + below; }
};

} // namespace

int main() {
  U gap = one;
  unsigned arg = 0, j = 0, closest = 0;
  Count normal[2], tiny;
  // h/2^23 is RN32(sqrt(x)), d/2^24 is RN32(1/sqrt(x)).
  // As A grows, h increases and d decreases. Track the two crossings
  // independently. The odd squares exclude exact ties.
  unsigned h = N, d = 2 * N;
  for (unsigned parity = 0; parity < 2; parity++) {
    for (unsigned m = N; m < 2 * N; m++) {
      unsigned a = m << parity;
      const uint64_t z = uint64_t(a) << 25;
      while (square(2 * h + 1) < z)
        ++h;
      check(square(2 * h - 1) < z && z < square(2 * h + 1), a);
      while (U(a) * square(2 * d - 1) > one)
        --d;
      const U lo = U(a) * square(2 * d - 1), hi = U(a) * square(2 * d + 1);
      check(lo < one && one < hi && d >= N && d <= 2 * N, a);
      closest +=
          (d > N && one - lo == 5034742) + (d < 2 * N && hi - one == 5034742);
      if (d > N && one - lo < gap) {
        gap = one - lo;
        arg = a;
        j = d - 1;
      }
      if (d < 2 * N && hi - one < gap) {
        gap = hi - one;
        arg = a;
        j = d;
      }
      // The reciprocal numerator is 2^47/h. A tie requires
      // 2^48=h*(2k+1) with k>0, impossible.
      unsigned k = unsigned(((uint64_t(1) << 47) + h / 2) / h);
      check(uint64_t(2 * k - 1) * h < (uint64_t(1) << 48) &&
                uint64_t(2 * k + 1) * h > (uint64_t(1) << 48),
            a);
      unsigned word = (127 + parity) * N + (m - N);
      unsigned direct = 126 * N + d - N;
      check(root_oracle::valid(word, direct) &&
                !root_oracle::valid(word, direct - 1) &&
                !root_oracle::valid(word, direct + 1),
            a);
      normal[parity].add(m - N, d, k);
      // m*2^(-149-s) has subnormal encoding m >> s precisely
      // when the shift is exact. Its unbiased exponent is -126-s.
      for (unsigned s = parity ? 1 : 2; s <= 23 && !(m & ((1u << s) - 1));
           s += 2) {
        unsigned raw = m >> s;
        unsigned answer = direct + (126 + s + parity) / 2 * N;
        check(root_oracle::valid(raw, answer), a);
        tiny.add(raw, d, k);
      }
    }
  }
  for (auto c : {normal[0], normal[1], tiny})
    std::printf("n=%llu staged above=%llu below=%llu first=%08x\n",
                (unsigned long long)c.tested, (unsigned long long)c.above,
                (unsigned long long)c.below, c.first);
  check(tiny.tested == N - 1 && tiny.mismatches() == 1938864 && tiny.first == 3,
        0);
  check(normal[0].tested == N && normal[0].mismatches() == 2907055 &&
            normal[0].first == 1,
        1);
  check(normal[1].tested == N && normal[1].mismatches() == 1455737 &&
            normal[1].first == 2,
        2);
  const uint64_t total =
      127 * (normal[0].mismatches() + normal[1].mismatches()) +
      tiny.mismatches();
  check(total == 556013448 && closest == 1 && gap == 5034742 &&
            arg == 24392134 && j == 9838750,
        arg);
  std::printf("Direct census staged=%llu minimum-gap=%llu A=%u j=%u\n",
              (unsigned long long)total, (unsigned long long)gap, arg, j);
}
