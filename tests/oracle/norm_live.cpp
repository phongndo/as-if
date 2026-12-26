// Replay all scales, signs and operand orders. One normalized input
// generates 8*(253-d) distinct pairs. Check the rounded sum and root
// separately from the scalar and vector answers and the selected reference.
#include "../sweep_threads.h"
#include "norm_packet.h"
#include "norm_table.h"
#include <array>
#include <atomic>
#include <cfenv>
#include <charconv>
#include <cstring>
#include <iostream>
#include <string_view>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

using namespace norms;

namespace {
constexpr size_t Batch = 8192;
struct Tally {
  uint64_t rows = 0, pairs = 0, ties = 0, naive = 0, subnormal = 0,
           overflow = 0;
  uint64_t hostWrong = 0, hostOther = 0;
  uint32_t firstX = 0, firstY = 0, got = 0, want = 0;

  void add(const Tally &other) {
    if (!hostWrong && other.hostWrong) {
      firstX = other.firstX;
      firstY = other.firstY;
      got = other.got;
      want = other.want;
    }
    rows += other.rows;
    pairs += other.pairs;
    ties += other.ties;
    naive += other.naive;
    subnormal += other.subnormal;
    overflow += other.overflow;
    hostWrong += other.hostWrong;
    hostOther += other.hostOther;
  }
};

std::vector<Row> rows;
std::vector<Tally> blocks;
std::atomic<size_t> next;
enum Fault {
  Clean,
  Omit,
  Root,
  Sum,
  Naive,
  Scalar,
  Vector,
  Reference,
  Skip,
  Sign,
  Host,
  Repeat,
  Broadcast,
  Rotate
};
Fault fault;

// Encode z * 2^(s-149). A 25-bit coefficient is always even.
uint32_t encode(uint32_t z, unsigned s) {
  const unsigned top = std::bit_width(z) - 1;
  if (s + top <= 23)
    return z << s;
  const uint32_t mantissa = top == 24 ? z >> 1 : z << (23 - top);
  return ((s + top - 23) << 23) + mantissa;
}

bool nearest() {
  if (fegetround() != FE_TONEAREST)
    return false;
#if defined(__x86_64__)
  return (_mm_getcsr() & 0xffc0) == 0x1f80;
#elif defined(__aarch64__)
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  // Reject flushing, alternative handling, enabled traps and directed rounding.
  return !(fpcr & ((7u << 22) | (1u << 15) | (31u << 8) | 3u));
#else
#error "Specify the floating-point controls for this target."
#endif
}

// Full packets below share one magnitude result across all lanes. Rotate
// eight deliberately different answers through every lane as a separate
// check, including both corrections, a true tie, a subnormal and overflow.
unsigned mixed() {
  struct Example {
    uint32_t x, y, correct, cast;
  };
  constexpr Example tests[] = {
      {0x3efff3eb, 0x3c1d5208, 0x3f000001, 0x3f000000},
      {0x41350468, 0x3d60bb2e, 0x413504f3, 0x413504f4},
      {0x7f6eccf8, 0x7eb8807f, 0x7f800000, 0x7f800000},
      {0x4033dc4f, 0x3ea398f7, 0x403504f7, 0x403504f6},
      {0x027fd774, 0x0049e421, 0x02800110, 0x02800110},
      {0x4180010f, 0x3bb505b3, 0x4180010f, 0x41800110},
      {0x3fb4fd67, 0x3cd11a48, 0x3fb504f4, 0x3fb504f4},
      {0x3cffc5d0, 0x3aac8ff8, 0x3d000000, 0x3d000000},
  };
  uint64_t checked = 0;
  for (unsigned order = 0; order < 8; ++order) {
    for (unsigned rotation = 0; rotation < 8; ++rotation) {
      if (fault == Rotate && rotation == 7)
        continue;
      float x[8], y[8];
      for (unsigned i = 0; i < 8; ++i) {
        const auto &t = tests[(i + rotation) % 8];
        unsigned variant = order ^ i;
        x[i] = std::bit_cast<float>((variant & 4 ? t.y : t.x) |
                                    ((variant & 1) << 31));
        y[i] = std::bit_cast<float>((variant & 4 ? t.x : t.y) |
                                    ((variant & 2) << 30));
      }
      NormPacket v;
      memset(&v, 0xff, sizeof(v));
      norm_packet(x, y, &v);
      for (unsigned i = 0; i < 8; ++i) {
        const auto &t = tests[(i + rotation) % 8];
        if (fault == Broadcast)
          v.vector[i] = v.vector[0];
        if (v.naive[i] != t.cast || v.scalar[i] != t.correct ||
            v.reference[i] != t.correct)
          fail("mixed reference");
        if (v.vector[i] != t.correct)
          fail("mixed lanes");
      }
      checked |= uint64_t{1} << (8 * order + rotation);
    }
  }
  if (checked != UINT64_MAX)
    fail("missing rotation");
  return 8 * std::popcount(checked);
}

template <bool control>
void packet(Row r, Hit h, unsigned j, uint64_t before, Tally &out) {
  const uint32_t a = encode(r.x, j - 1), b = encode(r.n, j - 1 - r.d);
  const double u = std::bit_cast<double>(uint64_t(1023 + j - 150) << 52);
  const double root = r.k * u;
  const double sum = (double(r.k) * r.k + h.offset / 16.0) * u * u;
  if (std::bit_cast<float>(a) != r.x * u ||
      std::bit_cast<float>(b) != r.n * (u / (1u << r.d)))
    fail("input scaling");

  const uint32_t lower = (j << 23) + r.k / 2;
  const uint32_t want = lower + h.upper;
  const uint32_t naive = lower + !h.even;
  float x[8], y[8];
  for (unsigned lane = 0; lane < 8; ++lane) {
    const uint32_t sx = (lane & 1) << 31, sy = (lane & 2) << 30;
    x[lane] = std::bit_cast<float>((lane & 4 ? b : a) | sx);
    y[lane] = std::bit_cast<float>((lane & 4 ? a : b) | sy);
  }
  if constexpr (control) {
    if (fault == Sign)
      x[7] = -x[7];
  }
  NormPacket v;
  // A non-finite sentinel also catches an unwritten result at overflow.
  memset(&v, 0xff, sizeof(v));
  norm_packet(x, y, &v);
  if constexpr (control) {
    if (fault == Host)
      v.host[1] = 0xffffffff;
    if (fault == Root)
      v.rounded_root[0] = 0;
    if (fault == Sum)
      v.rounded_sum[2] = 0;
    if (fault == Naive)
      v.naive[3] ^= 1;
    if (fault == Scalar)
      v.scalar[4] ^= 1;
    if (fault == Vector)
      v.vector[7] ^= 1;
    if (fault == Reference)
      v.reference[6] ^= 1;
  }
  for (unsigned lane = 0; lane < 8; ++lane) {
    const uint32_t wx = std::bit_cast<uint32_t>(x[lane]);
    const uint32_t wy = std::bit_cast<uint32_t>(y[lane]);
    if ((wx & 0x7fffffff) != (lane < 4 ? a : b) ||
        (wy & 0x7fffffff) != (lane < 4 ? b : a) ||
        (wx >> 31) + 2 * (wy >> 31) != lane % 4)
      fail("input order");
    if (v.rounded_sum[lane] != sum)
      fail("binary64 sum");
    if (v.rounded_root[lane] != root)
      fail("binary64 root");
    if (v.naive[lane] != naive)
      fail("narrowing");
    if (v.scalar[lane] != want)
      fail("scalar correction");
    if (v.vector[lane] != want)
      fail("vector correction");
    if (v.reference[lane] != want)
      fail("reference kernel");
    if (v.host[lane] > 0x7f800000)
      fail("invalid host word");
    if (v.host[lane] != want) {
      if (!out.hostWrong++) {
        out.firstX = wx;
        out.firstY = wy;
        out.got = v.host[lane];
        out.want = want;
      }
      out.hostOther += v.host[lane] != naive;
    }
    out.naive += v.naive[lane] != want;
    out.subnormal += std::min(a, b) < (1u << 23);
    out.overflow += want == 0x7f800000;
    out.ties += !r.d;
    ++out.pairs;
  }
  // Recover j from the value the kernel actually produced. The ordinal
  // comes from completed calls, independently of the requested exponent.
  unsigned exponent = std::bit_cast<uint64_t>(v.rounded_root[0]) >> 52;
  if (exponent != 1023 - 126 + r.d + (out.pairs - before) / 8)
    fail("scale order");
}

void *scan(void *) {
  for (size_t i; (i = next++) < blocks.size();) {
    if (!nearest())
      fail("rounding mode");
    Tally &out = blocks[i];
    const auto end = std::min((i + 1) * Batch, rows.size());
    for (size_t t = i * Batch; t < end; ++t) {
      if (!t && fault == Skip)
        continue;
      const Row r = rows[t];
      const Hit hit = inspect(r);
      const auto before = out.pairs;
      for (unsigned j = r.d + 1; j <= 253; ++j) {
        if (!t && fault == Repeat && j == 100) {
          packet<false>(r, hit, j + 1, before, out);
        } else if (!t && fault && j == 253) {
          if (fault != Omit)
            packet<true>(r, hit, j, before, out);
        } else {
          packet<false>(r, hit, j, before, out);
        }
      }
      if (out.pairs - before != 8 * copies(r))
        fail("missing scale");
      ++out.rows;
    }
    if (!nearest())
      fail("rounded with changed mode");
  }
  return nullptr;
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 3 && argc != 4)
    fail("expected table path, threads and optional fault");
  unsigned jobs;
  auto end = argv[2] + strlen(argv[2]);
  auto parsed = std::from_chars(argv[2], end, jobs);
  if (parsed.ec != std::errc() || parsed.ptr != end || jobs < 1 || jobs > 256)
    fail("threads");
  if (argc == 4) {
    constexpr std::array names{"omit",   "root",      "sum",  "naive", "scalar",
                               "vector", "reference", "skip", "sign",  "host",
                               "repeat", "broadcast", "rotate"};
    auto i = std::find(names.begin(), names.end(), std::string_view(argv[3]));
    if (i == names.end())
      fail("unknown fault");
    fault = Fault(1 + (i - names.begin()));
  }
  if (!nearest())
    fail("rounding mode");
  const unsigned variety = mixed();
  rows = norms::read(argv[1]);
  blocks.resize((rows.size() + Batch - 1) / Batch);
  SweepThread pool[256];
  for (unsigned i = 0; i < jobs; ++i)
    sweep_start(pool + i, scan, nullptr);
  for (unsigned i = 0; i < jobs; ++i)
    sweep_join(pool + i);

  Tally out;
  for (size_t i = 0; i < blocks.size(); ++i) {
    if (blocks[i].rows != std::min(Batch, rows.size() - i * Batch))
      fail("missing row");
    out.add(blocks[i]);
  }
  std::cout << "live rows=" << out.rows << " calls=" << out.pairs
            << " mixed=" << variety
            << " ties=" << out.ties << " wrong=" << out.naive
            << " sub=" << out.subnormal << " overflow=" << out.overflow
            << " host_wrong=" << out.hostWrong
            << " host_other=" << out.hostOther << " x=" << out.firstX
            << " y=" << out.firstY << " got=" << out.got << " want=" << out.want
            << '\n';
  return !std::cout.flush();
}
