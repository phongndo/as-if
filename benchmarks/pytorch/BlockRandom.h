#pragma once

// CPU random fills in blocks, for the default generator.
//
// The serial kernels call CPUGeneratorImpl::random() once per number. Here a contiguous row takes
// whole runs of MT19937 state words, and plain loops temper, convert and scale them, so that the
// compiler can use vectors. For large rows each thread first moves its own copy of the engine to
// its exact place in the one serial stream.
//
// Contract: every number and the generator state afterwards equal those of the serial kernels.
// So the arithmetic below repeats the expressions of core/TransformationHelper.h.

#include <ATen/CPUGeneratorImpl.h>
#include <ATen/Parallel.h>
#include <ATen/core/DistributionsHelper.h>
#include <ATen/cpu/vec/vec.h>
#include <ATen/native/TensorIterator.h>
#include <c10/util/bit_cast.h>

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstring>
#include <memory>
#include <vector>

#ifndef ATEN_RANDOM_GRAIN
#define ATEN_RANDOM_GRAIN (1 << 17) // fewest numbers for one thread
#endif
#ifndef ATEN_RANDOM_JUMP
#define ATEN_RANDOM_JUMP 12000 // refreshes of the state that cost as much as one jump
#endif

namespace at::native::templates::cpu {
namespace {

constexpr int64_t kStateWords = MERSENNE_STATE_N;

// ---- the engine in vectors ----
//
// These repeat mt19937_engine::operator() and next_state. As members they would be one function for
// all CPU capabilities, and the linker could keep a copy that the CPU does not have.

inline uint32_t temper(uint32_t y) {
  y ^= y >> 11;
  y ^= (y << 7) & 0x9d2c5680;
  y ^= (y << 15) & 0xefc60000;
  y ^= y >> 18;
  return y;
}

inline uint32_t twist(uint32_t u, uint32_t v) {
  return (((u & UMASK) | (v & LMASK)) >> 1) ^ ((0u - (v & 1)) & MATRIX_A);
}

// Computes the next 624 state words. Each loop reads words ahead of the one it writes, or at least
// 227 behind it, so the compiler can use vectors.
inline void refresh(mt19937_data_pod& d) {
  constexpr int N = MERSENNE_STATE_N;
  constexpr int M = MERSENNE_STATE_M;
  uint32_t* p = d.state_.data();
  d.left_ = N;
  d.next_ = 0;
  for (int j = 0; j < N - M; ++j) {
    p[j] = p[j + M] ^ twist(p[j], p[j + 1]);
  }
  for (int j = N - M; j < N - 1; ++j) {
    p[j] = p[j + M - N] ^ twist(p[j], p[j + 1]);
  }
  p[N - 1] = p[M - 1] ^ twist(p[N - 1], p[0]);
}

// ---- runs of the serial stream ----

inline uint32_t next32(mt19937_data_pod& d) {
  if (--d.left_ == 0) {
    refresh(d);
  }
  return temper(d.state_[d.next_++]);
}

inline uint64_t next64(mt19937_data_pod& d) {
  const uint64_t hi = next32(d);
  const uint64_t lo = next32(d);
  return (hi << 32) | lo;
}

// Refreshes the state if no word is left, and returns how many are. The caller takes at least one.
inline int64_t words_left(mt19937_data_pod& d) {
  if (d.left_ == 1) {
    refresh(d);
    d.left_ = MERSENNE_STATE_N + 1;
  }
  return d.left_ - 1;
}

inline void take(mt19937_data_pod& d, int64_t words) {
  d.left_ -= static_cast<int>(words);
  d.next_ += static_cast<uint32_t>(words);
}

// Calls f(words, count) for the next n state words, not tempered, in runs of at most 624.
template <typename F>
void runs32(mt19937_data_pod& d, int64_t n, const F& f) {
  while (n > 0) {
    const int64_t k = std::min(n, words_left(d));
    f(d.state_.data() + d.next_, k);
    take(d, k);
    n -= k;
  }
}

// Calls f(values, count) for the next n values of random64(), in runs of at most 312.
template <typename F>
void runs64(mt19937_data_pod& d, int64_t n, const F& f) {
  alignas(64) uint32_t t[kStateWords];
  alignas(64) uint64_t v[kStateWords / 2];
  while (n > 0) {
    const int64_t k = std::min(n, words_left(d) / 2);
    if (k == 0) { // one word left: this pair crosses the refresh
      v[0] = next64(d);
      f(v, 1);
      --n;
      continue;
    }
    const uint32_t* w = d.state_.data() + d.next_;
    for (int64_t i = 0; i < 2 * k; ++i) {
      t[i] = temper(w[i]);
    }
    for (int64_t i = 0; i < k; ++i) { // the first word is the high half
      uint64_t x;
      std::memcpy(&x, t + 2 * i, sizeof x);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
      v[i] = x;
#else
      v[i] = (x << 32) | (x >> 32);
#endif
    }
    f(v, k);
    take(d, 2 * k);
    n -= k;
  }
}

// ---- jump ahead ----
//
// The refresh is linear over GF(2). So x[i + J] is the xor of x[i + k] over the terms t^k of
// t^J mod p, where p is the characteristic polynomial, of degree 19937 (Haramoto, Matsumoto,
// Nishimura, Panneton and L'Ecuyer 2008).

constexpr int kDegree = 19937;
constexpr int kPolyWords = kDegree / 64 + 1;
using Poly = std::array<uint64_t, 2 * kPolyWords + 2>;

// Exponents of p below 19937, from the formula of Matsumoto and Nishimura (1998), with a = MATRIX_A:
// p = ((t^623 + t^396)^31 + sum of a_i (t^623 + t^396)^(30 - i)) (t^624 + t^397) + a_31.
inline const std::vector<int>& characteristic_terms() {
  static const std::vector<int> terms = [] {
    std::vector<char> p{1};
    const auto times = [&p](int high, int low) { // p *= t^high + t^low
      std::vector<char> r(p.size() + high, 0);
      for (size_t i = 0; i < p.size(); ++i) {
        r[i + high] ^= p[i];
        r[i + low] ^= p[i];
      }
      p = std::move(r);
    };
    for (int i = 0; i < 31; ++i) {
      times(MERSENNE_STATE_N - 1, MERSENNE_STATE_M - 1);
      p[0] ^= (MATRIX_A >> i) & 1;
    }
    times(MERSENNE_STATE_N, MERSENNE_STATE_M);
    p[0] ^= MATRIX_A >> 31;
    std::vector<int> e;
    for (int i = 0; i < kDegree; ++i) {
      if (p[i]) {
        e.push_back(i);
      }
    }
    return e;
  }();
  return terms;
}

inline void xor_at(Poly& a, int bit, uint64_t v) {
  a[bit >> 6] ^= v << (bit & 63);
  if (bit & 63) {
    a[(bit >> 6) + 1] ^= v >> (64 - (bit & 63));
  }
}

// a mod p. The second term of p is t^19314, so no word changes itself.
inline void reduce(Poly& a) {
  const auto& terms = characteristic_terms();
  for (int w = 2 * kPolyWords; w >= kPolyWords; --w) {
    const uint64_t v = std::exchange(a[w], 0);
    for (const int e : terms) {
      xor_at(a, 64 * w - kDegree + e, v);
    }
  }
  constexpr int top = kDegree & 63;
  const uint64_t v = a[kPolyWords - 1] >> top;
  a[kPolyWords - 1] &= (uint64_t(1) << top) - 1;
  for (const int e : terms) {
    xor_at(a, e, v);
  }
}

inline uint64_t spread_bits(uint32_t x) { // bit i moves to bit 2 i, which squares a polynomial
  uint64_t v = x;
  v = (v | (v << 16)) & 0x0000ffff0000ffffULL;
  v = (v | (v << 8)) & 0x00ff00ff00ff00ffULL;
  v = (v | (v << 4)) & 0x0f0f0f0f0f0f0f0fULL;
  v = (v | (v << 2)) & 0x3333333333333333ULL;
  return (v | (v << 1)) & 0x5555555555555555ULL;
}

inline Poly power_of_t(uint64_t j) { // t^j mod p
  int s = 0;
  while ((j >> s) >= kDegree) {
    ++s;
  }
  Poly g{};
  g[(j >> s) >> 6] = uint64_t(1) << ((j >> s) & 63);
  while (s-- > 0) {
    Poly q{};
    for (int i = 0; i < kPolyWords; ++i) {
      q[2 * i] = spread_bits(static_cast<uint32_t>(g[i]));
      q[2 * i + 1] = spread_bits(static_cast<uint32_t>(g[i] >> 32));
    }
    if ((j >> s) & 1) {
      for (int i = 2 * kPolyWords; i > 0; --i) {
        q[i] = (q[i] << 1) | (q[i - 1] >> 63);
      }
      q[0] <<= 1;
    }
    reduce(q);
    g = q;
  }
  return g;
}

// The state after `count` > 0 refreshes. The low 31 bits of its first word are right only after one more.
inline void jump(mt19937_data_pod& d, uint64_t count) {
  const Poly g = power_of_t(count * MERSENNE_STATE_N);
  constexpr int blocks = kDegree / MERSENNE_STATE_N + 2;
  std::vector<uint32_t> x(blocks * MERSENNE_STATE_N);
  for (int b = 0; b < blocks; ++b) {
    std::copy(d.state_.begin(), d.state_.end(), x.begin() + b * MERSENNE_STATE_N);
    refresh(d);
  }
  alignas(64) uint32_t sum[MERSENNE_STATE_N] = {};
  const uint32_t* at[8];
  int n = 0;
  for (int w = 0; w < kPolyWords; ++w) {
    for (uint64_t v = g[w]; v; v &= v - 1) {
      at[n++] = x.data() + 64 * w + std::countr_zero(v);
      if (n == 8) {
        for (int i = 0; i < MERSENNE_STATE_N; ++i) {
          sum[i] ^= at[0][i] ^ at[1][i] ^ at[2][i] ^ at[3][i] ^ at[4][i] ^ at[5][i] ^ at[6][i] ^ at[7][i];
        }
        n = 0;
      }
    }
  }
  while (n-- > 0) {
    for (int i = 0; i < MERSENNE_STATE_N; ++i) {
      sum[i] ^= at[n][i];
    }
  }
  std::copy(sum, sum + MERSENNE_STATE_N, d.state_.begin());
}

// The state after `words` more outputs.
inline void discard(mt19937_data_pod& d, int64_t words) {
  if (words <= 0) {
    return;
  }
  const int64_t last = MERSENNE_STATE_N - d.left_ + words; // place of the last word, counted from the first word of this block
  int64_t refreshes = last / MERSENNE_STATE_N;
  if (refreshes == 0) { // next_ may differ from the place that left_ gives, in a state from set_state
    take(d, words);
    return;
  }
  if (refreshes > ATEN_RANDOM_JUMP) {
    jump(d, refreshes - 1);
    refreshes = 1;
  }
  for (; refreshes > 0; --refreshes) {
    refresh(d);
  }
  d.next_ = static_cast<uint32_t>(last % MERSENNE_STATE_N) + 1;
  d.left_ = MERSENNE_STATE_N + 1 - static_cast<int>(d.next_);
}

// ---- rows ----

// Calls row(state, out, n), on several threads if that pays. `per` words belong to one number, and
// every part but the last is a multiple of `unit`.
template <typename T, typename Row>
void split_row(mt19937_data_pod& d, T* out, int64_t n, int64_t per, int64_t unit, int64_t grain, const Row& row) {
  const int64_t threads = at::in_parallel_region() ? 1 : std::min<int64_t>(at::get_num_threads(), n / grain);
  if (threads <= 1) {
    row(d, out, n);
    return;
  }
  const int64_t step = at::divup(at::divup(n, threads), unit) * unit;
  const mt19937_data_pod start = d;
  at::parallel_for(0, threads, 1, [&](int64_t first, int64_t end) {
    for (int64_t t = first; t < end; ++t) {
      const int64_t from = t * step;
      const int64_t to = std::min(n, from + step);
      if (from >= to) {
        continue;
      }
      mt19937_data_pod part = start;
      discard(part, from * per);
      row(part, out + from, to - from);
      if (to == n) {
        d = part;
      }
    }
  });
}

// Fills iter in the order of cpu_serial_kernel: contiguous rows by row(state, out, n), others by one(state).
template <typename T, typename Row, typename One>
void fill_random(TensorIteratorBase& iter, mt19937_data_pod& d, int64_t per, const Row& row, const One& one) {
  constexpr int64_t smallest = 16;
  iter.serial_for_each(
      [&](char** data, const int64_t* strides, int64_t n) {
        char* p = data[0];
        if (strides[0] == static_cast<int64_t>(sizeof(T)) && n >= smallest) {
          split_row(d, reinterpret_cast<T*>(p), n, per, 1, ATEN_RANDOM_GRAIN, row);
          return;
        }
        for (int64_t i = 0; i < n; ++i, p += strides[0]) {
          *reinterpret_cast<T*>(p) = one(d);
        }
      },
      {0, iter.numel()});
}

template <typename T>
constexpr bool wide = std::is_same_v<T, double> || std::is_same_v<T, int64_t>;

// ---- uniform ----

// The low 53 bits of v, exact. AVX2 has no conversion from 64-bit integers.
inline double low53(uint64_t v) {
  const double hi = c10::bit_cast<double>(((v >> 32) & 0x1fffff) | 0x4530000000000000ULL); // 2^84 + 2^32 hi
  const double lo = c10::bit_cast<double>((v & 0xffffffff) | 0x4330000000000000ULL); // 2^52 + lo
  return (hi - (0x1p84 + 0x1p52)) + lo;
}

template <typename T>
struct BlockUniform {
  using op_t = at::opmath_type<T>;
  op_t from, to;
  T from_scalar, to_scalar;

  // the float to T cast can round up to the upper bound
  T clamp(op_t x) const {
    const T value = static_cast<T>(x);
    return value == to_scalar ? from_scalar : value;
  }

  T one(mt19937_data_pod& d) const {
    if constexpr (std::is_same_v<T, double>) {
      return clamp(transformation::uniform_real<op_t>(next64(d), from, to));
    } else {
      return clamp(transformation::uniform_real<op_t>(next32(d), from, to));
    }
  }

  void row(mt19937_data_pod& d, T* out, int64_t n) const {
    const BlockUniform u = *this;
    if constexpr (std::is_same_v<T, double>) {
      runs64(d, n, [&](const uint64_t* v, int64_t k) {
        for (int64_t i = 0; i < k; ++i) {
          const double x = low53(v[i]) * 0x1p-53;
          out[i] = u.clamp(x * (u.to - u.from) + u.from);
        }
        out += k;
      });
    } else if constexpr (std::is_same_v<T, float>) {
      runs32(d, n, [&](const uint32_t* w, int64_t k) {
        for (int64_t i = 0; i < k; ++i) {
          out[i] = u.clamp(transformation::uniform_real<float>(temper(w[i]), u.from, u.to));
        }
        out += k;
      });
    } else {
      alignas(64) float x[kStateWords];
      alignas(64) float y[kStateWords];
      const float top = static_cast<float>(u.to_scalar);
      runs32(d, n, [&](const uint32_t* w, int64_t k) {
        for (int64_t i = 0; i < k; ++i) {
          x[i] = transformation::uniform_real<float>(temper(w[i]), u.from, u.to);
        }
        vec::convert<float, T>(x, out, k);
        vec::convert<T, float>(out, y, k);
        int hit = 0;
        for (int64_t i = 0; i < k; ++i) {
          hit |= y[i] == top;
        }
        for (int64_t i = 0; hit && i < k; ++i) {
          out[i] = u.clamp(x[i]);
        }
        out += k;
      });
    }
  }
};

// ---- integers ----

// v % divisor by a multiplication and shifts (Granlund and Montgomery 1994), for all 32-bit v.
struct BlockMod {
  uint32_t divisor, magic = 0;
  int first, second;
  explicit BlockMod(uint32_t d) : divisor(d) {
    int l = 0;
    while (l < 32 && (uint64_t(1) << l) < d) {
      ++l;
    }
    magic = static_cast<uint32_t>((((uint64_t(1) << l) - d) << 32) / d + 1);
    first = std::min(l, 1);
    second = std::max(l - 1, 0);
  }
  uint32_t operator()(uint32_t v) const {
    const uint32_t t = static_cast<uint32_t>((static_cast<uint64_t>(magic) * v) >> 32);
    return v - ((t + ((v - t) >> first)) >> second) * divisor;
  }
};

template <typename T>
void block_random_from_to(TensorIteratorBase& iter, uint64_t range, int64_t base, CPUGeneratorImpl* generator) {
  const bool pairs = range >= 1ULL << 28; // as in uniform_int_from_to_distribution
  fill_random<T>(
      iter, generator->mutable_engine().mutable_data(), pairs ? 2 : 1,
      [&](mt19937_data_pod& d, T* out, int64_t n) {
        if (pairs) {
          runs64(d, n, [&](const uint64_t* v, int64_t k) {
            for (int64_t i = 0; i < k; ++i) {
              out[i] = transformation::uniform_int_from_to<T>(v[i], range, base);
            }
            out += k;
          });
          return;
        }
        alignas(64) uint32_t r[kStateWords];
        const BlockMod mod(static_cast<uint32_t>(range));
        runs32(d, n, [&](const uint32_t* w, int64_t k) {
          const BlockMod m = mod;
          for (int64_t i = 0; i < k; ++i) {
            r[i] = m(temper(w[i]));
          }
          for (int64_t i = 0; i < k; ++i) {
            out[i] = static_cast<T>(static_cast<int64_t>(static_cast<uint64_t>(r[i]) + base));
          }
          out += k;
        });
      },
      [&](mt19937_data_pod& d) -> T {
        return pairs ? transformation::uniform_int_from_to<T>(next64(d), range, base)
                     : transformation::uniform_int_from_to<T>(next32(d), range, base);
      });
}

template <typename T>
void block_random(TensorIteratorBase& iter, CPUGeneratorImpl* generator) {
  fill_random<T>(
      iter, generator->mutable_engine().mutable_data(), wide<T> ? 2 : 1,
      [](mt19937_data_pod& d, T* out, int64_t n) {
        if constexpr (wide<T>) {
          runs64(d, n, [&](const uint64_t* v, int64_t k) {
            for (int64_t i = 0; i < k; ++i) {
              out[i] = transformation::uniform_int<T>(v[i]);
            }
            out += k;
          });
        } else {
          alignas(64) uint32_t r[kStateWords];
          runs32(d, n, [&](const uint32_t* w, int64_t k) {
            if constexpr (std::is_integral_v<T>) { // a power of two
              for (int64_t i = 0; i < k; ++i) {
                r[i] = temper(w[i]);
              }
              for (int64_t i = 0; i < k; ++i) {
                out[i] = transformation::uniform_int<T>(r[i]);
              }
            } else {
              const BlockMod m((1u << std::numeric_limits<T>::digits) + 1);
              for (int64_t i = 0; i < k; ++i) {
                r[i] = m(temper(w[i]));
              }
              for (int64_t i = 0; i < k; ++i) {
                out[i] = static_cast<T>(r[i]);
              }
            }
            out += k;
          });
        }
      },
      [](mt19937_data_pod& d) -> T {
        if constexpr (wide<T>) {
          return transformation::uniform_int<T>(next64(d));
        } else {
          return transformation::uniform_int<T>(next32(d));
        }
      });
}

// ---- bernoulli ----

template <typename T>
void block_bernoulli(TensorIteratorBase& iter, double p, CPUGeneratorImpl* generator) {
  // m * 2^-53 < p for an integer m is m < ceil(p * 2^53), and that product is exact
  const int64_t limit = static_cast<int64_t>(std::ceil(p * 0x1p53));
  constexpr uint64_t mask = (1ULL << 53) - 1;
  fill_random<T>(
      iter, generator->mutable_engine().mutable_data(), 2,
      [&](mt19937_data_pod& d, T* out, int64_t n) {
        alignas(64) int32_t r[kStateWords / 2];
        runs64(d, n, [&](const uint64_t* v, int64_t k) {
          const int64_t top = limit;
          for (int64_t i = 0; i < k; ++i) {
            r[i] = static_cast<int64_t>(v[i] & mask) < top;
          }
          for (int64_t i = 0; i < k; ++i) {
            out[i] = static_cast<T>(static_cast<float>(r[i]));
          }
          out += k;
        });
      },
      [&](mt19937_data_pod& d) -> T {
        return static_cast<T>(static_cast<float>(static_cast<int64_t>(next64(d) & mask) < limit));
      });
}

}} // namespace at::native::templates::cpu
