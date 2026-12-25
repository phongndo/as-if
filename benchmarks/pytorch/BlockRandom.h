#pragma once

// CPU random fills in blocks, for the default generator.
//
// The serial kernels call CPUGeneratorImpl::random() once per number. Here a contiguous row takes
// whole runs of MT19937 state words, and plain loops temper, convert and scale them, so that the
// compiler can use vectors. All of it runs on the calling thread, as before.
//
// Contract: every number and the generator state afterwards equal those of the serial kernels.
// So the arithmetic below repeats the expressions of core/TransformationHelper.h.

#include <ATen/CPUGeneratorImpl.h>
#include <ATen/core/DistributionsHelper.h>
#include <ATen/cpu/vec/vec.h>
#include <ATen/native/TensorIterator.h>
#include <ATen/native/cpu/Loops.h>
#include <c10/util/bit_cast.h>

#include <algorithm>
#include <cmath>
#include <cstring>
#include <type_traits>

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

// ---- rows ----

// Smaller fills and rows keep the serial loop. For a few numbers it is faster than the blocks.
constexpr int64_t kSmallestFill = 16;
constexpr int64_t kSmallestNormalFill = 16;

// cpu_serial_kernel with a second form for contiguous rows. `one` is the serial kernel's function and
// makes the next number. `row(state, out, n)` stores the same n numbers and leaves the same state.
template <typename T, typename Op, typename Row>
void block_serial_kernel(TensorIteratorBase& iter, CPUGeneratorImpl* generator, Op&& one, const Row& row) {
  if (iter.numel() < kSmallestFill) {
    cpu_serial_kernel(iter, std::forward<Op>(one));
    return;
  }
  TORCH_INTERNAL_ASSERT(iter.ninputs() == 0 && iter.noutputs() == 1);
  TORCH_INTERNAL_ASSERT(!needs_dynamic_casting<Op>::check(iter));
  mt19937_data_pod& state = generator->mutable_engine().mutable_data();
  iter.serial_for_each(
      [&](char** data, const int64_t* strides, int64_t n) {
        if (strides[0] == static_cast<int64_t>(sizeof(T)) && n >= kSmallestFill) {
          row(state, reinterpret_cast<T*>(data[0]), n);
        } else {
          basic_loop(data, strides, 0, n, one);
        }
      },
      {0, iter.numel()});
  iter.cast_outputs();
}

// Other generators draw one number at a time.
template <typename T, typename RNG, typename Op, typename Row>
void block_serial_kernel(TensorIteratorBase& iter, RNG /* generator */, Op&& one, const Row& /* row */) {
  cpu_serial_kernel(iter, std::forward<Op>(one));
}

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

  void operator()(mt19937_data_pod& d, T* out, int64_t n) const {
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

// Stands in for a generator and notes how many words a distribution takes for a number.
struct WordCount {
  int words = 0;
  uint32_t random() {
    words = 1;
    return 0;
  }
  uint64_t random64() {
    words = 2;
    return 0;
  }
};

template <typename T>
struct BlockRandomFromTo {
  uint64_t range;
  int64_t base;

  void operator()(mt19937_data_pod& d, T* out, int64_t n) const {
    const uint64_t range_ = range;
    const int64_t base_ = base;
    // The range from which a number takes two words depends on the build and T. The distribution knows it.
    WordCount count;
    static_cast<void>(uniform_int_from_to_distribution<T>(range_, base_)(&count));
    if (count.words == 2) {
      runs64(d, n, [&](const uint64_t* v, int64_t k) {
        for (int64_t i = 0; i < k; ++i) {
          out[i] = transformation::uniform_int_from_to<T>(v[i], range_, base_);
        }
        out += k;
      });
      return;
    }
    if (range_ >> 32 != 0) { // one word for such a range: only with FBCODE_CAFFE2
      runs32(d, n, [&](const uint32_t* w, int64_t k) {
        for (int64_t i = 0; i < k; ++i) {
          out[i] = transformation::uniform_int_from_to<T>(temper(w[i]), range_, base_);
        }
        out += k;
      });
      return;
    }
    alignas(64) uint32_t r[kStateWords];
    const BlockMod mod(static_cast<uint32_t>(range_));
    runs32(d, n, [&](const uint32_t* w, int64_t k) {
      const BlockMod m = mod;
      for (int64_t i = 0; i < k; ++i) {
        r[i] = m(temper(w[i]));
      }
      for (int64_t i = 0; i < k; ++i) {
        out[i] = static_cast<T>(static_cast<int64_t>(static_cast<uint64_t>(r[i]) + base_));
      }
      out += k;
    });
  }
};

template <typename T>
struct BlockRandom {
  void operator()(mt19937_data_pod& d, T* out, int64_t n) const {
    if constexpr (std::is_same_v<T, double> || std::is_same_v<T, int64_t>) {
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
  }
};

// ---- bernoulli ----

template <typename T>
struct BlockBernoulli {
  double p;

  void operator()(mt19937_data_pod& d, T* out, int64_t n) const {
    static_cast<void>(at::bernoulli_distribution<double>(p)); // refuses a p outside of [0, 1]
    // m * 2^-53 < p for an integer m is m < ceil(p * 2^53), and that product is exact
    const int64_t limit = static_cast<int64_t>(std::ceil(p * 0x1p53));
    constexpr uint64_t mask = (1ULL << 53) - 1;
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
  }
};

}} // namespace at::native::templates::cpu
