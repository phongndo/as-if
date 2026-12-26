// Compare raw CUDA output words with candidate.c on the device host.
// The word sweep returns both the result and the input used. No expected
// result, class, correction or message is passed to a GPU kernel.
#include "nan_packet.h"
#include <cfenv>
#include <cinttypes>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
#include <xmmintrin.h>

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define __builtin_clz __clz
#include "math_core_device.h"
#undef __builtin_clz
#endif

using Word = uint32_t;
extern "C" float candidate(unsigned index, float x);
struct Pair {
  Word x, result;
};

static constexpr Word Inf = 0x7f800000u;
static constexpr Word Quiet = 0x00400000u;
static constexpr Word Canonical = Inf | Quiet;
static constexpr Word Marker = 0x7fffffffu;
static constexpr Word Sign = 0x80000000u;
static constexpr Word Chunk = 1u << 22;

// No output in this experiment may be 0xffffffff. In the last chunk
// containing that input all arguments are NaNs. There 0x7f7f7f7f is
// impossible as *either* field. A zero fill can hide sinf(+0).
static int poison(Word first, Word n) {
  return uint64_t(first) + n == (1ull << 32) ? 0x7f : 0xff;
}

static void require(bool ok, const char *reason) {
  if (!ok) {
    std::fprintf(stderr, "nan-words: %s\n", reason);
    std::exit(1);
  }
}

#ifdef __CUDACC__
static void checked(cudaError_t status) {
  require(status == cudaSuccess, cudaGetErrorString(status));
}

#define FUNCTION(name)                                                         \
  struct at_##name {                                                           \
    __device__ static float at(float x) { return as_if_##name##_cr(x); }       \
  };
#include "functions.inc"
#undef FUNCTION

template <typename F> __global__ void words(Word first, Word count, Pair *out) {
  Word i = blockDim.x * blockIdx.x + threadIdx.x;
  if (i < count) {
    Word x = first + i;
    out[i] = {x, asif_mc_f2u(F::at(asif_mc_u2f(x)))};
  }
}

static Pair *device;

static void prefill(Word first, Word n) {
  require(n && n <= Chunk && uint64_t(first) + n <= (1ull << 32),
          "chunk bounds");
  checked(cudaMemset(device, poison(first, n), sizeof(Pair) * n));
}

template <typename F> static void run(Word first, Word n, Pair *host) {
  prefill(first, n);
  words<F><<<(n + 255) / 256, 256>>>(first, n, device);
  checked(cudaGetLastError());
  checked(cudaMemcpy(host, device, sizeof(Pair) * n, cudaMemcpyDeviceToHost));
}
#endif

static const struct {
  const char *name;
  void (*launch)(Word, Word, Pair *);
} calls[] = {
#ifdef __CUDACC__
#define FUNCTION(name) {#name, run<at_##name>},
#else
#define FUNCTION(name) {#name, nullptr},
#endif
#include "functions.inc"
#undef FUNCTION
};
static_assert(sizeof(calls) / sizeof(*calls) == 100);

static Word scalar(unsigned f, Word x) {
  float in;
  std::memcpy(&in, &x, 4);
  float y = candidate(f, in);
  Word w;
  std::memcpy(&w, &y, 4);
  return w;
}

// The Apple slot permutation also defines the public byte here. It
// doesn't describe the order in which this driver enumerates inputs.
static unsigned batch(Word x) { return ((x >> 24) ^ (x >> 4)) & 255; }

static unsigned send(Word x) {
  return (x >> 31 << 14) | ((x >> 12 & 1023) << 4) | (x & 15);
}

static Word restore(unsigned high, unsigned msg, Word gpu) {
  if (gpu != Marker)
    return gpu;
  Word sign = msg >> 14;
  Word middle = high ^ (sign ? 255 : 127);
  return (sign << 31) | Canonical | ((msg >> 4 & 1023) << 12) | (middle << 4) |
         (msg & 15);
}

// Two encoders shared across logf and sinf. Neither sees the function.
// An extra non-NaN symbol takes a 16th bit with the existing batch.
// A different public byte lets both infinities reuse the message for
// the negative quiet NaN with zero payload.
static unsigned separate(Word x) { return (x & ~Sign) > Inf ? send(x) : 32768; }

static Word byBatch(unsigned view, unsigned msg, Word gpu) {
  if (gpu == Marker && msg == 32768)
    return Sign | Canonical;
  return restore(view, msg, gpu);
}

static unsigned together(Word x) {
  if ((x & ~Sign) == Inf)
    return 1u << 14;
  return (x >> 31 << 14) | ((x >> 8) & 0x3fff);
}

static Word byLowByte(unsigned low, unsigned msg, Word gpu) {
  if (gpu != Marker)
    return gpu;
  return ((msg >> 14) << 31) | Canonical | ((msg & 0x3fff) << 8) | low;
}

enum class Test { Other, Log, Sin };

// Compute the expected word from the report index and the cumulative
// count, independently of the range and chunk addresses sent to CUDA.
static Word expected(Test test, unsigned block, Word seen) {
  if (test != Test::Other)
    return (block << 28) | seen;
  if (seen < 0x7fffff)
    return Inf + 1 + seen;
  return Sign + Inf + 1 + (seen - 0x7fffff);
}

struct Counts {
  Word seen, misplaced, nan, cpuPropagate, cpuFixed, gpuMarker, gpuFixed;
  Word cpuNotQuiet, gpuNotQuiet, differs, domain, badCPU, badGPU;
  Word nonNaNMarker, wrong, badRestore, badSeparate, badTogether;
};

static void add(Counts &r, Word x, Pair got, Word ref, Test test) {
  r.seen++;
  r.misplaced += got.x != x;
  Word gpu = got.result;
  r.differs += gpu != ref;
  if ((x & ~Sign) > Inf) {
    r.nan++;
    r.cpuPropagate += ref == (x | Quiet);
    r.cpuFixed += ref == Canonical;
    r.gpuMarker += gpu == Marker;
    r.gpuFixed += gpu == Canonical;
    r.cpuNotQuiet += (ref & ~Sign) < Canonical;
    r.gpuNotQuiet += (gpu & ~Sign) < Canonical;
  } else if (test != Test::Other) {
    r.nonNaNMarker += gpu == Marker;
    if (test == Test::Log && x > Sign) {
      r.domain++;
      r.badCPU += ref != Canonical;
      r.badGPU += gpu != Canonical;
    } else if (test == Test::Sin && (x & ~Sign) == Inf) {
      r.domain++;
      r.badCPU += ref != (Sign | Canonical);
      r.badGPU += gpu != Marker;
    } else {
      r.wrong += gpu != ref || (gpu & ~Sign) > Inf;
    }
  }
  if (test != Test::Other) {
    r.badRestore += restore(batch(x), send(x), gpu) != ref;
    r.badSeparate += byBatch(batch(x), separate(x), gpu) != ref;
    r.badTogether += byLowByte(x & 255, together(x), gpu) != ref;
  }
}

static void report(const char *name, Word first, const Counts &r) {
  std::printf("%s %08x %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u\n",
              name, first, r.seen, r.misplaced, r.nan, r.cpuPropagate,
              r.cpuFixed, r.gpuMarker, r.gpuFixed, r.cpuNotQuiet, r.gpuNotQuiet,
              r.differs, r.domain, r.badCPU, r.badGPU, r.nonNaNMarker, r.wrong,
              r.badRestore, r.badSeparate, r.badTogether);
  require(!std::ferror(stdout) && !std::fflush(stdout), "output");
}

// Controls use the same classifier. These injected pairs are synthetic.
// The real sweep below always transfers both fields from the accelerator.
static void controls(unsigned log, unsigned sine) {
  constexpr Word x = 0xffc00001u;
  constexpr Word y = 0xfec00011u;
  require(batch(x) == batch(y) && batch(x) == 255 && send(x) == send(y) &&
              separate(x) != separate(y),
          "batch collision");
  require(scalar(log, x) == x && scalar(log, y) == Canonical, "host controls");
  require(expected(Test::Other, 0, 0x7ffffe) == Marker &&
              expected(Test::Other, 0, 0x7fffff) == 0xff800001u &&
              expected(Test::Other, 0, 0xfffffd) == 0xffffffffu &&
              expected(Test::Log, 2, 0) == 0x20000000u &&
              expected(Test::Sin, 15, 0xfffffff) == 0xffffffffu,
          "ordinal controls");
  struct Trial {
    const char *name;
    Word arg;
    Pair pair;
    Word cpu;
  } edits[] = {
      {"nan", x, {x, Marker}, x},
      {"domain", y, {y, Canonical}, Canonical},
      {"input", x, {x + 1, Marker}, x},
      {"hole", 0, {0, 0}, Inf | Sign},
      {"signal", x, {x, Inf | 1}, Inf | 1},
      {"lost", x, {x, Marker}, x ^ 1},
      {"common", y, {y, Sign | Canonical}, Sign | Canonical},
      {"marker", y, {y, Marker}, Canonical},
      {"merged", x, {x, Canonical}, x},
      {"negative-zero", Sign, {Sign, Inf}, Inf | Sign},
  };
  for (const auto &e : edits) {
    Counts counts{};
    add(counts, e.arg, e.pair, e.cpu, Test::Log);
    report(e.name, e.arg, counts);
  }
  // The compact message and the public byte both collide at +Inf.
  require(batch(Inf) == batch(Canonical) && send(Inf) == send(Canonical) &&
              together(Inf) != together(Canonical),
          "infinity collision");
  for (Word s : {0u, Sign}) {
    Word w = s | Inf;
    Counts r{};
    add(r, w, {w, Marker}, scalar(sine, w), Test::Sin);
    report(s ? "sin-minus" : "sin-plus", w, r);
  }
  Counts bad{};
  add(bad, Inf, {Inf, Canonical}, Canonical, Test::Sin);
  report("sin-shared", Inf, bad);
  // Reproduce the old false pass, then remove a complete pair, an
  // input only or a result only under the current initialization.
  Counts legacy{};
  add(legacy, 0, {0, 0}, scalar(sine, 0), Test::Sin);
  report("zero-fill", 0, legacy);
  Word start = 0x01010101u * poison(0, Chunk);
  Word last = 0x01010101u * poison(0u - Chunk, Chunk);
  Counts hole{}, input{}, output{};
  add(hole, 0, {start, start}, scalar(sine, 0), Test::Sin);
  add(input, ~0u, {last, Marker}, scalar(sine, ~0u), Test::Sin);
  add(output, ~0u, {~0u, last}, scalar(sine, ~0u), Test::Sin);
  report("sin-hole", 0, hole);
  report("last-input", ~0u, input);
  report("last-output", ~0u, output);
  // A duplicate range can return the same pair of words on CPU and GPU.
  Counts duplicate{};
  add(duplicate, expected(Test::Log, 2, 0), {1u << 28, 0}, 0, Test::Log);
  report("duplicate", 1u << 29, duplicate);
  require(restore(batch(x), send(x), Marker) == x &&
              restore(batch(x), send(x) ^ 1u, Marker) != x &&
              restore(batch(x) ^ 1u, send(x), Marker) != x &&
              restore(batch(x), send(x) ^ (1u << 14), Marker) != x,
          "lost low bit, public bit or sign");
}

#ifdef __CUDACC__
static void range(Pair *buf, unsigned f, Word start, Word count, Test test,
                  unsigned block, Counts &r) {
  require((uint64_t)start + count <= (1ull << 32), "wrapped range");
  for (Word pos = 0; pos < count;) {
    Word take = count - pos < Chunk ? count - pos : Chunk;
    calls[f].launch(start + pos, take, buf);
    for (Word i = 0; i < take; i++) {
      Word x = expected(test, block, r.seen);
      add(r, x, buf[i], scalar(f, x), test);
    }
    pos += take;
  }
}

static void check_prefill() {
  for (Word x : {0u, ~0u}) {
    // Deliberately omit the kernel. Check the actual device buffer.
    prefill(x, 1);
    Pair got;
    checked(cudaMemcpy(&got, device, sizeof got, cudaMemcpyDeviceToHost));
    Word fill = x ? 0x7f7f7f7fu : ~0u;
    require(got.x == fill && got.result == fill, "missing-store control");
  }
  std::puts("CUDA omitted launches checked at both endpoints");
}

__global__ void packet_sine(const Word *in, Word *out, unsigned n) {
  unsigned i = blockDim.x * blockIdx.x + threadIdx.x;
  if (i < n)
    out[i] = asif_mc_f2u(as_if_sinf_cr(asif_mc_u2f(in[i])));
}

static Word *packet_source, *packet_result;
static void launch_packet(const Word *in, Word *out, unsigned n) {
  size_t bytes = n * sizeof(Word);
  checked(cudaMemcpy(packet_source, in, bytes, cudaMemcpyHostToDevice));
  checked(cudaMemset(packet_result, 0xff, bytes));
  packet_sine<<<(n + 255) / 256, 256>>>(packet_source, packet_result, n);
  checked(cudaGetLastError());
  checked(cudaMemcpy(out, packet_result, bytes, cudaMemcpyDeviceToHost));
}
#else
static void simulate_sine(const Word *in, Word *out, unsigned n) {
  for (unsigned i = 0; i < n; i++)
    out[i] = i < n - Lanes ? Marker : scalar(2, in[i]);
}
static void simulate_log(const Word *in, Word *out, unsigned n) {
  for (unsigned i = 0; i < n; i++)
    out[i] = i < n - Lanes ? Canonical : scalar(10, in[i]);
}
#endif

static void environment() {
  require(std::fegetround() == FE_TONEAREST &&
              (_mm_getcsr() & 0xffc0) == 0x1f80,
          "requires nearest-even, gradual underflow, masked traps");
}

int main(int argc, char **argv) {
  constexpr unsigned Log = 10, Sin = 2;
  environment();
  require(std::strcmp(calls[Log].name, "logf") == 0 &&
              std::strcmp(calls[Sin].name, "sinf") == 0,
          "function order");
  packet_controls();
#ifndef __CUDACC__
  if (argc == 2 && !std::strcmp(argv[1], "--packets")) {
    std::puts("Simulated markers on the CPU");
    packet_run(CudaSine, simulate_sine, scalar);
    packet_run(AppleLog, simulate_log, scalar);
    environment();
    return 0;
  }
#endif
  require(argc == 1 && argv[0], "command line");
  controls(Log, Sin);
#ifdef __CUDACC__
  int id, n;
  cudaDeviceProp properties{};
  char bus[32];
  checked(cudaGetDeviceCount(&n));
  checked(cudaGetDevice(&id));
  checked(cudaGetDeviceProperties(&properties, id));
  checked(cudaDeviceGetPCIBusId(bus, sizeof bus, id));
  require(n == 1 && id == 0 && !std::strcmp(properties.name, "Tesla T4") &&
              properties.major == 7 && properties.minor == 5,
          "T4 selection");
  std::printf("runtime %d %s %d.%d %s\n", id, properties.name, properties.major,
              properties.minor, bus);
  Pair *host;
  checked(cudaMallocHost(&host, Chunk * sizeof(Pair)));
  checked(cudaMalloc(&device, Chunk * sizeof(Pair)));
  check_prefill();
  checked(cudaMalloc(&packet_source, PacketWords * sizeof(Word)));
  checked(cudaMalloc(&packet_result, PacketWords * sizeof(Word)));
  packet_run(CudaSine, launch_packet, scalar);
  checked(cudaFree(packet_result));
  checked(cudaFree(packet_source));
  for (unsigned f = 0; f < 100; f++) {
    environment();
    if (f == Log || f == Sin) {
      for (Word i = 0; i < 16; i++) {
        Counts r{};
        range(host, f, i << 28, 1u << 28, f == Log ? Test::Log : Test::Sin, i,
              r);
        report(calls[f].name, i << 28, r);
      }
    } else {
      Counts r{};
      range(host, f, Inf + 1, 0x7fffff, Test::Other, 0, r);
      range(host, f, (Sign | Inf) + 1, 0x7fffff, Test::Other, 0, r);
      report(calls[f].name, Inf + 1, r);
    }
  }
  checked(cudaFree(device));
  checked(cudaFreeHost(host));
  checked(cudaDeviceSynchronize());
  std::puts("complete");
#else
  std::puts("host controls only");
#endif
  environment();
}
