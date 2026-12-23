// The patched ATen/native/cpu/DistributionTemplates.h, instantiated as DistributionKernels.cpp does it.
// Compiled once per CPU capability, with the flags of cmake/Codegen.cmake.
#include "rng_kernels.h"
#include <ATen/CPUGeneratorImpl.h>
#include <ATen/core/DistributionsHelper.h>
#include <ATen/native/cpu/DistributionTemplates.h>

namespace {
using namespace at;
CPUGeneratorImpl* generator(const std::optional<Generator>& gen) {
  return get_generator_or_default<CPUGeneratorImpl>(gen, at::detail::getDefaultCPUGenerator());
}
} // namespace

#define CONCAT_(a, b) a##b
#define CONCAT(a, b) CONCAT_(a, b)
const RngKernels CONCAT(rng_kernels_, CPU_CAPABILITY) = {
    [](TensorIteratorBase& iter, double from, double to, std::optional<Generator> gen) {
      native::templates::cpu::uniform_kernel(iter, from, to, generator(gen));
    },
    [](const TensorBase& self, double mean, double std, std::optional<Generator> gen) {
      native::templates::cpu::normal_kernel(self, mean, std, generator(gen));
    },
    [](TensorIteratorBase& iter, std::optional<Generator> gen) {
      native::templates::cpu::random_kernel(iter, generator(gen));
    },
    [](TensorIteratorBase& iter, uint64_t range, int64_t base, std::optional<Generator> gen) {
      native::templates::cpu::random_from_to_kernel(iter, range, base, generator(gen));
    },
    [](const TensorBase& self, double p, std::optional<Generator> gen) {
      native::templates::cpu::bernoulli_kernel(self, p, generator(gen));
    }};
