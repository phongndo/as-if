#pragma once
#include <ATen/TensorIterator.h>
#include <ATen/core/Generator.h>
#include <optional>

// The five CPU kernels of DistributionKernels.cpp that have a block form.
struct RngKernels {
  void (*uniform)(at::TensorIteratorBase&, double, double, std::optional<at::Generator>);
  void (*normal)(const at::TensorBase&, double, double, std::optional<at::Generator>);
  void (*random)(at::TensorIteratorBase&, std::optional<at::Generator>);
  void (*random_from_to)(at::TensorIteratorBase&, uint64_t, int64_t, std::optional<at::Generator>);
  void (*bernoulli)(const at::TensorBase&, double, std::optional<at::Generator>);
};
extern const RngKernels rng_kernels_DEFAULT, rng_kernels_AVX2, rng_kernels_AVX512;
// PyTorch's own source with the same compiler and flags
extern const RngKernels rng_own_DEFAULT, rng_own_AVX2;
