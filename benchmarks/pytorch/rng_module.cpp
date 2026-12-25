// A Python module that switches the CPU kernels of an unmodified PyTorch wheel between its own (stock), the
// same source compiled here (unpatched) and the block kernels, by writing the pointers that DispatchStub
// caches. So all arms run in one process
// behind the same dispatcher, and PyTorch need not be built.
#include <Python.h>
#include <bits/stdc++.h>
#define private public // DispatchStub::impl
#include <ATen/native/DispatchStub.h>
#undef private
#include <ATen/native/UnaryOps.h>
#include "rng_kernels.h"

namespace {
using namespace at::native;

template <typename Stub, typename F>
void set(Stub& stub, F f) {
  stub.impl.cpu_dispatch_ptr.store(reinterpret_cast<void*>(f));
}

void apply(const RngKernels& k) {
  set(uniform_stub, k.uniform);
  set(normal_stub, k.normal);
  set(random_stub, k.random);
  set(random_from_to_stub, k.random_from_to);
  set(bernoulli_scalar_stub, k.bernoulli);
}

// What the wheel registered for a capability. It has nothing for AVX-512 and runs AVX2 there.
#define STOCK(CAP)                                                                                 \
  RngKernels{decltype(uniform_stub)::CAP, decltype(normal_stub)::CAP, decltype(random_stub)::CAP, \
             decltype(random_from_to_stub)::CAP, decltype(bernoulli_scalar_stub)::CAP}

// Kernels that only fail. A workload that finishes with them reached none of the five.
template <typename... A>
void trap(A...) {
  throw std::runtime_error("a random kernel was reached");
}

PyObject* use(PyObject*, PyObject* name) {
  const std::map<std::string, RngKernels> sets = {{"stock-DEFAULT", STOCK(DEFAULT)}, {"stock-AVX2", STOCK(AVX2)},
                                                  {"stock-AVX512", STOCK(AVX2)}, {"trap", {trap, trap, trap, trap, trap}},
                                                  {"block-DEFAULT", rng_kernels_DEFAULT}, {"block-AVX2", rng_kernels_AVX2},
                                                  {"block-AVX512", rng_kernels_AVX512},
                                                  {"unpatched-DEFAULT", rng_own_DEFAULT}, {"unpatched-AVX2", rng_own_AVX2},
                                                  {"unpatched-AVX512", rng_own_AVX2}};
  const char* s = PyUnicode_AsUTF8(name);
  const auto found = s ? sets.find(s) : sets.end();
  if (found == sets.end()) {
    PyErr_SetString(PyExc_ValueError, "unknown kernels");
    return nullptr;
  }
  apply(found->second);
  Py_RETURN_NONE;
}

PyObject* avx512(PyObject*, PyObject*) { // whether the wheel has AVX-512 kernels of its own
  const RngKernels k = STOCK(AVX512);
  return PyBool_FromLong(k.uniform || k.normal || k.random || k.random_from_to || k.bernoulli);
}

PyMethodDef methods[] = {{"use", use, METH_O, nullptr}, {"avx512", avx512, METH_NOARGS, nullptr}, {nullptr, nullptr, 0, nullptr}};
PyModuleDef module = {PyModuleDef_HEAD_INIT, "rng", nullptr, -1, methods, nullptr, nullptr, nullptr, nullptr};
} // namespace

PyMODINIT_FUNC PyInit_rng() {
  return PyModule_Create(&module);
}
