// C ABI for exercising actual dispatcher registrations. Stage tensor
// inputs once. Include the sort, temporary allocations, NMS and output
// copy on every invocation. Only CPU inference, one thread.
#include <ATen/Parallel.h>
#include <torch/csrc/stable/ops.h>
#include <torch/csrc/stable/stableivalue_conversions.h>
#include <torch/headeronly/util/shim_utils.h>
#include <torch/headeronly/version.h>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>
#include <utility>
#include "clock.h"
#ifdef ORIGINAL
#include "nms.h"
#endif

using torch::headeronly::ScalarType;
using torch::stable::Tensor;

struct Request {
    Tensor boxes, scores;
    double threshold;
};

static void environment() {
    if (at::get_num_threads() != 1 || (_mm_getcsr() & 0xffc0) != 0x1f80)
        std::abort();
}

extern "C" Request *nms_new(int64_t n, unsigned width, const void *xyxy, const void *scores,
                            double threshold, bool strided) {
    environment();
    if (n < 0 || n > INT32_MAX || (width != 4 && width != 8)) std::abort();
    ScalarType t = width == 4 ? ScalarType::Float : ScalarType::Double;
    int64_t step = strided ? 2 : 1;
    Tensor b = torch::stable::empty({n, 4*step}, t);
    Tensor s = torch::stable::empty({n*step}, t);
    auto copy = [&](Tensor &x, const void *src, int64_t count) {
        if (!count) return;
        auto *p = static_cast<unsigned char *>(x.mutable_data_ptr());
        if (!strided) {
            std::memcpy(p, src, count*width);
            return;
        }
        std::memset(p, 0xa5, 2*count*width);
        for (int64_t i = 0; i < count; ++i)
            std::memcpy(p+2*i*width, static_cast<const unsigned char *>(src)+i*width, width);
    };
    copy(b, xyxy, n*4);
    copy(s, scores, n);
    if (strided) {
        b = torch::stable::slice(b, 1, 0, 8, 2);
        s = torch::stable::slice(s, 0, 0, n*2, 2);
    }
    return new Request{std::move(b), std::move(s), threshold};
}

extern "C" void nms_delete(Request *r) { delete r; }

// Validate the staged tensors after the trials, including the allocation
// gaps of the stride-two views created above. All checks are untimed.
extern "C" bool nms_intact(const Request *r, int64_t n, unsigned width, const void *xyxy,
                           const void *scores, bool strided) {
    if (r->boxes.numel() != n*4 || r->scores.numel() != n ||
        (width != 4 && width != 8)) return false;
    auto equal = [&](const Tensor &t, const void *src, int64_t count) {
        if (!count) return true;
        auto *p = static_cast<const unsigned char *>(t.const_data_ptr());
        auto *q = static_cast<const unsigned char *>(src);
        if (!strided) return std::memcmp(p, q, count*width) == 0;
        for (int64_t i = 0; i < count; ++i) {
            if (std::memcmp(p+2*i*width, q+i*width, width)) return false;
            for (unsigned j = 0; j < width; ++j)
                if (p[(2*i+1)*width+j] != 0xa5) return false;
        }
        return true;
    };
    return equal(r->boxes, xyxy, n*4) && equal(r->scores, scores, n);
}

static Tensor run(const char *name, const Request &r) {
#ifdef ORIGINAL
    if (std::strcmp(name, "torchvision::nms") != 0) std::abort();
    return vision::ops::nms(r.boxes, r.scores, r.threshold);
#else
    std::array<StableIValue, 3> args{
        torch::stable::detail::from(r.boxes), torch::stable::detail::from(r.scores),
        torch::stable::detail::from(r.threshold)};
    TORCH_ERROR_CODE_CHECK(torch_call_dispatcher(name, "", args.data(), TORCH_ABI_VERSION));
    return torch::stable::detail::to<Tensor>(args[0]);
#endif
}

#ifndef ORIGINAL
// Untimed fallback control. Only modify this thread's MXCSR during the
// two calls. Keep exception masking enabled and restore the saved word.
extern "C" bool nms_control(const char *name, const Request *request, unsigned mode) {
    environment();
    if (mode >= 16) std::abort();
    unsigned saved = _mm_getcsr();
    unsigned test = 0x1f80 | ((mode&3)<<13) | ((mode&4)<<4) | ((mode&8)<<12);
    _mm_setcsr(test);
    auto ref = run("torchvision::nms", *request);
    _mm_setcsr(test);
    auto got = run(name, *request);
    unsigned after = _mm_getcsr();
    _mm_setcsr(saved);
    return (after & 0xffc0) == test && ref.numel() == got.numel() &&
        (!ref.numel() || !std::memcmp(ref.const_data_ptr<int64_t>(),
                                      got.const_data_ptr<int64_t>(), 8*ref.numel()));
}
#endif

extern "C" uint64_t nms_measure(const char *name, const Request *const *requests, size_t count,
                               int64_t *out, size_t capacity, size_t reps) {
    environment();
    uint64_t start = ns();
    for (size_t i = 0; i < reps; ++i) {
        size_t pos = 0;
        for (size_t j = 0; j < count; ++j) {
            Tensor result = run(name, *requests[j]);
            auto length = result.numel();
            if (length < 0 || static_cast<size_t>(length) >= capacity-pos ||
                result.dim() != 1 || result.scalar_type() != ScalarType::Long ||
                !result.is_contiguous()) std::abort();
            out[pos++] = length;
            if (length) std::memcpy(out+pos, result.const_data_ptr<int64_t>(), 8*length);
            pos += length;
        }
        // A fixed suffix gives a well-defined output for a variable list of indices.
        if (capacity > pos) std::memset(out+pos, 0xff, (capacity-pos)*8);
    }
    uint64_t end = ns();
    environment();
    return end-start;
}
