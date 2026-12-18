// Separate CPU dispatcher registrations. The original torchvision NMS
// remains loaded for unsupported inputs and direct comparison.
#include <torch/csrc/stable/library.h>
#include <torch/csrc/stable/ops.h>
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <optional>
#include "StableABICompat.h"
#include "scan.h"
#include "order.h"

namespace asif_nms {
namespace {

using torch::headeronly::ScalarType;
using torch::stable::Tensor;
namespace stable_helpers = vision::ops::stable_helpers;

#ifdef NMS_TRACE
thread_local Rule path;
thread_local int order_path;
extern "C" __attribute__((visibility("default"))) int nms_path() {
    return static_cast<int>(path);
}
extern "C" __attribute__((visibility("default"))) int nms_order() { return order_path; }
inline void order_record(int code) { order_path = code; }
inline void record(Rule rule) { path = rule; }
#else
inline void record(Rule) {}
inline void order_record(int) {}
#endif

Tensor fallback(const Tensor &boxes, const Tensor &scores, double threshold) {
    record(Rule::fallback);
    std::array<StableIValue, 3> args{
        torch::stable::detail::from(boxes), torch::stable::detail::from(scores),
        torch::stable::detail::from(threshold)};
    TORCH_ERROR_CODE_CHECK(torch_call_dispatcher(
        "torchvision::nms", "", args.data(), TORCH_ABI_VERSION));
    return torch::stable::detail::to<Tensor>(args[0]);
}

template<Rule rule>
inline bool pass(float i, float s, Choice c) {
    if constexpr (rule == Rule::twice) return i+i > s-i;
    if constexpr (rule == Rule::half) return iou_half(i, s);
    if constexpr (rule == Rule::residual) return iou_residual(c.plan, i, s);
    float q = i / (s-i);
    if constexpr (rule == Rule::cutoff) return q > std::bit_cast<float>(c.plan.c);
    return q > c.threshold;
}

#include "nms-scalar.inc"

bool ordinary(const Tensor &x) {
    return x.is_cpu() && x.scalar_type() == ScalarType::Float &&
           x.layout() == torch::headeronly::Layout::Strided && !x.is_neg() && !x.is_conj();
}

__attribute__((noinline))
Tensor dispatch(Schedule schedule, Policy policy, const Tensor &boxes, const Tensor &scores,
                double threshold, bool try_sorted = false) {
    order_record(0);
    if ((_mm_getcsr() & 0xffc0) != 0x1f80 || !ordinary(boxes) || !ordinary(scores) ||
        boxes.dim() != 2 || boxes.size(1) != 4 || scores.dim() != 1 ||
        boxes.size(0) != scores.size(0) || boxes.size(0) <= 0 || boxes.size(0) > INT32_MAX)
        return fallback(boxes, scores, threshold);
    auto choice = choose(policy, threshold);
    if (choice.rule == Rule::fallback) return fallback(boxes, scores, threshold);
    record(choice.rule);
    if (schedule == Schedule::scalar) {
        switch (choice.rule) {
            case Rule::promote: return scalar<Rule::promote>(boxes, scores, choice);
            case Rule::cutoff: return scalar<Rule::cutoff>(boxes, scores, choice);
            case Rule::twice: return scalar<Rule::twice>(boxes, scores, choice);
            case Rule::half: return scalar<Rule::half>(boxes, scores, choice);
            case Rule::residual: return scalar<Rule::residual>(boxes, scores, choice);
            default: std::abort();
        }
    }
    auto n = boxes.size(0);
    auto data = torch::stable::contiguous(boxes);
    auto *xyxy = data.const_data_ptr<float>();
    if (reinterpret_cast<uintptr_t>(xyxy) % alignof(float))
        return fallback(boxes, scores, threshold);
    const int64_t *ids = identity.data();
    std::optional<Tensor> order;
    if (try_sorted && n <= static_cast<int64_t>(identity.size()) && scores.is_contiguous() &&
        !(reinterpret_cast<uintptr_t>(scores.const_data_ptr<float>()) % alignof(float)) &&
        descending(scores.const_data_ptr<float>(), n)) {
        order_record(2);
    } else {
        order_record(1);
        order.emplace(std::get<1>(stable_helpers::sort(scores, true, 0, true)));
        if (!order->is_contiguous() || order->scalar_type() != ScalarType::Long ||
            order->numel() != n) return fallback(boxes, scores, threshold);
        ids = order->const_data_ptr<int64_t>();
    }
    auto keep = torch::stable::new_empty(boxes, {n}, ScalarType::Long);
    if (!keep.is_contiguous()) return fallback(boxes, scores, threshold);
    int64_t count = scan(schedule, choice, xyxy, ids, n, keep.mutable_data_ptr<int64_t>());
    if (count < 0) return fallback(boxes, scores, threshold);
    return torch::stable::narrow(keep, 0, 0, count);
}

#define METHODS(F) \
    F(scalar_stock, scalar, original) \
    F(scalar_floor, scalar, floor) \
    F(scalar_twice, scalar, twice) \
    F(scalar_fma, scalar, fused) \
    F(forward_stock, forward, original) \
    F(forward_floor, forward, floor) \
    F(forward_twice, forward, twice) \
    F(forward_fma, forward, fused) \
    F(reverse_stock, reverse, original) \
    F(reverse_floor, reverse, floor) \
    F(reverse_twice, reverse, twice) \
    F(reverse_fma, reverse, fused) \
    F(sorted_forward_stock, forward, original, true) \
    F(sorted_forward_floor, forward, floor, true) \
    F(sorted_forward_twice, forward, twice, true) \
    F(sorted_forward_fma, forward, fused, true) \
    F(sorted_reverse_stock, reverse, original, true) \
    F(sorted_reverse_floor, reverse, floor, true) \
    F(sorted_reverse_twice, reverse, twice, true) \
    F(sorted_reverse_fma, reverse, fused, true)

#define DEFINE(name, schedule, policy, ...) \
    Tensor name(const Tensor &boxes, const Tensor &scores, double threshold) { \
        return dispatch(Schedule::schedule, Policy::policy, boxes, scores, threshold \
                        __VA_OPT__(,) __VA_ARGS__); \
    }
METHODS(DEFINE)

STABLE_TORCH_LIBRARY_FRAGMENT(NMS_NAMESPACE, m) {
#define SCHEMA(name, schedule, policy, ...) \
    m.def(#name "(Tensor dets, Tensor scores, float iou_threshold) -> Tensor");
    METHODS(SCHEMA)
}

STABLE_TORCH_LIBRARY_IMPL(NMS_NAMESPACE, CPU, m) {
#define IMPL(name, schedule, policy, ...) m.impl(#name, TORCH_BOX(&name));
    METHODS(IMPL)
}

}  // namespace
}  // namespace asif_nms
