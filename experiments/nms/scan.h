#ifndef AS_IF_NMS_SCAN_H
#define AS_IF_NMS_SCAN_H

#include <bit>
#include <cstdint>
#include "iou.h"

namespace asif_nms {

enum class Schedule { scalar, forward, reverse };
enum class Policy { original, floor, twice, fused };
enum class Rule { fallback, promote, cutoff, twice, half, residual };

struct Choice {
    Rule rule;
    iou_plan plan;
    double threshold;
};

inline Choice choose(Policy policy, double t) {
    Choice result{Rule::fallback, {}, t};
    if (policy == Policy::original) {
        result.rule = Rule::promote;
    } else if (policy == Policy::floor) {
        auto u = std::bit_cast<uint64_t>(t);
        if (promote_range(u)) {
            result.rule = Rule::cutoff;
            result.plan.c = promote_floor(u);
        }
    } else if (iou_plan32(t, &result.plan)) {
        if (result.plan.c != 0x3f000000) result.rule = Rule::residual;
        else result.rule = policy == Policy::twice ? Rule::twice : Rule::half;
    }
    return result;
}

inline bool needs_area(Rule rule) {
    return rule == Rule::half || rule == Rule::twice || rule == Rule::residual;
}

// n is positive and at most INT32_MAX. Boxes are n rows of four
// contiguous floats. order is a permutation of [0,n). keep has n
// disjoint writable slots. Only the forward and reverse schedules enter.
// Return -1 before selection on a failed guard.
int64_t scan(Schedule schedule, Choice choice, const float *boxes, const int64_t *order,
             int64_t n, int64_t *keep);

}  // namespace asif_nms
#endif
