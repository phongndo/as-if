#ifndef AS_IF_NMS_IOU_H
#define AS_IF_NMS_IOU_H

#include "../divide/plan.h"
#include "../divide/promote.h"

/* Runtime setup for binary32 boxes, binary64 threshold. See
 * AsIf.NMS.IoU.verified. Require IEEE round-to-nearest and masked
 * exceptions. Compare only the output IDs, ignoring sticky flags. */
struct iou_plan {
    uint32_t c, limit, delta;
};

static inline int iou_plan32(double threshold, struct iou_plan *out) {
    uint64_t u = __builtin_bit_cast(uint64_t, threshold);
    if (!promote_range(u)) return 0;
    uint32_t c = promote_floor(u);
    struct div_plan plan;
    if (!plan32(c, &plan)) return 0;
    out->c = c;
    out->limit = c == UINT32_C(0x3f000000) ? 0 : (uint32_t)plan.cut;
    out->delta = plan.k << 23;
    return 1;
}

static inline int iou_safe(struct iou_plan p, float area) {
    uint32_t a = __builtin_bit_cast(uint32_t, area);
    return p.limit <= a && a < UINT32_C(0x7f800000);
}

static inline int iou_half(float intersection, float sum) {
    return __builtin_fmaf(3.0f, intersection, -sum) > 0;
}

static inline int iou_residual(struct iou_plan p, float intersection, float sum) {
    float y = sum - intersection;
    uint32_t lower = __builtin_bit_cast(uint32_t, y) - p.delta;
    return __builtin_fmaf(-__builtin_bit_cast(float, p.c), y, intersection)
           > __builtin_bit_cast(float, lower);
}

#endif
