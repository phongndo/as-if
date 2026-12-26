// Independent diagnostics for gaps.m. The reference kernel is compiled
// from its own unchanged source, in another library.
#include <metal_stdlib>
using namespace metal;

kernel void gap_exp(device const uint *x [[buffer(0)]],
                    device uint2 *out [[buffer(1)]],
                    uint id [[thread_position_in_grid]]) {
    uint w = x[id];
    out[id] = uint2(w, as_type<uint>(exp(as_type<float>(w))));
}

// One SIMD group per row. Unused lanes are inactive. Return the full
// tie mask for diagnostics along with the index that a caller needs.
kernel void gap_winner(device const float *x [[buffer(0)]],
                       device uint2 *answer [[buffer(1)]],
                       constant uint &cut [[buffer(2)]],
                       uint row [[threadgroup_position_in_grid]],
                       uint lane [[thread_position_in_threadgroup]]) {
    float v = x[row * 16 + lane];
    float peak = simd_max(v);
    uint gap = as_type<uint>(v - peak) & 0x7fffffffu;
    bool hit = gap <= cut;
    uint first = simd_min(hit ? lane : 16u);
    uint mask = simd_or(hit ? (1u << lane) : 0u);
    if (lane == 0u) answer[row] = uint2(first, mask);
}
