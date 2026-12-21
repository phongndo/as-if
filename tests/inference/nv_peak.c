/* Test API. Check both the exact peak and the eligibility decision.
 * Four-wide specialization calls the same code as the packed kernel. */
#include "nv_q8_guard.h"

unsigned check_peak(const int8_t *q, unsigned n, unsigned h) {
    if (n > 16 || h >= 0x7c00)
        return ~0u;
    for (unsigned i = 0; i < n; ++i)
        if (q[i] == -128)
            return ~0u;
    if (n == 4)
        return asif_nv_q8_peak(q, 4) * 2 + asif_nv_q8_can_split(q, 4, h);
    return asif_nv_q8_peak(q, n) * 2 + asif_nv_q8_can_split(q, n, h);
}
