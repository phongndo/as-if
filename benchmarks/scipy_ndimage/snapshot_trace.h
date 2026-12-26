/* A separate, thread-local record bound to each timed extension. The plan
 * describes one public invocation and repeats on every invocation. Record
 * visits to the stock path too. An unarmed call needs no plan.
 */
#include <stdint.h>
#include <string.h>
#include <xmmintrin.h>

enum { MAX_VISITS = 512, FIELDS = 10 };

static _Thread_local struct {
    uint64_t plan[MAX_VISITS][FIELDS];
    unsigned armed, count, next;
    uint64_t visits, fast, pixels, copies, invalid;
} snapshot_trace;

__attribute__((visibility("default"))) int
asif_plan(const uint64_t *plan, unsigned count)
{
    if (snapshot_trace.armed || count > MAX_VISITS || (count && !plan)) {
        return 0;
    }
    if (count) {
        memcpy(snapshot_trace.plan, plan, count * sizeof(snapshot_trace.plan[0]));
    }
    snapshot_trace.armed = 1;
    snapshot_trace.count = count;
    snapshot_trace.next = 0;
    snapshot_trace.visits = snapshot_trace.fast = snapshot_trace.pixels = 0;
    snapshot_trace.copies = snapshot_trace.invalid = 0;
    return 1;
}

__attribute__((visibility("default"))) void
asif_report(uint64_t *result)
{
    result[0] = snapshot_trace.visits;
    result[1] = snapshot_trace.fast;
    result[2] = snapshot_trace.pixels;
    result[3] = snapshot_trace.copies;
    result[4] = snapshot_trace.invalid || !snapshot_trace.armed || snapshot_trace.next;
    snapshot_trace.armed = 0;
}

NPY_NOINLINE void
snapshot_visit(int axis, npy_intp length, npy_intp total, npy_intp size,
               npy_intp capacity, npy_intp pos, npy_intp lines, npy_intp strip,
               npy_intp copies, int inplace)
{
    if (!snapshot_trace.armed) {
        return;
    }
    const uint64_t seen[FIELDS] = {
        axis, length, total, size, capacity, pos, lines, strip, copies, inplace
    };
    ++snapshot_trace.visits;
    snapshot_trace.fast += strip > 0;
    snapshot_trace.pixels += lines * length;
    snapshot_trace.copies += copies;
    if (!snapshot_trace.count || (_mm_getcsr() & 0xffc0) != 0x1f80 ||
            memcmp(snapshot_trace.plan[snapshot_trace.next], seen, sizeof(seen))) {
        snapshot_trace.invalid = 1;
    }
    else if (++snapshot_trace.next == snapshot_trace.count) {
        snapshot_trace.next = 0;
    }
}

#define SNAPSHOT_VISIT snapshot_visit
