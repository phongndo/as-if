/* Included only in the measured candidate. The schedule arrives before the
 * timer starts. Compare each buffer visit at the call boundary, including
 * calls with no complete groups and trips through the scalar fallback.
 */
#include <stddef.h>
#include <string.h>
#include <xmmintrin.h>

_Static_assert(sizeof(npy_intp) == 8 && sizeof(double) == 8, "line word");
#define FIELD(member, offset) \
    _Static_assert(offsetof(NI_LineBuffer, member) == (offset), #member)
FIELD(buffer_data, 0);
FIELD(buffer_lines, 8);
FIELD(line_length, 16);
FIELD(line_stride, 24);
FIELD(size1, 32);
FIELD(size2, 40);
#undef FIELD

typedef struct {
    uint32_t axis, length, size, total, capacity, position, lines;
    uint32_t grouped, completed, inplace;
} UniformVisit;

typedef struct {
    uint64_t visits, calls, groups, tails, invalid;
} UniformCounts;
_Static_assert(sizeof(UniformVisit) == 10 * sizeof(uint32_t), "visit layout");
_Static_assert(sizeof(UniformCounts) == 5 * sizeof(uint64_t), "count layout");

static _Thread_local struct {
    UniformVisit expected[512];
    unsigned count, index;
    UniformCounts actual;
} _trace;

__attribute__((visibility("default"))) int
asif_start(const uint32_t *plan, unsigned count)
{
    if (count > 512 || (count && !plan)) {
        return 0;
    }
    if (count != 0) {
        memcpy(_trace.expected, plan, count * sizeof(UniformVisit));
    }
    _trace.count = count;
    _trace.index = 0;
    _trace.actual = (UniformCounts){0};
    return 1;
}

__attribute__((visibility("default"))) void
asif_stop(uint64_t *result)
{
    UniformCounts counts = _trace.actual;
    counts.invalid |= _trace.index != 0;
    memcpy(result, &counts, sizeof(counts));
}

static inline int
_valid_range(const void *p, uintptr_t bytes)
{
    uintptr_t start = (uintptr_t)p;
    return start && start % 8 == 0 && start < (1ULL << 47) &&
           bytes <= (1ULL << 47) - start;
}

static inline int
_disjoint(const void *a, uintptr_t an, const void *b, uintptr_t bn)
{
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
    return x <= y ? an <= y - x : bn <= x - y;
}

/* NI_AllocateLineBuffer gave us the base pointers and line counts.
 * A mapped stack and live malloc objects remain assumptions. */
NPY_NOINLINE int
_uniform_ready(const NI_LineBuffer *in, const NI_LineBuffer *out,
               const double *ib, const double *ob, npy_intp capacity,
               npy_intp lines, npy_intp length, npy_intp size)
{
    if ((_mm_getcsr() & 0xffc0) != 0x1f80 ||
            !_valid_range(in, 48) || !_valid_range(out, 48) ||
            lines <= 0 || lines > capacity || capacity > 32000 ||
            length <= 0 || length > 32000 || size <= 0 || size > 7 ||
            in->buffer_lines != capacity || out->buffer_lines != capacity ||
            in->buffer_data != ib || out->buffer_data != ob ||
            in->line_length != length || out->line_length != length ||
            in->size1 != size/2 || in->size2 != size - 1 - size/2 ||
            out->size1 != 0 || out->size2 != 0) {
        return 0;
    }
    uintptr_t ni = 8 * capacity * (length + size - 1);
    uintptr_t no = 8 * capacity * length;
    return _valid_range(ib, ni) && _valid_range(ob, no) &&
           _disjoint(ib, ni, ob, no) && _disjoint(in, 48, ob, no) &&
           _disjoint(out, 48, ob, no);
}

/* The visitor sees both the helper's return and the end of the tail loop.
 * Never copy a bad signed value into a narrower expected counter. */
NPY_NOINLINE void
_uniform_visit(const NI_LineBuffer *in, const NI_LineBuffer *out,
               int axis, npy_intp length, npy_intp size, int grouped,
               npy_intp lines, npy_intp completed, npy_intp end, int inplace,
               int more)
{
    UniformCounts *seen = &_trace.actual;
    ++seen->visits;
    seen->calls += grouped;
    if (!_trace.count || lines <= 0 || end != lines ||
            completed != (grouped ? lines - lines % NI_LINE_GROUP : 0) ||
            (_mm_getcsr() & 0xffc0) != 0x1f80) {
        seen->invalid |= 1;
        return;
    }
    const UniformVisit *p = &_trace.expected[_trace.index];
    if (p->axis != (unsigned)axis || p->length != length || p->size != size ||
            p->total != in->array_lines || p->total != out->array_lines ||
            p->capacity != in->buffer_lines || p->capacity != out->buffer_lines ||
            p->position != out->next_line || p->position + lines != in->next_line ||
            p->lines != lines || p->grouped != (unsigned)grouped ||
            p->completed != completed || p->inplace != (unsigned)inplace ||
            !!more != (in->next_line < in->array_lines)) {
        seen->invalid |= 2;
    }
    seen->groups += completed / NI_LINE_GROUP;
    seen->tails += lines - completed;
    if (++_trace.index == _trace.count) {
        _trace.index = 0;
    }
}
