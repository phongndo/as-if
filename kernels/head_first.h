#ifndef ASIF_HEAD_FIRST_H
#define ASIF_HEAD_FIRST_H

#include "head.h"

/* Same exact decision, input domain and buffer ownership as head_choose.
 * Allocate rows entries each in upper and order. The first candidates
 * entries of order hold just the uncertain rows which could win before
 * any probe. On return, order[candidates - 1 - j] is the j-th row
 * whose raw weights were revisited (0 <= j < visited). */
typedef struct {
    size_t floor, winner, visited, candidates;
    HeadScore score;
} HeadSearch;

static inline void head_sift(size_t *order, size_t count, size_t parent,
                             const HeadScore *upper) {
    while (parent < count / 2) {
        size_t child = 2 * parent + 1;
        size_t left = order[child];
        if (child + 1 < count) {
            size_t right = order[child + 1];
            if (head_better(upper[right], right, upper[left], left)) ++child;
        }
        size_t a = order[parent], b = order[child];
        if (!head_better(upper[b], b, upper[a], a)) break;
        order[parent] = b;
        order[child] = a;
        parent = child;
    }
}

/* Charge one probe per exact dot. This schedule is optimal for
 * independent closed intervals and a required (ID, exact value) result.
 * It adds a bounded heap and has no corresponding time guarantee. */
static inline int head_first(const uint16_t *raw, const int8_t *u, const HeadRow *info,
                             size_t rows, size_t n, const HeadQuery *q,
                             HeadScore *upper, size_t *order, HeadSearch *out) {
    if (!rows || !n || n > HEAD_MAX_COLS || rows > SIZE_MAX / n) return 0;
    size_t floor = 0;
    HeadScore best = 0;
    for (size_t i = 0; i < rows; ++i) {
        HeadScore mid = head_estimate(info[i], u + i*n, q, n);
        HeadScore radius = head_radius(info[i], q);
        upper[i] = mid + radius;
        if (!i || mid - radius > best) {
            floor = i;
            best = mid - radius;
        }
    }
    size_t count = 0;
    for (size_t i = 0; i < rows; ++i)
        if (head_better(upper[i], i, best, floor)) order[count++] = i;
    size_t candidates = count, winner = floor;
    for (size_t i = count/2; i; --i) head_sift(order, count, i-1, upper);
    while (count) {
        size_t i = order[0];
        if (!head_better(upper[i], i, best, winner)) break;
        HeadScore value;
        if (!head_exact(raw + i*n, n, q, &value)) return 0;
        if (head_better(value, i, best, winner)) {
            best = value;
            winner = i;
        }
        order[0] = order[--count];
        order[count] = i;
        head_sift(order, count, 0, upper);
    }
    /* best may still be a lower endpoint. In that case the winning
     * interval was already exact or was probed at its lower endpoint.
     * Otherwise its upper endpoint would still beat best. */
    *out = (HeadSearch){floor, winner, candidates-count, candidates, best};
    return 1;
}

#endif
