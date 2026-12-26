#define _POSIX_C_SOURCE 200809L
#include "clock.h"

/* The row converters use different C element types. Keep the indirect call
 * at a System V assembly boundary and pass the receipt through untouched. */
struct receipt;
extern void as_if_repeat_checked(void *, const void *, void *, size_t, size_t,
                                 struct receipt *)
    __attribute__((visibility("hidden")));

uint64_t as_if_measure_checked(void *fn, const void *src, void *dst, size_t n,
                               size_t reps, struct receipt *receipt) {
  uint64_t start = ns();
  as_if_repeat_checked(fn, src, dst, n, reps, receipt);
  return ns() - start;
}
