// Lets the x86 timing sources compile for Arm. They use only _mm_getcsr, to
// require round-to-nearest and gradual underflow. This answers with the value
// they accept exactly when FPCR selects both (RMode, FZ, FZ16, FIZ and AH clear).
#include <stdint.h>
static inline unsigned _mm_getcsr(void) {
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  return fpcr & 0x1c80003u ? 0 : 0x1f80;
}
