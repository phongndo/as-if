#ifndef AS_IF_EXP_CONTROLS_H
#define AS_IF_EXP_CONTROLS_H
#include "methods.h"

extern exp_array run_core, run_wide4, run_wide8;
#undef EXP_METHODS
#define EXP_METHODS(M)                                                         \
  M(host)                                                                      \
  M(via64) M(mvec8) M(mvec16) M(old1) M(old16) M(fma4) M(fma8) EXP_POLYS(M, 4) \
      EXP_POLYS(M, 8) M(core) M(wide4) M(wide8)
#endif
