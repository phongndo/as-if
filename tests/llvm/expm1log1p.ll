; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-expm1-log1p -verify-each -S %s | FileCheck %s

declare float @expm1f(float) #0
declare float @log1pf(float) #0
declare float @as_if_expm1f_cr(float) #0
declare float @as_if_log1pf_cr(float) #0
declare float @log1pf_errno(float)

; 1. expm1f(x) < 2.0 -> single fcmp ole without calling expm1f
; CHECK-LABEL: define i1 @expm1_lt_two(float %x)
; CHECK-NOT: call float @expm1f
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @expm1_lt_two(float %x) {
  %a = call float @expm1f(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; 2. expm1f(x) == -1.0 -> finite lower saturation plateau (fcmp ole x, -17.328680, NOT x == -Inf!)
; CHECK-LABEL: define i1 @expm1_eq_neg1(float %x)
; CHECK-NOT: call float @expm1f
; CHECK: fcmp ole float %asif.input,
; CHECK: ret i1
define i1 @expm1_eq_neg1(float %x) {
  %a = call float @expm1f(float %x)
  %c = fcmp oeq float %a, -1.000000e+00
  ret i1 %c
}

; 3. expm1f(x) < -1.0 -> unconditionally false (even on -Inf and NaN!)
; CHECK-LABEL: define i1 @expm1_lt_neg1(float %x)
; CHECK-NOT: call float @expm1f
; CHECK: ret i1 false
define i1 @expm1_lt_neg1(float %x) {
  %a = call float @expm1f(float %x)
  %c = fcmp olt float %a, -1.000000e+00
  ret i1 %c
}

; 4. ShiftedPoleMonotone: log1pf(x) == -Inf -> single fcmp oeq %x, -1.0!
; CHECK-LABEL: define i1 @log1p_eq_neg_inf(float %x)
; CHECK-NOT: call float @log1pf
; CHECK: fcmp oeq float %asif.input, -1.000000e+00
; CHECK: ret i1
define i1 @log1p_eq_neg_inf(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp oeq float %a, 0xFFF0000000000000
  ret i1 %c
}

; 5. ShiftedPoleMonotone: log1pf(x) == +Inf -> single fcmp oeq %x, +inf!
; CHECK-LABEL: define i1 @log1p_eq_pos_inf(float %x)
; CHECK-NOT: call float @log1pf
; CHECK: fcmp oeq float %asif.input, +inf
; CHECK: ret i1
define i1 @log1p_eq_pos_inf(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp oeq float %a, 0x7FF0000000000000
  ret i1 %c
}

; 6. ShiftedPoleMonotone: log1pf(x) < 2.0 -> domain-guarded closed interval [-1.0, k]!
; CHECK-LABEL: define i1 @log1p_lt_two(float %x)
; CHECK-NOT: call float @log1pf
; CHECK: fcmp oge float %asif.input, -1.000000e+00
; CHECK: fcmp ole float %asif.input,
; CHECK: and i1
; CHECK: ret i1
define i1 @log1p_lt_two(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; 7. ShiftedPoleMonotone: log1pf(x) > 0.0 -> single fcmp oge %x, next(0) (upper bound +Inf!)
; CHECK-LABEL: define i1 @log1p_gt_zero(float %x)
; CHECK-NOT: call float @log1pf
; CHECK: fcmp oge float %asif.input,
; CHECK-NOT: and i1
; CHECK: ret i1
define i1 @log1p_gt_zero(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp ogt float %a, 0.000000e+00
  ret i1 %c
}

; 8. Unordered predicate: log1pf(x) ugt 1.0 -> negated closed interval [-1.0, cut]!
; CHECK-LABEL: define i1 @log1p_ugt_one(float %x)
; CHECK-NOT: call float @log1pf
; CHECK: fcmp oge float %asif.input, -1.000000e+00
; CHECK: fcmp ole float %asif.input,
; CHECK: and i1
; CHECK: xor i1
; CHECK: ret i1
define i1 @log1p_ugt_one(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp ugt float %a, 1.000000e+00
  ret i1 %c
}

; 9. Refusal controls: fast-math, dynamic threshold, errno, NaN threshold
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @log1pf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp fast olt float %a, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @expm1f
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %a = call float @expm1f(float %x)
  %c = fcmp ogt float %a, %y
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @log1pf_errno
define i1 @refuse_errno(float %x) {
  %a = call float @log1pf_errno(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_nan_const(float %x)
; CHECK: call float @log1pf
; CHECK: fcmp olt float %a, +qnan
define i1 @refuse_nan_const(float %x) {
  %a = call float @log1pf(float %x)
  %c = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %c
}

attributes #0 = { nounwind willreturn memory(none) }
