; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-exp10-log10 -verify-each -S %s | FileCheck %s

declare float @exp10f(float) #0
declare float @log10f(float) #0
declare float @llvm.exp10.f32(float) #0
declare float @llvm.log10.f32(float) #0
declare float @log10f_errno(float)

; 1. exp10f(x) < 100.0 -> single fcmp ole without calling exp10f
; CHECK-LABEL: define i1 @exp10_lt_100(float %x)
; CHECK-NOT: call float @exp10f
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @exp10_lt_100(float %x) {
  %a = call float @exp10f(float %x)
  %c = fcmp olt float %a, 1.000000e+02
  ret i1 %c
}

; 2. exp10f(x) == 0.0 -> finite underflow plateau (fcmp ole x, -45.154499, NOT x == -Inf!)
; CHECK-LABEL: define i1 @exp10_eq_zero(float %x)
; CHECK-NOT: call float @exp10f
; CHECK: fcmp ole float %asif.input,
; CHECK: ret i1
define i1 @exp10_eq_zero(float %x) {
  %a = call float @exp10f(float %x)
  %c = fcmp oeq float %a, 0.000000e+00
  ret i1 %c
}

; 3. exp10f(x) < 0.0 -> unconditionally false (even on -Inf and NaN!)
; CHECK-LABEL: define i1 @exp10_lt_zero(float %x)
; CHECK-NOT: call float @exp10f
; CHECK: ret i1 false
define i1 @exp10_lt_zero(float %x) {
  %a = call float @exp10f(float %x)
  %c = fcmp olt float %a, 0.000000e+00
  ret i1 %c
}

; 4. SignedZeroPoleMonotone: log10f(x) == -Inf -> single fcmp oeq %x, 0.0 (accepts BOTH -0.0 and +0.0!)
; CHECK-LABEL: define i1 @log10_eq_neg_inf(float %x)
; CHECK-NOT: call float @log10f
; CHECK: fcmp oeq float %asif.input, 0.000000e+00
; CHECK: ret i1
define i1 @log10_eq_neg_inf(float %x) {
  %a = call float @log10f(float %x)
  %c = fcmp oeq float %a, 0xFFF0000000000000
  ret i1 %c
}

; 5. SignedZeroPoleMonotone: log10f(x) == +Inf -> single fcmp oeq %x, +inf!
; CHECK-LABEL: define i1 @log10_eq_pos_inf(float %x)
; CHECK-NOT: call float @log10f
; CHECK: fcmp oeq float %asif.input, +inf
; CHECK: ret i1
define i1 @log10_eq_pos_inf(float %x) {
  %a = call float @log10f(float %x)
  %c = fcmp oeq float %a, 0x7FF0000000000000
  ret i1 %c
}

; 6. SignedZeroPoleMonotone: log10f(x) < 2.0 -> domain-guarded closed interval [0.0, k]!
; CHECK-LABEL: define i1 @log10_lt_two(float %x)
; CHECK-NOT: call float @log10f
; CHECK: fcmp oge float %asif.input, 0.000000e+00
; CHECK: fcmp ole float %asif.input,
; CHECK: and i1
; CHECK: ret i1
define i1 @log10_lt_two(float %x) {
  %a = call float @log10f(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; 7. Intrinsic @llvm.log10.f32(x) > -Inf -> single fcmp oge %x, min_subnormal (excludes ±0.0!)
; CHECK-LABEL: define i1 @log10_gt_neg_inf(float %x)
; CHECK-NOT: call float @llvm.log10.f32
; CHECK: fcmp oge float %asif.input,
; CHECK-NOT: and i1
; CHECK: ret i1
define i1 @log10_gt_neg_inf(float %x) {
  %a = call float @llvm.log10.f32(float %x)
  %c = fcmp ogt float %a, 0xFFF0000000000000
  ret i1 %c
}

; 8. Unordered predicate: log10f(x) ugt 1.0 -> negated closed interval [0.0, 0x41200001]!
;    (Note: log10f(10.0 + 1 ULP) ALSO rounds to 1.0f, so naive x <= 10.0f is UNSOUND!)
; CHECK-LABEL: define i1 @log10_ugt_one(float %x)
; CHECK-NOT: call float @log10f
; CHECK: fcmp oge float %asif.input, 0.000000e+00
; CHECK: fcmp ole float %asif.input,
; CHECK: and i1
; CHECK: xor i1
; CHECK: ret i1
define i1 @log10_ugt_one(float %x) {
  %a = call float @log10f(float %x)
  %c = fcmp ugt float %a, 1.000000e+00
  ret i1 %c
}

; 9. Refusal controls: fast-math, dynamic threshold, errno, NaN threshold
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @log10f
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %a = call float @log10f(float %x)
  %c = fcmp fast olt float %a, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @exp10f
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %a = call float @exp10f(float %x)
  %c = fcmp ogt float %a, %y
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @log10f_errno
define i1 @refuse_errno(float %x) {
  %a = call float @log10f_errno(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_nan_const(float %x)
; CHECK: call float @log10f
; CHECK: fcmp olt float %a, +qnan
define i1 @refuse_nan_const(float %x) {
  %a = call float @log10f(float %x)
  %c = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %c
}

attributes #0 = { nounwind willreturn memory(none) }
