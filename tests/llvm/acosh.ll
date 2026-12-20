; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-acosh -verify-each -S %s | FileCheck %s
; FileCheck & refusal controls for `as-if-acosh` (`llvm/Acosh.h`),
; backed by `AsIf/Optimizations/AcoshCompare.lean` (`LowerDomainMonotone`).

declare float @acoshf(float) #0
declare float @llvm.acosh.f32(float) #0
declare float @as_if_acoshf_cr(float) #0
declare float @acoshf_errno(float)

; 1. acoshf(x) < 2.0f -> lower-bounded closed interval [1.0, k]
; CHECK-LABEL: define i1 @acosh_lt_2(float %x)
; CHECK-NOT:   call float @acoshf
; CHECK:       %asif.lo = fcmp oge float %asif.input, 1.000000e+00
; CHECK:       %asif.hi = fcmp ole float %asif.input,
; CHECK:       %asif.range = and i1 %asif.lo, %asif.hi
; CHECK:       ret i1 %asif.range
define i1 @acosh_lt_2(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; 2. acoshf(x) == 0.0f -> x == 1.0f (exact single-point preimage!)
; CHECK-LABEL: define i1 @acosh_eq_zero(float %x)
; CHECK-NOT:   call float @acoshf
; CHECK:       %asif.eq = fcmp oeq float %asif.input, 1.000000e+00
; CHECK:       ret i1 %asif.eq
define i1 @acosh_eq_zero(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp oeq float %a, 0.000000e+00
  ret i1 %r
}

; 3. acoshf(x) < 0.0f -> unconditionally false!
; CHECK-LABEL: define i1 @acosh_lt_zero(float %x)
; CHECK-NOT:   call float @acoshf
; CHECK:       ret i1 false
define i1 @acosh_lt_zero(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp olt float %a, 0.000000e+00
  ret i1 %r
}

; 4. acoshf(x) == +Inf -> x == +Inf (no finite overflow!)
; CHECK-LABEL: define i1 @acosh_eq_pinf(float %x)
; CHECK-NOT:   call float @acoshf
; CHECK:       %asif.eq = fcmp oeq float %asif.input, +inf
; CHECK:       ret i1 %asif.eq
define i1 @acosh_eq_pinf(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp oeq float %a, 0x7FF0000000000000
  ret i1 %r
}

; 5. @llvm.acosh.f32(x) > 0.0f -> x >= nextafter(1.0f, +Inf)
; CHECK-LABEL: define i1 @acosh_intrinsic_gt_zero(float %x)
; CHECK-NOT:   call float @llvm.acosh.f32
; CHECK:       %asif.ge = fcmp oge float %asif.input,
; CHECK:       ret i1 %asif.ge
define i1 @acosh_intrinsic_gt_zero(float %x) {
  %a = call float @llvm.acosh.f32(float %x)
  %r = fcmp ogt float %a, 0.000000e+00
  ret i1 %r
}

; 6. Direct `as_if_acoshf_cr(x) >= 0x4254d1f9` (150-digit binary64 trap threshold!)
; CHECK-LABEL: define i1 @acosh_cr_trap(float %x)
; CHECK-NOT:   call float @as_if_acoshf_cr
; CHECK:       %asif.ge = fcmp oge float %asif.input,
; CHECK:       ret i1 %asif.ge
define i1 @acosh_cr_trap(float %x) {
  %a = call float @as_if_acoshf_cr(float %x)
  %r = fcmp oge float %a, 0x404AA3DF20000000
  ret i1 %r
}

; 7. Unordered predicate `acoshf(x) ugt 2.0f` -> !(1.0 <= x <= k)
; CHECK-LABEL: define i1 @acosh_ugt_2(float %x)
; CHECK-NOT:   call float @acoshf
; CHECK:       %asif.unord = xor i1
; CHECK:       ret i1 %asif.unord
define i1 @acosh_ugt_2(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp ugt float %a, 2.000000e+00
  ret i1 %r
}

; --- Refusal controls ---

; R1. Refuse fast-math flags on fcmp
; CHECK-LABEL: define i1 @refuse_fast_fcmp(float %x)
; CHECK:       call float @acoshf(float %x)
define i1 @refuse_fast_fcmp(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp fast olt float %a, 2.000000e+00
  ret i1 %r
}

; R2. Refuse dynamic (non-constant) threshold
; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %c)
; CHECK:       call float @acoshf(float %x)
define i1 @refuse_dynamic(float %x, float %c) {
  %a = call float @acoshf(float %x)
  %r = fcmp olt float %a, %c
  ret i1 %r
}

; R3. Refuse memory-touching (errno-observable) acoshf
; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK:       call float @acoshf_errno(float %x)
define i1 @refuse_errno(float %x) {
  %a = call float @acoshf_errno(float %x)
  %r = fcmp olt float %a, 2.000000e+00
  ret i1 %r
}

; R4. Refuse NaN threshold
; CHECK-LABEL: define i1 @refuse_nan(float %x)
; CHECK:       call float @acoshf(float %x)
define i1 @refuse_nan(float %x) {
  %a = call float @acoshf(float %x)
  %r = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %r
}

attributes #0 = { nounwind willreturn memory(none) }
