; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-erfc -verify-each -S %s | FileCheck %s
; FileCheck & refusal controls for `as-if-erfc` (`llvm/Erfc.h`),
; backed by `AsIf/Optimizations/ErfcCompare.lean` (`AntitoneTotal`).

declare float @erfcf(float) #0
declare float @as_if_erfcf_cr(float) #0
declare float @erfcf_errno(float)

; 1. Antitone p-value test: erfcf(x) < 0.05f -> x >= cut (direction FLIPPED!)
; CHECK-LABEL: define i1 @erfc_lt_005(float %x)
; CHECK-NOT:   call float @erfcf
; CHECK:       %asif.ge = fcmp oge float %asif.input,
; CHECK:       ret i1 %asif.ge
define i1 @erfc_lt_005(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp olt float %a, 0x3FA99999A0000000
  ret i1 %r
}

; 2. Finite upper saturation plateau: erfcf(x) == 2.0f -> x <= cut (NOT x == -Inf!)
; CHECK-LABEL: define i1 @erfc_eq_2(float %x)
; CHECK-NOT:   call float @erfcf
; CHECK:       %asif.le = fcmp ole float %asif.input,
; CHECK:       ret i1 %asif.le
define i1 @erfc_eq_2(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp oeq float %a, 2.000000e+00
  ret i1 %r
}

; 3. Finite lower underflow plateau: erfcf(x) == 0.0f -> x >= cut (NOT x == +Inf!)
; CHECK-LABEL: define i1 @erfc_eq_0(float %x)
; CHECK-NOT:   call float @erfcf
; CHECK:       %asif.ge = fcmp oge float %asif.input,
; CHECK:       ret i1 %asif.ge
define i1 @erfc_eq_0(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp oeq float %a, 0.000000e+00
  ret i1 %r
}

; 4. Out-of-range: erfcf(x) < 0.0f -> unconditionally false!
; CHECK-LABEL: define i1 @erfc_lt_0(float %x)
; CHECK-NOT:   call float @erfcf
; CHECK:       ret i1 false
define i1 @erfc_lt_0(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp olt float %a, 0.000000e+00
  ret i1 %r
}

; 5. Out-of-range: erfcf(x) > 2.0f -> unconditionally false!
; CHECK-LABEL: define i1 @erfc_gt_2(float %x)
; CHECK-NOT:   call float @erfcf
; CHECK:       ret i1 false
define i1 @erfc_gt_2(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp ogt float %a, 2.000000e+00
  ret i1 %r
}

; 6. Direct `as_if_erfcf_cr(x) >= 1.0f` -> x < cut (includes ±0.0 and tiny positive x!)
; CHECK-LABEL: define i1 @erfc_cr_ge_1(float %x)
; CHECK-NOT:   call float @as_if_erfcf_cr
; CHECK:       %asif.lt = fcmp olt float %asif.input,
; CHECK:       ret i1 %asif.lt
define i1 @erfc_cr_ge_1(float %x) {
  %a = call float @as_if_erfcf_cr(float %x)
  %r = fcmp oge float %a, 1.000000e+00
  ret i1 %r
}

; 7. Unordered predicate `erfcf(x) ugt 0.05f` -> !(x >= cut)
; CHECK-LABEL: define i1 @erfc_ugt_005(float %x)
; CHECK-NOT:   call float @erfcf
; CHECK:       %asif.unord = xor i1
; CHECK:       ret i1 %asif.unord
define i1 @erfc_ugt_005(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp ugt float %a, 0x3FA99999A0000000
  ret i1 %r
}

; --- Refusal controls ---
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK:       call float @erfcf(float %x)
define i1 @refuse_fast(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp fast olt float %a, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %c)
; CHECK:       call float @erfcf(float %x)
define i1 @refuse_dynamic(float %x, float %c) {
  %a = call float @erfcf(float %x)
  %r = fcmp olt float %a, %c
  ret i1 %r
}

; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK:       call float @erfcf_errno(float %x)
define i1 @refuse_errno(float %x) {
  %a = call float @erfcf_errno(float %x)
  %r = fcmp olt float %a, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: define i1 @refuse_nan(float %x)
; CHECK:       call float @erfcf(float %x)
define i1 @refuse_nan(float %x) {
  %a = call float @erfcf(float %x)
  %r = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %r
}

attributes #0 = { nounwind willreturn memory(none) }
