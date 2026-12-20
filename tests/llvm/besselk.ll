; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-bessel-k -verify-each -S %s | FileCheck %s

declare float @cyl_bessel_k0f(float)
declare float @cyl_bessel_k1f(float) #0
declare float @cyl_bessel_k0ef(float) #0
declare float @cyl_bessel_k1ef(float) #0

; 1. Antitone K0: cyl_bessel_k0f(x) < 1.0f -> canonical -0.0f select + unsigned bit-range
define i1 @k0_lt_one(float %x) {
; CHECK-LABEL: define i1 @k0_lt_one(
; CHECK-NOT:   call float @cyl_bessel_k0f
; CHECK:       select i1
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_k0f(float %x) #0
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; 2. Non-positive threshold emptiness: cyl_bessel_k0f(x) < 0.0f -> unconditional false
define i1 @k0_lt_zero_false(float %x) {
; CHECK-LABEL: define i1 @k0_lt_zero_false(
; CHECK-NOT:   call float @cyl_bessel_k0f
; CHECK:       ret i1 false
  %v = call float @cyl_bessel_k0f(float %x) #0
  %r = fcmp olt float %v, 0.000000e+00
  ret i1 %r
}

; 3. Antitone K1: cyl_bessel_k1f(x) > 0.5f -> unsigned bit-range
define i1 @k1_gt_half(float %x) {
; CHECK-LABEL: define i1 @k1_gt_half(
; CHECK-NOT:   call float @cyl_bessel_k1f
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_k1f(float %x)
  %r = fcmp ogt float %v, 5.000000e-01
  ret i1 %r
}

; 4. Antitone K0e & K1e
define i1 @k0e_lt_half(float %x) {
; CHECK-LABEL: define i1 @k0e_lt_half(
; CHECK-NOT:   call float @cyl_bessel_k0ef
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_k0ef(float %x)
  %r = fcmp olt float %v, 5.000000e-01
  ret i1 %r
}

define i1 @k1e_lt_one(float %x) {
; CHECK-LABEL: define i1 @k1e_lt_one(
; CHECK-NOT:   call float @cyl_bessel_k1ef
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_k1ef(float %x)
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

; 5. Refusal control #1: fast-math compare MUST be refused
define i1 @refuse_fast_math(float %x) {
; CHECK-LABEL: define i1 @refuse_fast_math(
; CHECK:       call float @cyl_bessel_k0f
  %v = call float @cyl_bessel_k0f(float %x) #0
  %r = fcmp fast olt float %v, 1.000000e+00
  ret i1 %r
}

; 6. Refusal control #2: errno-writing declaration (not readnone) MUST be refused
define i1 @refuse_errno(float %x) {
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @cyl_bessel_k0f
  %v = call float @cyl_bessel_k0f(float %x) #1
  %r = fcmp olt float %v, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind readnone willreturn }
attributes #1 = { nounwind willreturn }
