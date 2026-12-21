; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-bessel-i -verify-each -S %s | FileCheck %s

declare float @cyl_bessel_i0f(float)
declare float @cyl_bessel_i1f(float) #0
declare float @cyl_bessel_i0ef(float) #0

; 1. Even monotone: cyl_bessel_i0f(x) < 2.0f -> single bit-range on |x|
define i1 @i0_lt_two(float %x) {
; CHECK-LABEL: define i1 @i0_lt_two(
; CHECK-NOT:   call float @cyl_bessel_i0f
; CHECK:       and i32
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_i0f(float %x) #0
  %r = fcmp olt float %v, 2.000000e+00
  ret i1 %r
}

; 2. Lower-bound emptiness: cyl_bessel_i0f(x) < 0.5f -> unconditional false
define i1 @i0_lt_half_false(float %x) {
; CHECK-LABEL: define i1 @i0_lt_half_false(
; CHECK-NOT:   call float @cyl_bessel_i0f
; CHECK:       ret i1 false
  %v = call float @cyl_bessel_i0f(float %x) #0
  %r = fcmp olt float %v, 5.000000e-01
  ret i1 %r
}

; 3. Odd monotone: cyl_bessel_i1f(x) < 1.5f -> total ordinal bit-range
define i1 @i1_lt_1p5(float %x) {
; CHECK-LABEL: define i1 @i1_lt_1p5(
; CHECK-NOT:   call float @cyl_bessel_i1f
; CHECK:       ashr i32
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_i1f(float %x)
  %r = fcmp olt float %v, 1.500000e+00
  ret i1 %r
}

; 4. Even antitone: cyl_bessel_i0ef(x) < 0.5f -> reversed bit-range on |x|
define i1 @i0e_lt_half(float %x) {
; CHECK-LABEL: define i1 @i0e_lt_half(
; CHECK-NOT:   call float @cyl_bessel_i0ef
; CHECK:       and i32
; CHECK:       icmp ule i32
  %v = call float @cyl_bessel_i0ef(float %x)
  %r = fcmp olt float %v, 5.000000e-01
  ret i1 %r
}

; 5. Refusal control #1: fast-math compare must be refused
define i1 @refuse_fast_math(float %x) {
; CHECK-LABEL: define i1 @refuse_fast_math(
; CHECK:       call float @cyl_bessel_i0f
  %v = call float @cyl_bessel_i0f(float %x)
  %r = fcmp fast olt float %v, 2.000000e+00
  ret i1 %r
}

; 6. Refusal control #2: errno-writing declaration (not readnone) must be refused
define i1 @refuse_errno(float %x) {
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK:       call float @cyl_bessel_i0f
  %v = call float @cyl_bessel_i0f(float %x) #1
  %r = fcmp olt float %v, 2.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind readnone willreturn }
attributes #1 = { nounwind willreturn }
