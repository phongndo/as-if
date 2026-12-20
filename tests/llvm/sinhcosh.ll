; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-sinh-cosh -verify-each -S %s | FileCheck %s

declare float @sinhf(float) #0
declare float @coshf(float) #0
declare float @llvm.sinh.f32(float) #0
declare float @llvm.cosh.f32(float) #0
declare float @as_if_sinhf_cr(float) #0
declare float @as_if_coshf_cr(float) #0
declare float @sinhf_errno(float)

; 1. sinhf(x) < 2.0 -> single fcmp ole without calling sinhf
; CHECK-LABEL: define i1 @sinh_lt_two(float %x)
; CHECK-NOT: call float @sinhf
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @sinh_lt_two(float %x) {
  %a = call float @sinhf(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; 2. Even-unimodal coshf(x) < 2.0 -> llvm.fabs.f32 + single fcmp ole! (ZERO coshf call!)
; CHECK-LABEL: define i1 @cosh_lt_two(float %x)
; CHECK-NOT: call float @coshf
; CHECK: call float @llvm.fabs.f32
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @cosh_lt_two(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; 3. Even-unimodal plateau: coshf(x) == 1.0 -> llvm.fabs.f32 <= 0x39b504f3 (NOT x == 0.0!)
; CHECK-LABEL: define i1 @cosh_eq_one(float %x)
; CHECK-NOT: call float @coshf
; CHECK: call float @llvm.fabs.f32
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @cosh_eq_one(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp oeq float %a, 1.000000e+00
  ret i1 %c
}

; 4. Finite +Inf overflow plateau: coshf(x) == +Inf -> llvm.fabs.f32 > 0x42b2d4fc!
; CHECK-LABEL: define i1 @cosh_eq_inf(float %x)
; CHECK-NOT: call float @coshf
; CHECK: call float @llvm.fabs.f32
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @cosh_eq_inf(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp oeq float %a, 0x7FF0000000000000
  ret i1 %c
}

; 5. Out-of-range constant: coshf(x) < 1.0 -> always false (no call!)
; CHECK-LABEL: define i1 @cosh_lt_one(float %x)
; CHECK-NOT: call float @coshf
; CHECK: ret i1 false
define i1 @cosh_lt_one(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; 6. Unordered predicate: coshf(x) ugt 5.0 -> negated ordered fcmp ole on fabs!
; CHECK-LABEL: define i1 @cosh_ugt_five(float %x)
; CHECK-NOT: call float @coshf
; CHECK: call float @llvm.fabs.f32
; CHECK: fcmp ole float
; CHECK: xor i1
; CHECK: ret i1
define i1 @cosh_ugt_five(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp ugt float %a, 5.000000e+00
  ret i1 %c
}

; 7. LLVM 23 intrinsics @llvm.sinh.f32 & @llvm.cosh.f32
; CHECK-LABEL: define i1 @sinh_intrinsic_ge_one(float %x)
; CHECK-NOT: call float @llvm.sinh.f32
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @sinh_intrinsic_ge_one(float %x) {
  %a = call float @llvm.sinh.f32(float %x)
  %c = fcmp oge float %a, 1.000000e+00
  ret i1 %c
}

; 8. Refusal controls: fast-math, dynamic threshold, errno, NaN threshold
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @coshf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp fast olt float %a, 2.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @sinhf
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %a = call float @sinhf(float %x)
  %c = fcmp ogt float %a, %y
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @sinhf_errno
define i1 @refuse_errno(float %x) {
  %a = call float @sinhf_errno(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_nan_const(float %x)
; CHECK: call float @coshf
; CHECK: fcmp olt float %a, +qnan
define i1 @refuse_nan_const(float %x) {
  %a = call float @coshf(float %x)
  %c = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %c
}

attributes #0 = { nounwind willreturn memory(none) }
