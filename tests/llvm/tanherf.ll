; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-tanh-erf -verify-each -S %s | FileCheck %s

declare float @tanhf(float) #0
declare float @llvm.tanh.f32(float) #0
declare float @erff(float) #0
declare float @tanhf_errno(float)

; 1. tanhf(x) < 0.5 -> single fcmp ole without calling tanhf
; CHECK-LABEL: define i1 @tanh_lt_half(float %x)
; CHECK-NOT: call float @tanhf
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @tanh_lt_half(float %x) {
  %t = call float @tanhf(float %x)
  %c = fcmp olt float %t, 5.000000e-01
  ret i1 %c
}

; 1b. LLVM 23 intrinsic @llvm.tanh.f32(x) < 0.5 -> single fcmp ole
; CHECK-LABEL: define i1 @tanh_intrinsic_lt_half(float %x)
; CHECK-NOT: call float @llvm.tanh.f32
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @tanh_intrinsic_lt_half(float %x) {
  %t = call float @llvm.tanh.f32(float %x)
  %c = fcmp olt float %t, 5.000000e-01
  ret i1 %c
}

; 2. Exact saturation plateau: tanhf(x) == 1.0 -> single fcmp ogt (x > 0x41102cb3)
; CHECK-LABEL: define i1 @tanh_eq_one(float %x)
; CHECK-NOT: call float @tanhf
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @tanh_eq_one(float %x) {
  %t = call float @tanhf(float %x)
  %c = fcmp oeq float %t, 1.000000e+00
  ret i1 %c
}

; 3. Gaussian tail filter: erff(x) > 0.95 -> single fcmp ogt without calling erff
; CHECK-LABEL: define i1 @erf_gt_095(float %x)
; CHECK-NOT: call float @erff
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @erf_gt_095(float %x) {
  %e = call float @erff(float %x)
  %c = fcmp ogt float %e, 0x3FEE666660000000
  ret i1 %c
}

; 4. Swapped operands: 0.0 < erff(x) -> fcmp ogt x, 0.0
; CHECK-LABEL: define i1 @zero_lt_erf(float %x)
; CHECK-NOT: call float @erff
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @zero_lt_erf(float %x) {
  %e = call float @erff(float %x)
  %c = fcmp olt float 0.000000e+00, %e
  ret i1 %c
}

; 5. Out-of-range constant: erff(x) >= 2.0 -> always false (no call!)
; CHECK-LABEL: define i1 @erf_ge_two(float %x)
; CHECK-NOT: call float @erff
; CHECK: ret i1 false
define i1 @erf_ge_two(float %x) {
  %e = call float @erff(float %x)
  %c = fcmp oge float %e, 2.000000e+00
  ret i1 %c
}

; 6. Refusal control: fast-math flag must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @tanhf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %t = call float @tanhf(float %x)
  %c = fcmp fast olt float %t, 5.000000e-01
  ret i1 %c
}

; 7. Refusal control: variable threshold must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @erff
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %e = call float @erff(float %x)
  %c = fcmp ogt float %e, %y
  ret i1 %c
}

; 8. Refusal control: non-readnone/readonly call (errno observable) must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @tanhf_errno
define i1 @refuse_errno(float %x) {
  %t = call float @tanhf_errno(float %x)
  %c = fcmp olt float %t, 5.000000e-01
  ret i1 %c
}

attributes #0 = { nounwind readnone willreturn }
