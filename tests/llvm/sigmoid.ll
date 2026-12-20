; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-sigmoid -verify-each -S %s | FileCheck %s

declare float @expf(float) #0
declare float @llvm.exp.f32(float) #0
declare float @as_if_sigmoidf_cr(float) #0
declare float @expf_errno(float)

; 1. Composite logistic gate: 1/(1+expf(-x)) > 0.5 -> single fcmp ogt without expf/fdiv
; CHECK-LABEL: define i1 @sig_gt_half(float %x)
; CHECK-NOT: call float @expf
; CHECK-NOT: fdiv
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @sig_gt_half(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp ogt float %s, 5.000000e-01
  ret i1 %c
}

; 2. Commutative fadd (e + 1.0) + @llvm.exp.f32 + fsub -0.0, x
; CHECK-LABEL: define i1 @sig_comm_intrinsic(float %x)
; CHECK-NOT: call float @llvm.exp.f32
; CHECK-NOT: fdiv
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @sig_comm_intrinsic(float %x) {
  %nx = fsub float -0.000000e+00, %x
  %e = call float @llvm.exp.f32(float %nx)
  %d = fadd float %e, 1.000000e+00
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp olt float %s, 0x3FE99999A0000000
  ret i1 %c
}

; 3. Exact saturation plateau: 1/(1+expf(-x)) == 1.0 -> single fcmp ogt
; CHECK-LABEL: define i1 @sig_eq_one(float %x)
; CHECK-NOT: call float @expf
; CHECK-NOT: fdiv
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @sig_eq_one(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp oeq float %s, 1.000000e+00
  ret i1 %c
}

; 4. Direct 0-ULP call: as_if_sigmoidf_cr(x) >= 0.75 -> single fcmp ogt
; CHECK-LABEL: define i1 @sig_cr_ge_075(float %x)
; CHECK-NOT: call float @as_if_sigmoidf_cr
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @sig_cr_ge_075(float %x) {
  %s = call float @as_if_sigmoidf_cr(float %x)
  %c = fcmp oge float %s, 7.500000e-01
  ret i1 %c
}

; 5. Out-of-range constant: 1/(1+expf(-x)) < 0.0 -> always false (no call!)
; CHECK-LABEL: define i1 @sig_lt_zero(float %x)
; CHECK-NOT: call float @expf
; CHECK: ret i1 false
define i1 @sig_lt_zero(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp olt float %s, 0.000000e+00
  ret i1 %c
}

; 6. Refusal control: fast-math flag on fdiv must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @expf
; CHECK: fdiv fast
define i1 @refuse_fast(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv fast float 1.000000e+00, %d
  %c = fcmp ogt float %s, 5.000000e-01
  ret i1 %c
}

; 7. Refusal control: non-unit numerator 2.0/(1+expf(-x)) must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_num2(float %x)
; CHECK: call float @expf
; CHECK: fdiv float 2.000000e+00
define i1 @refuse_num2(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 2.000000e+00, %d
  %c = fcmp ogt float %s, 5.000000e-01
  ret i1 %c
}

; 8. Refusal control: wrong sign 1/(1+expf(+x)) must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_pos_arg(float %x)
; CHECK: call float @expf
; CHECK: fdiv float 1.000000e+00
define i1 @refuse_pos_arg(float %x) {
  %e = call float @expf(float %x)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp ogt float %s, 5.000000e-01
  ret i1 %c
}

; 9. Refusal control: variable threshold must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @expf
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp ogt float %s, %y
  ret i1 %c
}

; 10. Refusal control: errno-observable call must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @expf_errno
define i1 @refuse_errno(float %x) {
  %nx = fneg float %x
  %e = call float @expf_errno(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %c = fcmp ogt float %s, 5.000000e-01
  ret i1 %c
}

attributes #0 = { nounwind readnone willreturn }
