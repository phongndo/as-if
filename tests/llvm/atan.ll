; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-atan -verify-each -S %s | FileCheck %s

declare float @atanf(float) #0
declare float @llvm.atan.f32(float) #0
declare float @as_if_atanf_cr(float) #0
declare float @atanf_errno(float)

; 1. atanf(x) < 0.78539816 (pi/4) -> single fcmp ole without calling atanf
; CHECK-LABEL: define i1 @atan_lt_pi4(float %x)
; CHECK-NOT: call float @atanf
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @atan_lt_pi4(float %x) {
  %a = call float @atanf(float %x)
  %c = fcmp olt float %a, 0x3FE921FB60000000
  ret i1 %c
}

; 2. LLVM 23 intrinsic @llvm.atan.f32(x) >= 1.0 -> single fcmp ogt
; CHECK-LABEL: define i1 @atan_intrinsic_ge_one(float %x)
; CHECK-NOT: call float @llvm.atan.f32
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @atan_intrinsic_ge_one(float %x) {
  %a = call float @llvm.atan.f32(float %x)
  %c = fcmp oge float %a, 1.000000e+00
  ret i1 %c
}

; 3. Exact finite +pi/2 saturation plateau: atanf(x) == 0x3fc90fdb -> single fcmp ogt (x > 0x4c700517)
; CHECK-LABEL: define i1 @atan_eq_pi2(float %x)
; CHECK-NOT: call float @atanf
; CHECK: fcmp ogt float
; CHECK: ret i1
define i1 @atan_eq_pi2(float %x) {
  %a = call float @atanf(float %x)
  %c = fcmp oeq float %a, 0x3FF921FB60000000
  ret i1 %c
}

; 4. Out-of-range constant: atanf(x) > 2.0 -> always false (no call!)
; CHECK-LABEL: define i1 @atan_gt_two(float %x)
; CHECK-NOT: call float @atanf
; CHECK: ret i1 false
define i1 @atan_gt_two(float %x) {
  %a = call float @atanf(float %x)
  %c = fcmp ogt float %a, 2.000000e+00
  ret i1 %c
}

; 5. Direct 0-ULP call: as_if_atanf_cr(x) <= -0.5 -> single fcmp ole
; CHECK-LABEL: define i1 @atan_cr_le_mhalf(float %x)
; CHECK-NOT: call float @as_if_atanf_cr
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @atan_cr_le_mhalf(float %x) {
  %a = call float @as_if_atanf_cr(float %x)
  %c = fcmp ole float %a, -5.000000e-01
  ret i1 %c
}

; 6. Refusal control: fast-math flag must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @atanf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %a = call float @atanf(float %x)
  %c = fcmp fast olt float %a, 1.000000e+00
  ret i1 %c
}

; 7. Refusal control: variable threshold must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @atanf
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %a = call float @atanf(float %x)
  %c = fcmp ogt float %a, %y
  ret i1 %c
}

; 8. Refusal control: errno-observable call must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @atanf_errno
define i1 @refuse_errno(float %x) {
  %a = call float @atanf_errno(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

attributes #0 = { nounwind readnone willreturn }
