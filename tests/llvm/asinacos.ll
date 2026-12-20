; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-asin-acos -verify-each -S %s | FileCheck %s

declare float @asinf(float) #0
declare float @acosf(float) #0
declare float @llvm.asin.f32(float) #0
declare float @llvm.acos.f32(float) #0
declare float @as_if_asinf_cr(float) #0
declare float @as_if_acosf_cr(float) #0
declare float @asinf_errno(float)

; 1. asinf(x) < 1.0 -> domain-guarded closed interval [-1.0, k] (ZERO asinf call!)
; CHECK-LABEL: define i1 @asin_lt_one(float %x)
; CHECK-NOT: call float @asinf
; CHECK: fcmp oge float {{.*}}, -1.000000e+00
; CHECK: fcmp ole float
; CHECK: and i1
; CHECK: ret i1
define i1 @asin_lt_one(float %x) {
  %a = call float @asinf(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; 2. acosf(x) < 1.0 (antitone!) -> domain-guarded closed interval [k, +1.0] (ZERO acosf call!)
; CHECK-LABEL: define i1 @acos_lt_one(float %x)
; CHECK-NOT: call float @acosf
; CHECK: fcmp oge float
; CHECK: fcmp ole float {{.*}}, 1.000000e+00
; CHECK: and i1
; CHECK: ret i1
define i1 @acos_lt_one(float %x) {
  %a = call float @acosf(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; 3. Unordered predicate: acosf(x) ugt 1.0 -> negated ordered interval (NaN & |x|>1 return true!)
; CHECK-LABEL: define i1 @acos_ugt_one(float %x)
; CHECK-NOT: call float @acosf
; CHECK: fcmp oge float
; CHECK: fcmp ole float {{.*}}, 1.000000e+00
; CHECK: xor i1
; CHECK: ret i1
define i1 @acos_ugt_one(float %x) {
  %a = call float @acosf(float %x)
  %c = fcmp ugt float %a, 1.000000e+00
  ret i1 %c
}

; 4. LLVM 23 intrinsic @llvm.asin.f32(x) >= 0.5
; CHECK-LABEL: define i1 @asin_intrinsic_ge_half(float %x)
; CHECK-NOT: call float @llvm.asin.f32
; CHECK: fcmp oge float
; CHECK: fcmp ole float {{.*}}, 1.000000e+00
; CHECK: ret i1
define i1 @asin_intrinsic_ge_half(float %x) {
  %a = call float @llvm.asin.f32(float %x)
  %c = fcmp oge float %a, 5.000000e-01
  ret i1 %c
}

; 5. LLVM 23 intrinsic @llvm.acos.f32(x) == 0.0 -> single point x == 1.0!
; CHECK-LABEL: define i1 @acos_eq_zero(float %x)
; CHECK-NOT: call float @llvm.acos.f32
; CHECK: fcmp oeq float {{.*}}, 1.000000e+00
; CHECK: ret i1
define i1 @acos_eq_zero(float %x) {
  %a = call float @llvm.acos.f32(float %x)
  %c = fcmp oeq float %a, 0.000000e+00
  ret i1 %c
}

; 6. Out-of-range constant: asinf(x) > 2.0 -> always false (no call!)
; CHECK-LABEL: define i1 @asin_gt_two(float %x)
; CHECK-NOT: call float @asinf
; CHECK: ret i1 false
define i1 @asin_gt_two(float %x) {
  %a = call float @asinf(float %x)
  %c = fcmp ogt float %a, 2.000000e+00
  ret i1 %c
}

; 7. Direct 0-ULP call: as_if_acosf_cr(x) >= 1.57079637 (pi/2, hitting FP64 trap boundary 0x328885a3!)
; CHECK-LABEL: define i1 @acos_cr_ge_pi2(float %x)
; CHECK-NOT: call float @as_if_acosf_cr
; CHECK: fcmp oge float {{.*}}, -1.000000e+00
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @acos_cr_ge_pi2(float %x) {
  %a = call float @as_if_acosf_cr(float %x)
  %c = fcmp oge float %a, 0x3FF921FB60000000
  ret i1 %c
}

; 8. Refusal control: fast-math flag must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @asinf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %a = call float @asinf(float %x)
  %c = fcmp fast olt float %a, 1.000000e+00
  ret i1 %c
}

; 9. Refusal control: variable threshold must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @acosf
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %a = call float @acosf(float %x)
  %c = fcmp ogt float %a, %y
  ret i1 %c
}

; 10. Refusal control: errno-observable call (may write memory) must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @asinf_errno
define i1 @refuse_errno(float %x) {
  %a = call float @asinf_errno(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; 11. Refusal control: NaN threshold must NOT be rewritten
; CHECK-LABEL: define i1 @refuse_nan_const(float %x)
; CHECK: call float @asinf
; CHECK: fcmp olt float %a, +qnan
define i1 @refuse_nan_const(float %x) {
  %a = call float @asinf(float %x)
  %c = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %c
}

attributes #0 = { nounwind willreturn memory(none) }
