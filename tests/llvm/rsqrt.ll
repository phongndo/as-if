; FileCheck tests & refusal controls for `as-if-rsqrt` (`1.0 / sqrt(x) <pred> C`).
; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-rsqrt -verify-each -S %s

declare float @llvm.sqrt.f32(float)
declare double @llvm.sqrt.f64(double)

; 1. Positive f32 `1.0f / sqrtf(x) < 0.5f` -> zero sqrt, zero fdiv, preserves -0.0!
; CHECK-LABEL: define i1 @rsqrt_olt_f32(
; CHECK-NOT: @llvm.sqrt
; CHECK-NOT: fdiv
; CHECK: fcmp oge float
; CHECK: icmp eq i32 {{.*}}, -2147483648
; CHECK: ret i1
define i1 @rsqrt_olt_f32(float %x) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 1.000000e+00, %s
  %c = fcmp olt float %r, 5.000000e-01
  ret i1 %c
}

; 2. Swapped `0.5f < 1.0f / sqrtf(x)` (`ogt`) -> zero sqrt, zero fdiv, excludes -0.0!
; CHECK-LABEL: define i1 @rsqrt_ogt_swapped_f32(
; CHECK-NOT: @llvm.sqrt
; CHECK-NOT: fdiv
; CHECK: fcmp olt float
; CHECK: icmp ne i32 {{.*}}, -2147483648
; CHECK: ret i1
define i1 @rsqrt_ogt_swapped_f32(float %x) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 1.000000e+00, %s
  %c = fcmp olt float 5.000000e-01, %r
  ret i1 %c
}

; 3. Exact equality `1.0f / sqrtf(x) == 0.3f` (binary32 double-rounding interval!)
; CHECK-LABEL: define i1 @rsqrt_oeq_f32(
; CHECK-NOT: @llvm.sqrt
; CHECK-NOT: fdiv
; CHECK: fcmp oge float
; CHECK: fcmp olt float
; CHECK: ret i1
define i1 @rsqrt_oeq_f32(float %x) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 1.000000e+00, %s
  %c = fcmp oeq float %r, 0x3fd3333340000000
  ret i1 %c
}

; 4. Binary64 `1.0 / sqrt(x) <= 0.1` -> zero sqrt, zero fdiv!
; CHECK-LABEL: define i1 @rsqrt_ole_f64(
; CHECK-NOT: @llvm.sqrt
; CHECK-NOT: fdiv
; CHECK: fcmp oge double
; CHECK: icmp eq i64 {{.*}}, -9223372036854775808
; CHECK: ret i1
define i1 @rsqrt_ole_f64(double %x) {
  %s = call double @llvm.sqrt.f64(double %x)
  %r = fdiv double 1.000000e+00, %s
  %c = fcmp ole double %r, 1.000000e-01
  ret i1 %c
}

; 5. Refusal control: numerator != 1.0 (`2.0 / sqrt(x) < 0.5`) MUST NOT fold!
; CHECK-LABEL: define i1 @refuse_non_unit_num(
; CHECK: call float @llvm.sqrt.f32
; CHECK: fdiv float 2.000000e+00
define i1 @refuse_non_unit_num(float %x) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 2.000000e+00, %s
  %c = fcmp olt float %r, 5.000000e-01
  ret i1 %c
}

; 6. Refusal control: non-constant threshold MUST NOT fold!
; CHECK-LABEL: define i1 @refuse_var_thresh(
; CHECK: call float @llvm.sqrt.f32
; CHECK: fdiv float 1.000000e+00
define i1 @refuse_var_thresh(float %x, float %t) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 1.000000e+00, %s
  %c = fcmp olt float %r, %t
  ret i1 %c
}

; 7. Refusal control: fast-math flag on fcmp MUST NOT fold!
; CHECK-LABEL: define i1 @refuse_fast_flag(
; CHECK: call float @llvm.sqrt.f32
; CHECK: fdiv float 1.000000e+00
define i1 @refuse_fast_flag(float %x) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 1.000000e+00, %s
  %c = fcmp fast olt float %r, 5.000000e-01
  ret i1 %c
}

; 8. Refusal control: negative threshold `C = -1.0f` MUST NOT fold!
; CHECK-LABEL: define i1 @refuse_neg_thresh(
; CHECK: call float @llvm.sqrt.f32
; CHECK: fdiv float 1.000000e+00
define i1 @refuse_neg_thresh(float %x) {
  %s = call float @llvm.sqrt.f32(float %x)
  %r = fdiv float 1.000000e+00, %s
  %c = fcmp olt float %r, -1.000000e+00
  ret i1 %c
}
