; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-hypot -verify-each -S %s | FileCheck %s

declare float @hypotf(float, float) nounwind willreturn
declare double @hypot(double, double) nounwind willreturn memory(none)
declare float @_ZSt5hypotfff(float, float, float) nounwind willreturn memory(none)
declare double @_ZSt5hypotddd(double, double, double) nounwind willreturn memory(none)

; --- Positive controls ---

; Value-producing FP32 compare: stays 100% branchless Sterbenz (vectorizable!).
; CHECK-LABEL: define i1 @f32_lt(
; CHECK-NOT: call float @hypotf
; CHECK-NOT: asif.hypot.slow
; CHECK: call float @llvm.fabs.f32
; CHECK: fpext float
; CHECK: fsub double
; CHECK: ret i1
define i1 @f32_lt(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_le(
; CHECK-NOT: call float @hypotf
; CHECK: fcmp ole double
; CHECK: ret i1
define i1 @f32_le(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp ole float %h, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_gt_swapped(
; CHECK-NOT: call float @hypotf
; CHECK: fcmp oeq float %asif.vax, +inf
; CHECK: ret i1
define i1 @f32_gt_swapped(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float 1.000000e+00, %h
  ret i1 %c
}

; CHECK-LABEL: define i1 @f32_uge(
; CHECK-NOT: call float @hypotf
; CHECK: xor i1
; CHECK: ret i1
define i1 @f32_uge(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp uge float %h, 1.000000e+00
  ret i1 %c
}

; Branch-conditioned scalar FP32 compare: uses boxless 2-FMA fast path + cold Sterbenz (zero hypotf!).
; CHECK-LABEL: define i32 @f32_branch_2fma(
; CHECK-NOT: call float @hypotf
; CHECK: call float @llvm.fma.f32
; CHECK: call float @llvm.fma.f32
; CHECK: br i1 %asif.amb, label %asif.hypot.slow, label %asif.hypot.merge
; CHECK: asif.hypot.slow:
; CHECK: fpext float
; CHECK: asif.hypot.merge:
; CHECK: phi i1
define i32 @f32_branch_2fma(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  br i1 %c, label %hit, label %miss
hit:
  ret i32 1
miss:
  ret i32 0
}

; Runtime (non-constant) FP32 threshold r: branchless exact Sterbenz (LICM-hoistable!).
; CHECK-LABEL: define i1 @f32_runtime_r(
; CHECK-NOT: call float @hypotf
; CHECK: bitcast float
; CHECK: fpext float
; CHECK: fsub double
; CHECK: ret i1
define i1 @f32_runtime_r(float %x, float %y, float %r) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, %r
  ret i1 %c
}

; FP64 constant threshold: boxless 2-FMA + cold hypot fallback.
; CHECK-LABEL: define i1 @f64_lt(
; CHECK: call double @llvm.fma.f64
; CHECK: call double @llvm.fma.f64
; CHECK: br i1 %asif.amb, label %asif.hypot.slow, label %asif.hypot.merge
; CHECK: asif.hypot.slow:
; CHECK: call double @hypot(
; CHECK: asif.hypot.merge:
; CHECK: phi i1
define i1 @f64_lt(double %x, double %y) {
  %h = call double @hypot(double %x, double %y)
  %c = fcmp olt double %h, 1.000000e+00
  ret i1 %c
}

; FP64 runtime threshold: boxless 2-FMA + exponent-band guard + cold hypot fallback.
; CHECK-LABEL: define i1 @f64_runtime_r(
; CHECK: fmul double
; CHECK: call double @llvm.fma.f64
; CHECK: call double @llvm.fma.f64
; CHECK: br i1 %asif.amb.all, label %asif.hypot.slow, label %asif.hypot.merge
; CHECK: asif.hypot.slow:
; CHECK: call double @hypot(
define i1 @f64_runtime_r(double %x, double %y, double %r) {
  %h = call double @hypot(double %x, double %y)
  %c = fcmp olt double %h, %r
  ret i1 %c
}

; 3D C++17 std::hypot(float, float, float) < c: boxless 3-FMA + cold fallback.
; CHECK-LABEL: define i1 @f32_3d_lt(
; CHECK: call float @llvm.fma.f32
; CHECK: call float @llvm.fma.f32
; CHECK: call float @llvm.fma.f32
; CHECK: br i1 %asif.amb, label %asif.hypot3.slow, label %asif.hypot3.merge
; CHECK: asif.hypot3.slow:
; CHECK: call float @_ZSt5hypotfff(
define i1 @f32_3d_lt(float %x, float %y, float %z) {
  %h = call float @_ZSt5hypotfff(float %x, float %y, float %z)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; 3D C++17 std::hypot(double, double, double) > c: boxless 3-FMA + ULE guard + cold fallback.
; CHECK-LABEL: define i1 @f64_3d_gt(
; CHECK: call double @llvm.fma.f64
; CHECK: call double @llvm.fma.f64
; CHECK: call double @llvm.fma.f64
; CHECK: fcmp ule double
; CHECK: br i1 %asif.amb, label %asif.hypot3.slow, label %asif.hypot3.merge
; CHECK: asif.hypot3.slow:
; CHECK: call double @_ZSt5hypotddd(
define i1 @f64_3d_gt(double %x, double %y, double %z) {
  %h = call double @_ZSt5hypotddd(double %x, double %y, double %z)
  %c = fcmp ogt double %h, 1.000000e+00
  ret i1 %c
}

; --- Negative refusal controls ---

; Errno-writing hypot (missing memory(none)) MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_errno(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; nobuiltin MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_nobuiltin(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_nobuiltin(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none) nobuiltin
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; Fast-math flag MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_fmf(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_fmf(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp nnan olt float %h, 1.000000e+00
  ret i1 %c
}

; StrictFP MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_strictfp(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_strictfp(float %x, float %y) strictfp {
  %h = call float @hypotf(float %x, float %y) memory(none) strictfp
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; Non-IEEE denormal mode MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_ftz(
; CHECK: call float @hypotf(
; CHECK: ret i1
define i1 @refuse_ftz(float %x, float %y) denormal_fpenv(ieee, float: preservesign) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  ret i1 %c
}

; Multi-use hypotf MUST NOT be folded.
; CHECK-LABEL: define float @refuse_multiuse(
; CHECK: call float @hypotf(
define float @refuse_multiuse(float %x, float %y, ptr %out) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 1.000000e+00
  store i1 %c, ptr %out
  ret float %h
}

; Negative, zero, +Inf, and NaN constant thresholds MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_neg_r(
; CHECK: call float @hypotf(
define i1 @refuse_neg_r(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, -1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_nan_r(
; CHECK: call float @hypotf(
define i1 @refuse_nan_r(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 0x7FF8000000000000
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_inf_r(
; CHECK: call float @hypotf(
define i1 @refuse_inf_r(float %x, float %y) {
  %h = call float @hypotf(float %x, float %y) memory(none)
  %c = fcmp olt float %h, 0x7FF0000000000000
  ret i1 %c
}

; Extreme FP64 exponent outside [-450, 500] MUST NOT be folded.
; CHECK-LABEL: define i1 @refuse_f64_extreme(
; CHECK: call double @hypot(
; CHECK-NOT: asif.hypot.slow
define i1 @refuse_f64_extreme(double %x, double %y) {
  %h = call double @hypot(double %x, double %y)
  %c = fcmp olt double %h, 1.000000e+200
  ret i1 %c
}
