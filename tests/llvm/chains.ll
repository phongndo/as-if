; CHECK-LABEL: define i1 @rms_zero
; CHECK-NOT: fdiv
; CHECK-NOT: call
; CHECK: %[[X:.*]] = freeze float %x
; CHECK: fcmp ole float %[[X]], 2.242080e-43
; CHECK: fcmp ogt float %[[X]], -2.256090e-43
; CHECK: and i1
define i1 @rms_zero(float %x) {
  %d = fdiv float %x, 320.0
  %s = call float @llvm.sqrt.f32(float %d)
  %k = fcmp ole float %s, 0.0
  ret i1 %k
}

; CHECK-LABEL: define <4 x i1> @rms_splat
; CHECK-NOT: fdiv
; CHECK-NOT: call
; CHECK: fcmp ogt <4 x float> %x, splat (float 3.200000e-02)
define <4 x i1> @rms_splat(<4 x float> noundef %x) {
  %d = fdiv <4 x float> %x, splat (float 320.0)
  %s = call <4 x float> @llvm.sqrt.v4f32(<4 x float> %d)
  %k = fcmp olt <4 x float> splat (float f0x3C23D70A), %s
  ret <4 x i1> %k
}

; CHECK-LABEL: define i1 @split
; CHECK-NOT: fmul
; CHECK-NOT: fsub
; CHECK: fcmp ogt double %x, f0x3FD5555555555556
define i1 @split(double noundef %x) {
  %m = fmul double 3.0, %x
  %s = fsub double %m, 1.0
  %k = fcmp ogt double %s, 0.0
  ret i1 %k
}

; CHECK-LABEL: define i1 @fused
; CHECK-NOT: call
; CHECK: fcmp ogt double %x, f0x3FD5555555555555
define i1 @fused(double noundef %x) {
  %s = call double @llvm.fma.f64(double %x, double 3.0, double -1.0)
  %k = fcmp ogt double %s, 0.0
  ret i1 %k
}

; CHECK-LABEL: define i1 @shared
; CHECK: %m = fmul double %x, 3.000000e+00
; CHECK: store double %m
; CHECK-NOT: fsub
; CHECK: fcmp ogt double %m, 1.000000e+00
define i1 @shared(double noundef %x, ptr %out) {
  %m = fmul double %x, 3.0
  store double %m, ptr %out
  %s = fsub double %m, 1.0
  %k = fcmp ogt double %s, 0.0
  ret i1 %k
}

; CHECK-LABEL: define i1 @strict
; CHECK: fdiv double
define i1 @strict(double %x) strictfp {
  %q = fdiv double %x, 3.0
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @denormal
; CHECK: fmul float
define i1 @denormal(float %x) denormal_fpenv(preservesign) {
  %q = fmul float %x, 3.0
  %r = fcmp olt float %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @approx
; CHECK: fdiv arcp double
define i1 @approx(double %x) {
  %q = fdiv arcp double %x, 3.0
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @accuracy
; CHECK: fdiv double
define i1 @accuracy(double %x) {
  %q = fdiv double %x, 3.0, !fpmath !0
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @reciprocal
; CHECK: fdiv double
define i1 @reciprocal(double %x) {
  %q = fdiv double 3.0, %x
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @neg
; CHECK: fmul double
define i1 @neg(double %x) {
  %q = fmul double %x, -3.0
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @zero
; CHECK: fdiv double
define i1 @zero(double %x) {
  %q = fdiv double %x, 0.0
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @infinite
; CHECK: fadd double
define i1 @infinite(double %x) {
  %q = fadd double %x, f0x7FF0000000000000
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define i1 @reverse
; CHECK: fsub double
define i1 @reverse(double %x) {
  %q = fsub double 3.0, %x
  %r = fcmp olt double %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define <2 x i1> @nonsplat
; CHECK: fdiv <2 x float>
define <2 x i1> @nonsplat(<2 x float> %x) {
  %q = fdiv <2 x float> %x, <float 3.0, float 4.0>
  %r = fcmp olt <2 x float> %q, splat (float 1.0)
  ret <2 x i1> %r
}

; CHECK-LABEL: define i1 @narrow_flush
; CHECK: fmul half
define i1 @narrow_flush(half %x) denormal_fpenv(ieee, float: dynamic) {
  %q = fmul half %x, 3.0
  %r = fcmp olt half %q, 1.0
  ret i1 %r
}

; CHECK-LABEL: define <vscale x 2 x i1> @scalable
; CHECK: fdiv <vscale x 2 x float>
define <vscale x 2 x i1> @scalable(<vscale x 2 x float> %x) {
  %q = fdiv <vscale x 2 x float> %x, splat (float 3.0)
  %r = fcmp olt <vscale x 2 x float> %q, splat (float 1.0)
  ret <vscale x 2 x i1> %r
}

declare float @llvm.sqrt.f32(float)
declare <4 x float> @llvm.sqrt.v4f32(<4 x float>)
declare double @llvm.fma.f64(double, double, double)
!0 = !{float 2.0}
