; CHECK-LABEL: define i1 @counterexample
; CHECK-NOT: call
; CHECK: fcmp ole float %x, 2.250000e+00
; CHECK: fcmp oge float %x, 0.000000e+00
; CHECK: and i1
define i1 @counterexample(float noundef %x) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp olt float %r, f0x3FC00001
  ret i1 %b
}

; CHECK-LABEL: define <8 x i1> @splat
; CHECK-NOT: call
; CHECK: fcmp ogt <8 x float> %x, splat (float f0x3F800001)
define <8 x i1> @splat(<8 x float> noundef %x) {
  %r = call <8 x float> @llvm.sqrt.v8f32(<8 x float> %x)
  %b = fcmp olt <8 x float> splat (float 1.0), %r
  ret <8 x i1> %b
}

; CHECK-LABEL: define i1 @possible_undef
; CHECK: %[[X:.*]] = freeze double %x
; CHECK: fcmp ole double %[[X]],
; CHECK: fcmp oge double %[[X]],
define i1 @possible_undef(double %x) {
  %r = call double @llvm.sqrt.f64(double %x)
  %b = fcmp ole double %r, 1.0
  ret i1 %b
}

; CHECK-LABEL: define i1 @flush
; CHECK: call float @llvm.sqrt.f32
define i1 @flush(float %x) denormal_fpenv(preservesign) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp olt float %r, 1.0
  ret i1 %b
}

; CHECK-LABEL: define i1 @dynamic
; CHECK: call float @llvm.sqrt.f32
define i1 @dynamic(float %x, float %y) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp olt float %r, %y
  ret i1 %b
}

; CHECK-LABEL: define i1 @strict
; CHECK: call float @llvm.sqrt.f32
define i1 @strict(float %x) strictfp {
  %r = call float @llvm.sqrt.f32(float %x) strictfp
  %b = fcmp olt float %r, 1.0
  ret i1 %b
}

; CHECK-LABEL: define i1 @approx
; CHECK: call afn float @llvm.sqrt.f32
define i1 @approx(float %x) {
  %r = call afn float @llvm.sqrt.f32(float %x)
  %b = fcmp olt float %r, 1.0
  ret i1 %b
}

; CHECK-LABEL: define i1 @multi
; CHECK: call float @llvm.sqrt.f32
define i1 @multi(float %x, ptr %out) {
  %r = call float @llvm.sqrt.f32(float %x)
  store float %r, ptr %out
  %b = fcmp olt float %r, 1.0
  ret i1 %b
}

; CHECK-LABEL: define i1 @narrow_flush
; CHECK: call bfloat @llvm.sqrt.bf16
define i1 @narrow_flush(bfloat %x) denormal_fpenv(ieee, float: preservesign) {
  %r = call bfloat @llvm.sqrt.bf16(bfloat %x)
  %b = fcmp olt bfloat %r, 1.0
  ret i1 %b
}

; CHECK-LABEL: define <vscale x 2 x i1> @scalable
; CHECK: call <vscale x 2 x float> @llvm.sqrt.nxv2f32
define <vscale x 2 x i1> @scalable(<vscale x 2 x float> %x) {
  %r = call <vscale x 2 x float> @llvm.sqrt.nxv2f32(<vscale x 2 x float> %x)
  %b = fcmp olt <vscale x 2 x float> %r, splat (float 1.0)
  ret <vscale x 2 x i1> %b
}

declare bfloat @llvm.sqrt.bf16(bfloat)
declare <vscale x 2 x float> @llvm.sqrt.nxv2f32(<vscale x 2 x float>)
declare float @llvm.sqrt.f32(float)
declare double @llvm.sqrt.f64(double)
declare <8 x float> @llvm.sqrt.v8f32(<8 x float>)
