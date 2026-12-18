; CHECK-LABEL: define <4 x i1> @upper
; CHECK-NOT: @llvm.sqrt
; CHECK: add <4 x i64> {{.*}}, splat (i64 1)
; CHECK: @llvm.umin.v4i64({{.*}}splat (i64 9218868437227405311))
; CHECK: fsub <4 x double> zeroinitializer, %x
; CHECK: @llvm.fma.v4f64
; CHECK: add <4 x i64> {{.*}}, splat (i64 -9223372036854775808)
; CHECK: icmp ule <4 x i64> {{.*}}, splat (i64 9218868437227405312)
; CHECK: fcmp oge <4 x double> %x, zeroinitializer
; CHECK: fcmp ord <4 x double> %y, zeroinitializer
define <4 x i1> @upper(<4 x double> noundef %x, <4 x double> noundef %y) {
  %r = call <4 x double> @llvm.sqrt.v4f64(<4 x double> %x)
  %b = fcmp ole <4 x double> %r, %y
  ret <4 x i1> %b
}

; CHECK-LABEL: define i1 @lower
; CHECK: %[[X:.*]] = freeze float %x
; CHECK: %[[Y:.*]] = freeze float %y
; CHECK: bitcast float %[[Y]] to i32
; CHECK: @llvm.smax.i32
; CHECK: sub i32 {{.*}}, 1
; CHECK: fneg float %[[X]]
; CHECK: @llvm.fma.f32({{.*}}float %[[Y]],
; CHECK: icmp ule i32 {{.*}}, 2139095040
; CHECK: fcmp oge float %[[X]], 0.000000e+00
; CHECK: xor i1 {{.*}}, true
define i1 @lower(float %x, float %y) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp ule float %y, %r
  ret i1 %b
}

; CHECK-LABEL: define i1 @flush
; CHECK: call float @llvm.sqrt.f32
define i1 @flush(float %x, float %y) denormal_fpenv(preservesign) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp olt float %r, %y
  ret i1 %b
}

; CHECK-LABEL: define i1 @eq
; CHECK: call float @llvm.sqrt.f32
define i1 @eq(float %x, float %y) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp oeq float %r, %y
  ret i1 %b
}

; CHECK-LABEL: define i1 @strict
; CHECK: call float @llvm.sqrt.f32
define i1 @strict(float %x, float %y) strictfp {
  %r = call float @llvm.sqrt.f32(float %x) strictfp
  %b = fcmp ogt float %r, %y
  ret i1 %b
}

; CHECK-LABEL: define i1 @half
; CHECK: call half @llvm.sqrt.f16
define i1 @half(half %x, half %y) {
  %r = call half @llvm.sqrt.f16(half %x)
  %b = fcmp olt half %r, %y
  ret i1 %b
}

; CHECK-LABEL: define i1 @accuracy
; CHECK: call float @llvm.sqrt.f32
define i1 @accuracy(float %x, float %y) {
  %r = call float @llvm.sqrt.f32(float %x), !fpmath !0
  %b = fcmp olt float %r, %y
  ret i1 %b
}

; CHECK-LABEL: define i1 @fastcmp
; CHECK: call float @llvm.sqrt.f32
define i1 @fastcmp(float %x, float %y) {
  %r = call float @llvm.sqrt.f32(float %x)
  %b = fcmp nsz olt float %r, %y
  ret i1 %b
}

; CHECK-LABEL: define <vscale x 2 x i1> @scalable
; CHECK: call <vscale x 2 x float> @llvm.sqrt.nxv2f32
define <vscale x 2 x i1> @scalable(<vscale x 2 x float> %x, <vscale x 2 x float> %y) {
  %r = call <vscale x 2 x float> @llvm.sqrt.nxv2f32(<vscale x 2 x float> %x)
  %b = fcmp olt <vscale x 2 x float> %r, %y
  ret <vscale x 2 x i1> %b
}

declare <vscale x 2 x float> @llvm.sqrt.nxv2f32(<vscale x 2 x float>)
declare float @llvm.sqrt.f32(float)
declare half @llvm.sqrt.f16(half)
declare <4 x double> @llvm.sqrt.v4f64(<4 x double>)
!0 = !{float 1.0}
