; -fma(a, b, c) for docs/upstream/llvm-aarch64-fnmadd.md. `plain` has no fast-math flag, `nsz` may
; ignore the sign of a zero.
declare double @llvm.fma.f64(double, double, double)
declare float @llvm.fma.f32(float, float, float)

define double @plain(double %a, double %b, double %c) {
  %r = call double @llvm.fma.f64(double %a, double %b, double %c)
  %n = fneg double %r
  ret double %n
}

define float @plain32(float %a, float %b, float %c) {
  %r = call float @llvm.fma.f32(float %a, float %b, float %c)
  %n = fneg float %r
  ret float %n
}

define double @nsz(double %a, double %b, double %c) {
  %r = call nsz double @llvm.fma.f64(double %a, double %b, double %c)
  %n = fneg nsz double %r
  ret double %n
}
