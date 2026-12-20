; glibc on z returns 0x40441b7a for 0x3f8f54eb. The correctly rounded
; result is 0x40441b79. The contract here specifies no such accuracy.
declare float @expf(float) nounwind willreturn memory(none)
declare float @llvm.exp.f32(float)

define i32 @ordinary(float %x) {
  %y = call float @expf(float %x)
  %c = fcmp oeq float %y, 0x4008836F40000000
  %r = zext i1 %c to i32
  ret i32 %r
}

define i32 @intrinsic(float %x) {
  %y = call float @llvm.exp.f32(float %x)
  %c = fcmp oeq float %y, 0x4008836F40000000
  %r = zext i1 %c to i32
  ret i32 %r
}
