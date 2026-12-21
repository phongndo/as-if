; On 71ce5034 the stock pointer kernel compiles under software FP.
; Applying as-if-up-inverse introduces an unsupported x86 intrinsic.
target triple = "x86_64-unknown-linux-gnu"

declare <16 x float> @llvm.sqrt.v16f32(<16 x float>)

define void @soft(ptr %src, ptr %dst) "target-features"="+avx512f,+fma,+soft-float" {
  %x = load <16 x float>, ptr %src, align 4
  %y = call <16 x float> @llvm.sqrt.v16f32(<16 x float> %x)
  %z = fdiv <16 x float> splat (float 1.0), %y
  store <16 x float> %z, ptr %dst, align 4
  ret void
}
