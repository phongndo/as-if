; Explicit target features can coexist with software FP.
target triple = "x86_64-unknown-linux-gnu"

declare <16 x bfloat> @llvm.fma.v16bf16(<16 x bfloat>, <16 x bfloat>, <16 x bfloat>)

define void @oddsoft(ptr %src, ptr %dst) "target-features"="+avx512f,+fma,+avx512bf16,+avx512bw,+avx512vl,+soft-float" {
  %x = load <16 x bfloat>, ptr %src, align 2
  %y = call <16 x bfloat> @llvm.fma.v16bf16(<16 x bfloat> %x, <16 x bfloat> %x, <16 x bfloat> %x)
  store <16 x bfloat> %y, ptr %dst, align 2
  ret void
}
