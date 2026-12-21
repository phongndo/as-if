; Tuning for 256-bit vectors makes ZMM types illegal here. A pass which
; adds a 512-bit intrinsic must raise min-legal-vector-width, or llc aborts.
target triple = "x86_64-unknown-linux-gnu"

declare <16 x float> @llvm.sqrt.v16f32(<16 x float>)
declare bfloat @llvm.fma.bf16(bfloat, bfloat, bfloat)

define void @inverse(ptr %src, ptr %dst) #0 {
  %x = load <16 x float>, ptr %src, align 4
  %y = call <16 x float> @llvm.sqrt.v16f32(<16 x float> %x)
  %z = fdiv <16 x float> splat (float 1.0), %y
  store <16 x float> %z, ptr %dst, align 4
  ret void
}

define void @fma(ptr %src, ptr %dst) #0 {
  %x = load bfloat, ptr %src, align 2
  %y = call bfloat @llvm.fma.bf16(bfloat %x, bfloat %x, bfloat %x)
  store bfloat %y, ptr %dst, align 2
  ret void
}

attributes #0 = { "min-legal-vector-width"="0" "prefer-vector-width"="256" "target-features"="+avx512f,+fma,+avx512bf16,+avx512bw,+avx512vl" }
