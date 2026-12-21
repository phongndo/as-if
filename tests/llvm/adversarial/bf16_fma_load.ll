; One lane of BF16 loaded from memory. A freeze of it lowers through
; VCVTNEPS2BF16, which flushes subnormals, so the FMA passes must leave this
; call alone. Stock LLVM 23.1.5 also flushes here: declining repairs nothing.
target triple = "x86_64-unknown-linux-gnu"

declare <1 x bfloat> @llvm.fma.v1bf16(<1 x bfloat>, <1 x bfloat>, <1 x bfloat>)

define <1 x bfloat> @fma(ptr %p, ptr %q, ptr %r) #0 {
  %a = load <1 x bfloat>, ptr %p, align 2
  %b = load <1 x bfloat>, ptr %q, align 2
  %c = load <1 x bfloat>, ptr %r, align 2
  %d = call <1 x bfloat> @llvm.fma.v1bf16(<1 x bfloat> %a, <1 x bfloat> %b, <1 x bfloat> %c)
  ret <1 x bfloat> %d
}

; One operand that needs a freeze is enough.
define <1 x bfloat> @addend(ptr %r) #0 {
  %c = load <1 x bfloat>, ptr %r, align 2
  %d = call <1 x bfloat> @llvm.fma.v1bf16(<1 x bfloat> splat (bfloat 2.0), <1 x bfloat> splat (bfloat 3.0), <1 x bfloat> %c)
  ret <1 x bfloat> %d
}

attributes #0 = { "target-features"="+avx512f,+fma,+f16c,+avx512bf16,+avx512bw,+avx512vl" }
