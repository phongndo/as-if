; LLVM 23 lowers a frozen load of bfloat, or the integer form of a one-lane
; bfloat vector, through VCVTNEPS2BF16, which flushes subnormals. The stock
; functions are right, so each pass must leave them alone. One-lane FMA is in
; bf16_fma_load.ll, since stock LLVM already flushes it.
target triple = "x86_64-unknown-linux-gnu"

declare bfloat @llvm.sqrt.bf16(bfloat)

define i1 @root(ptr %p) #0 {
  %x = load bfloat, ptr %p, align 2
  %y = call bfloat @llvm.sqrt.bf16(bfloat %x)
  %r = fcmp ogt bfloat %y, f0x1F00
  ret i1 %r
}

define i1 @chain(ptr %p) #0 {
  %x = load bfloat, ptr %p, align 2
  %y = fmul bfloat %x, 2.0
  %r = fcmp ogt bfloat %y, 0.0
  ret i1 %r
}

define <1 x i1> @quotient(ptr %p, ptr %q) #0 {
  %x = load <1 x bfloat>, ptr %p, align 2
  %y = load <1 x bfloat>, ptr %q, align 2
  %z = fdiv <1 x bfloat> %x, %y
  %r = fcmp ogt <1 x bfloat> %z, splat (bfloat 1.0)
  ret <1 x i1> %r
}

attributes #0 = { "target-features"="+avx512f,+fma,+avx512bf16,+avx512bw,+avx512vl" }
