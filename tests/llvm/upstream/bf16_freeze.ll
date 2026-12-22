; LLVM lowers `freeze bfloat` through float and back, which is not the identity.
; bf16_freeze.py runs this file. The first three functions show the defect, and
; the last three are correct. docs/upstream/llvm-bf16-freeze.md has the analysis.
target triple = "x86_64-unknown-linux-gnu"

define void @copy(ptr %p, ptr %q) {
  %x = load bfloat, ptr %p, align 2
  %y = freeze bfloat %x
  store bfloat %y, ptr %q, align 2
  ret void
}

define i1 @cmp(ptr %p) {
  %x = load bfloat, ptr %p, align 2
  %y = freeze bfloat %x
  %r = fcmp ogt bfloat %y, 0.0
  ret i1 %r
}

define i16 @bits(ptr %p) {
  %x = load <1 x bfloat>, ptr %p, align 2
  %i = bitcast <1 x bfloat> %x to <1 x i16>
  %f = freeze <1 x i16> %i
  %r = extractelement <1 x i16> %f, i32 0
  ret i16 %r
}

define void @copy_plain(ptr %p, ptr %q) {
  %x = load bfloat, ptr %p, align 2
  store bfloat %x, ptr %q, align 2
  ret void
}

define i1 @cmp_plain(ptr %p) {
  %x = load bfloat, ptr %p, align 2
  %r = fcmp ogt bfloat %x, 0.0
  ret i1 %r
}

define i16 @bits_plain(ptr %p) {
  %x = load i16, ptr %p, align 2
  %f = freeze i16 %x
  ret i16 %f
}
