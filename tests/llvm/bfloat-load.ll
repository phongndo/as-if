; From as-if-bfpack, x86-64-v3. No FP arithmetic, no inserts, and
; freeze is on i16. The first output must copy every bit; the second
; must invert bit 4 of each even element. See docs/bfone.md.
target triple = "x86_64-unknown-linux-gnu"

define void @load_frozen(ptr %a, ptr %out, ptr %q) {
  %x = load <16 x bfloat>, ptr %a, align 2
  %y = bitcast <16 x bfloat> %x to <16 x i16>
  %z = freeze <16 x i16> %y
  %p = bitcast <16 x i16> %z to <8 x i32>
  %r = xor <8 x i32> %p, splat (i32 16)
  store <16 x i16> %z, ptr %out, align 2
  store <8 x i32> %r, ptr %q, align 2
  ret void
}

define void @load_integer(ptr %a, ptr %out, ptr %q) {
  %y = load <16 x i16>, ptr %a, align 2
  %z = freeze <16 x i16> %y
  %p = bitcast <16 x i16> %z to <8 x i32>
  %r = xor <8 x i32> %p, splat (i32 16)
  store <16 x i16> %z, ptr %out, align 2
  store <8 x i32> %r, ptr %q, align 2
  ret void
}

define void @load_plain(ptr %a, ptr %out, ptr %q) {
  %x = load <16 x bfloat>, ptr %a, align 2
  %z = bitcast <16 x bfloat> %x to <16 x i16>
  %p = bitcast <16 x i16> %z to <8 x i32>
  %r = xor <8 x i32> %p, splat (i32 16)
  store <16 x i16> %z, ptr %out, align 2
  store <8 x i32> %r, ptr %q, align 2
  ret void
}
