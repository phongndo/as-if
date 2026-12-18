; A load/insert/freeze/store reduction from SLP on the BF16 FMA tail.
; There is no floating-point math, so each defined input word must survive.
target triple = "x86_64-unknown-linux-gnu"

define void @pack_frozen(ptr %a, ptr %b, ptr %out) {
  %x = load bfloat, ptr %a, align 2
  %y = load bfloat, ptr %b, align 2
  %v = insertelement <2 x bfloat> poison, bfloat %x, i64 0
  %w = insertelement <2 x bfloat> %v, bfloat %y, i64 1
  %r = freeze <2 x bfloat> %w
  store <2 x bfloat> %r, ptr %out, align 2
  ret void
}

define void @pack_plain(ptr %a, ptr %b, ptr %out) {
  %x = load bfloat, ptr %a, align 2
  %y = load bfloat, ptr %b, align 2
  %v = insertelement <2 x bfloat> poison, bfloat %x, i64 0
  %w = insertelement <2 x bfloat> %v, bfloat %y, i64 1
  store <2 x bfloat> %w, ptr %out, align 2
  ret void
}

define void @pack_integer(ptr %a, ptr %b, ptr %out) {
  %x = load i16, ptr %a, align 2
  %y = load i16, ptr %b, align 2
  %v = insertelement <2 x i16> poison, i16 %x, i64 0
  %w = insertelement <2 x i16> %v, i16 %y, i64 1
  %r = freeze <2 x i16> %w
  store <2 x i16> %r, ptr %out, align 2
  ret void
}
