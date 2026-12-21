; Input 0x0040 takes the first edge. Its correctly rounded reciprocal
; is BF16 0x7f00. Preserve the shared first division on the other edge.
define void @shared_bf16(ptr %dst, ptr %src) {
entry:
  %x = load bfloat, ptr %src, align 2
  %a = fdiv bfloat 1.0, %x
  %u = bitcast bfloat %x to i16
  %small = icmp ult i16 %u, 128
  br i1 %small, label %leave, label %chain
leave:
  store bfloat %a, ptr %dst, align 2
  ret void
chain:
  %b = fdiv bfloat 1.0, %a
  %c = fdiv bfloat 1.0, %b
  store bfloat %c, ptr %dst, align 2
  ret void
}
