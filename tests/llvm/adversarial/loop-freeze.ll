; One dynamic call, one static comparator, two dynamic observations.
; The defined result must remain the same through both loop iterations.
declare noundef float @as_if_sechf_cr(float) memory(none) nounwind willreturn "as-if-math"="rne-v1"

define i1 @repeated() {
entry:
  %x = select i1 undef, float 0.0, float 2.0
  %y = call noundef float @as_if_sechf_cr(float %x)
  br label %loop

loop:
  %last = phi i1 [false, %entry], [%cmp, %loop]
  %done = phi i1 [false, %entry], [true, %loop]
  %cmp = fcmp olt float %y, 0.5
  br i1 %done, label %exit, label %loop

exit:
  %r = xor i1 %cmp, %last
  ret i1 %r
}
