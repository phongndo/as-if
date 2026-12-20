; The first predicate is false for every input. The other four are true.
declare float @as_if_logndtrf_cr(float) #0
declare float @as_if_i0f_cr(float) #0
declare float @as_if_k0f_cr(float) #0
declare float @as_if_logitf_cr(float) #0
declare float @as_if_sechf_cr(float) #0
attributes #0 = { nounwind willreturn memory(none) "as-if-math"="rne-v1" }

define i1 @logndtr_gt_nan() {
  %y = call float @as_if_logndtrf_cr(float 0.0)
  %c = fcmp ogt float %y, 0x7FF8000020000000
  ret i1 %c
}

define i1 @i0_true_nan(float %x) {
  %y = call float @as_if_i0f_cr(float %x)
  %c = fcmp true float %y, 0x7FF8000020000000
  ret i1 %c
}

define i1 @k0_true_nan(float %x) {
  %y = call float @as_if_k0f_cr(float %x)
  %c = fcmp true float %y, 0x7FF8000020000000
  ret i1 %c
}

define i1 @logit_true_nan(float %x) {
  %y = call float @as_if_logitf_cr(float %x)
  %c = fcmp true float %y, 0x7FF8000020000000
  ret i1 %c
}

define i1 @sech_true(float %x) {
  %y = call float @as_if_sechf_cr(float %x)
  %c = fcmp true float %y, 1.0
  ret i1 %c
}
