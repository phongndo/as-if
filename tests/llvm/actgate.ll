; FileCheck tests for as-if-actgate (sigmoid, tanh, erf).
; Verifies exact preimage lowering across scalar & fixed-width vectors,
; ordered/unordered predicates, boundary saturation, and strict refusal controls.

declare float @expf(float) #0
declare double @exp(double) #0
declare float @tanhf(float) #0
declare double @tanh(double) #0
declare float @erff(float) #0
declare double @erf(double) #0
declare float @expf_errno(float)
declare <16 x float> @llvm.exp.v16f32(<16 x float>)
declare <8 x float> @llvm.tanh.v8f32(<8 x float>)
declare <vscale x 4 x float> @llvm.tanh.nxv4f32(<vscale x 4 x float>)

; 1. Exact 3-rounding IEEE-754 sigmoid(x) > 0.8f -> ONE fcmp ogt
; CHECK-LABEL: @sigmoidf_gt_08(
; CHECK-NOT:   fneg
; CHECK-NOT:   call float @expf
; CHECK-NOT:   fadd
; CHECK-NOT:   fdiv
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @sigmoidf_gt_08(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp ogt float %s, 0x3FE99999A0000000
  ret i1 %r
}

; Equality has a plateau. Its two endpoint tests must share the input.
; CHECK-LABEL: @sigmoidf_eq_half(
; CHECK-NOT:   call float @expf
; CHECK:       [[WORD:%.*]] = freeze float %x
; CHECK-DAG:   [[LO:%.*]] = fcmp ogt float [[WORD]],
; CHECK-DAG:   [[HI:%.*]] = fcmp ole float [[WORD]],
; CHECK:       [[IN:%.*]] = and i1 [[LO]], [[HI]]
; CHECK-NEXT:  ret i1 [[IN]]
define i1 @sigmoidf_eq_half(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp oeq float %s, 5.000000e-01
  ret i1 %r
}

; 2. Commuted fadd (exp(-x) + 1.0) and fsub -0.0, x: sigmoid(x) < 0.5f -> ONE fcmp ole
; CHECK-LABEL: @sigmoidf_commuted_lt_half(
; CHECK-NOT:   call float @expf
; CHECK:       fcmp ole float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @sigmoidf_commuted_lt_half(float %x) {
  %nx = fsub float -0.000000e+00, %x
  %e = call float @expf(float %nx)
  %d = fadd float %e, 1.000000e+00
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp olt float %s, 5.000000e-01
  ret i1 %r
}

; 3. Exact saturation: sigmoid(x) >= 1.0f holds for x > cut (~16.6355)
; CHECK-LABEL: @sigmoidf_ge_one(
; CHECK-NOT:   call float @expf
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @sigmoidf_ge_one(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp oge float %s, 1.000000e+00
  ret i1 %r
}

; 4. Out-of-range constant folding: sigmoid(x) > 1.0f -> false
; CHECK-LABEL: @sigmoidf_gt_one(
; CHECK-NOT:   call float @expf
; CHECK-NOT:   fcmp
; CHECK:       ret i1 false
define i1 @sigmoidf_gt_one(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp ogt float %s, 1.000000e+00
  ret i1 %r
}

; 5. Binary64 sigmoid(x) <= 0.25 (constant on LHS: 0.25 >= sigmoid(x))
; CHECK-LABEL: @sigmoid_f64_le_025(
; CHECK-NOT:   call double @exp
; CHECK:       fcmp ole double {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @sigmoid_f64_le_025(double %x) {
  %nx = fneg double %x
  %e = call double @exp(double %nx)
  %d = fadd double 1.000000e+00, %e
  %s = fdiv double 1.000000e+00, %d
  %r = fcmp oge double 2.500000e-01, %s
  ret i1 %r
}

; 6. Fixed-width vector <16 x float> sigmoid with @llvm.exp.v16f32
; CHECK-LABEL: @sigmoid_vec16_gt_05(
; CHECK-NOT:   llvm.exp.v16f32
; CHECK:       fcmp ogt <16 x float> {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret <16 x i1>
define <16 x i1> @sigmoid_vec16_gt_05(<16 x float> %x) {
  %nx = fneg <16 x float> %x
  %e = call <16 x float> @llvm.exp.v16f32(<16 x float> %nx)
  %d = fadd <16 x float> splat (float 1.000000e+00), %e
  %s = fdiv <16 x float> splat (float 1.000000e+00), %d
  %r = fcmp ogt <16 x float> %s, splat (float 5.000000e-01)
  ret <16 x i1> %r
}

; 7. tanhf(x) > 0.5f -> ONE fcmp ogt
; CHECK-LABEL: @tanhf_gt_half(
; CHECK-NOT:   call float @tanhf
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @tanhf_gt_half(float %x) {
  %t = call float @tanhf(float %x)
  %r = fcmp ogt float %t, 5.000000e-01
  ret i1 %r
}

; 8. Binary64 tanh(x) <= -0.25 -> ONE fcmp ole
; CHECK-LABEL: @tanh_f64_le_neg025(
; CHECK-NOT:   call double @tanh
; CHECK:       fcmp ole double {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @tanh_f64_le_neg025(double %x) {
  %t = call double @tanh(double %x)
  %r = fcmp ole double %t, -2.500000e-01
  ret i1 %r
}

; 9. Fixed-width vector <8 x float> @llvm.tanh.v8f32
; CHECK-LABEL: @tanh_vec8_lt_08(
; CHECK-NOT:   llvm.tanh.v8f32
; CHECK:       fcmp ole <8 x float> {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret <8 x i1>
define <8 x i1> @tanh_vec8_lt_08(<8 x float> %x) {
  %t = call <8 x float> @llvm.tanh.v8f32(<8 x float> %x)
  %r = fcmp olt <8 x float> %t, splat (float 0x3FE99999A0000000)
  ret <8 x i1> %r
}

; 10. erff(x) > 0.5f and erf(x) >= 0.9 -> ONE fcmp ogt
; CHECK-LABEL: @erff_gt_half(
; CHECK-NOT:   call float @erff
; CHECK:       fcmp ogt float {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @erff_gt_half(float %x) {
  %e = call float @erff(float %x)
  %r = fcmp ogt float %e, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @erf_f64_ge_09(
; CHECK-NOT:   call double @erf
; CHECK:       fcmp ogt double {{%asif\.x|%x}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @erf_f64_ge_09(double %x) {
  %e = call double @erf(double %x)
  %r = fcmp oge double %e, 9.000000e-01
  ret i1 %r
}

; 11. Unordered predicate preserves NaN -> true: ugt(tanhf(x), 0.5) = !(x <= cut)
; CHECK-LABEL: @tanhf_ugt_half(
; CHECK-NOT:   call float @tanhf
; CHECK:       fcmp ole float {{%asif\.x|%x}},
; CHECK:       xor i1
; CHECK:       ret i1
define i1 @tanhf_ugt_half(float %x) {
  %t = call float @tanhf(float %x)
  %r = fcmp ugt float %t, 5.000000e-01
  ret i1 %r
}

; 12. Antitone 2-class softmax / 2-expert MoE router: 1 / (1 + exp(b - a)) > 0.8 -> fcmp olt (b - a), -cut
; CHECK-LABEL: @moe2_router_gt_08(
; CHECK-NOT:   call float @expf
; CHECK-NOT:   fdiv
; CHECK:       %diff = fsub float %b, %a
; CHECK:       fcmp olt float {{%asif\.x|%diff}},
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @moe2_router_gt_08(float %a, float %b) {
  %diff = fsub float %b, %a
  %e = call float @expf(float %diff)
  %d = fadd float 1.000000e+00, %e
  %p = fdiv float 1.000000e+00, %d
  %r = fcmp ogt float %p, 0x3FE99999A0000000
  ret i1 %r
}

; 13. Fixed-width vector <8 x float> 2-class softmax gate: 1 / (1 + exp(z)) <= 0.25 -> fcmp oge z, -cut
; CHECK-LABEL: @invsig_vec8_le_025(
; CHECK-NOT:   llvm.exp.v8f32
; CHECK-NOT:   fdiv
; CHECK:       fcmp oge <8 x float> {{%asif\.x|%z}},
; CHECK-NOT:   fcmp
; CHECK:       ret <8 x i1>
define <8 x i1> @invsig_vec8_le_025(<8 x float> %z) {
  %e = call <8 x float> @llvm.exp.v8f32(<8 x float> %z)
  %d = fadd <8 x float> splat (float 1.000000e+00), %e
  %p = fdiv <8 x float> splat (float 1.000000e+00), %d
  %r = fcmp ole <8 x float> %p, splat (float 2.500000e-01)
  ret <8 x i1> %r
}

; --- Refusal controls ---

; CHECK-LABEL: @refuse_fastmath(
; CHECK:       call float @tanhf
define i1 @refuse_fastmath(float %x) {
  %t = call float @tanhf(float %x)
  %r = fcmp fast ogt float %t, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @refuse_nobuiltin(
; CHECK:       call float @tanhf
define i1 @refuse_nobuiltin(float %x) {
  %t = call float @tanhf(float %x) nobuiltin
  %r = fcmp ogt float %t, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @refuse_multiuse_sigmoid(
; CHECK:       call float @expf
define float @refuse_multiuse_sigmoid(float %x, ptr %out) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float 1.000000e+00, %d
  %r = fcmp ogt float %s, 5.000000e-01
  store i1 %r, ptr %out
  ret float %d
}

; CHECK-LABEL: @refuse_strictfp(
; CHECK:       call float @erff
define i1 @refuse_strictfp(float %x) strictfp {
  %e = call float @erff(float %x) strictfp
  %r = fcmp ogt float %e, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @refuse_daz(
; CHECK:       call float @erff
define i1 @refuse_daz(float %x) denormal_fpenv(ieee, float: preservesign) {
  %e = call float @erff(float %x)
  %r = fcmp ogt float %e, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @refuse_scalable(
; CHECK:       llvm.tanh.nxv4f32
define <vscale x 4 x i1> @refuse_scalable(<vscale x 4 x float> %x) {
  %t = call <vscale x 4 x float> @llvm.tanh.nxv4f32(<vscale x 4 x float> %x)
  %r = fcmp ogt <vscale x 4 x float> %t, splat (float 5.000000e-01)
  ret <vscale x 4 x i1> %r
}

; CHECK-LABEL: @refuse_dynamic_threshold(
; CHECK:       call float @tanhf
define i1 @refuse_dynamic_threshold(float %x, float %c) {
  %t = call float @tanhf(float %x)
  %r = fcmp ogt float %t, %c
  ret i1 %r
}

; ---- Exact 3-rounding IEEE-754 SiLU upper-tail gate lowering (c > 0) ----

; CHECK-LABEL: @siluf_gt_half(
; CHECK-NOT:   call float @expf
; CHECK-NOT:   fdiv
; CHECK:       fcmp ogt float %x,
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @siluf_gt_half(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float %x, %d
  %r = fcmp ogt float %s, 5.000000e-01
  ret i1 %r
}

; CHECK-LABEL: @silu_f64_ge_one(
; CHECK-NOT:   call double @exp
; CHECK-NOT:   fdiv
; CHECK:       fcmp ogt double %x,
; CHECK-NOT:   fcmp
; CHECK:       ret i1
define i1 @silu_f64_ge_one(double %x) {
  %nx = fneg double %x
  %e = call double @exp(double %nx)
  %d = fadd double %e, 1.000000e+00
  %s = fdiv double %x, %d
  %r = fcmp oge double %s, 1.000000e+00
  ret i1 %r
}

; CHECK-LABEL: @silu_vec16_ule_2(
; CHECK-NOT:   llvm.exp.v16f32
; CHECK-NOT:   fdiv
; CHECK:       fcmp ule <16 x float> %x,
; CHECK-NOT:   fcmp
; CHECK:       ret <16 x i1>
define <16 x i1> @silu_vec16_ule_2(<16 x float> %x) {
  %nx = fneg <16 x float> %x
  %e = call <16 x float> @llvm.exp.v16f32(<16 x float> %nx)
  %d = fadd <16 x float> splat (float 1.000000e+00), %e
  %s = fdiv <16 x float> %x, %d
  %r = fcmp ule <16 x float> %s, splat (float 2.000000e+00)
  ret <16 x i1> %r
}

; Refusal control: ordered olt must be refused because SiLU(-Inf) = NaN
; CHECK-LABEL: @refuse_siluf_olt(
; CHECK:       call float @expf
; CHECK:       fdiv float %x
define i1 @refuse_siluf_olt(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float %x, %d
  %r = fcmp olt float %s, 5.000000e-01
  ret i1 %r
}

; Refusal control: non-positive threshold c <= 0 must be refused (non-monotone)
; CHECK-LABEL: @refuse_siluf_nonpos_thresh(
; CHECK:       call float @expf
; CHECK:       fdiv float %x
define i1 @refuse_siluf_nonpos_thresh(float %x) {
  %nx = fneg float %x
  %e = call float @expf(float %nx)
  %d = fadd float 1.000000e+00, %e
  %s = fdiv float %x, %d
  %r = fcmp ogt float %s, -0.100000e+00
  ret i1 %r
}

attributes #0 = { nounwind readnone willreturn }
