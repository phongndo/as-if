; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-dist -verify-each -S %s | FileCheck %s

declare float @as_if_norm_pdf_f_cr(float) nounwind willreturn readnone
declare float @as_if_log_norm_pdf_f_cr(float) nounwind willreturn readnone
declare float @as_if_cauchy_cdff_cr(float) nounwind willreturn readnone
declare float @as_if_cauchy_pdff_cr(float) nounwind willreturn readnone

; CHECK-LABEL: define i1 @npdf_gt_01(
; CHECK-NOT: call float @as_if_norm_pdf_f_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @npdf_gt_01(float %x) {
  %y = call float @as_if_norm_pdf_f_cr(float %x)
  %c = fcmp ogt float %y, 1.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @npdf_gt_half_false(
; CHECK-NOT: call float @as_if_norm_pdf_f_cr
; CHECK: ret i1 false
define i1 @npdf_gt_half_false(float %x) {
  %y = call float @as_if_norm_pdf_f_cr(float %x)
  %c = fcmp ogt float %y, 5.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @lnpdf_gt_neg2(
; CHECK-NOT: call float @as_if_log_norm_pdf_f_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @lnpdf_gt_neg2(float %x) {
  %y = call float @as_if_log_norm_pdf_f_cr(float %x)
  %c = fcmp ogt float %y, -2.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @ccdf_lt_075(
; CHECK-NOT: call float @as_if_cauchy_cdff_cr
; CHECK: fcmp ole float %asif.input,
define i1 @ccdf_lt_075(float %x) {
  %y = call float @as_if_cauchy_cdff_cr(float %x)
  %c = fcmp olt float %y, 7.500000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @cpdf_gt_01(
; CHECK-NOT: call float @as_if_cauchy_pdff_cr
; CHECK: call float @llvm.fabs.f32(float %asif.input)
; CHECK: fcmp ole float
define i1 @cpdf_gt_01(float %x) {
  %y = call float @as_if_cauchy_pdff_cr(float %x)
  %c = fcmp ogt float %y, 1.000000e-01
  ret i1 %c
}

; CHECK-LABEL: define i1 @ccdf_gt_one_false(
; CHECK-NOT: call float @as_if_cauchy_cdff_cr
; CHECK: ret i1 false
define i1 @ccdf_gt_one_false(float %x) {
  %y = call float @as_if_cauchy_cdff_cr(float %x)
  %c = fcmp ogt float %y, 1.000000e+00
  ret i1 %c
}

; Refusal control 1: fast-math flags on fcmp must be refused
; CHECK-LABEL: define i1 @refuse_fast(
; CHECK: call float @as_if_norm_pdf_f_cr
define i1 @refuse_fast(float %x) {
  %y = call float @as_if_norm_pdf_f_cr(float %x)
  %c = fcmp fast ogt float %y, 1.000000e-01
  ret i1 %c
}

; Refusal control 2: errno-observable call (no readnone) must be refused
declare float @norm_pdf_f(float)
; CHECK-LABEL: define i1 @refuse_errno(
; CHECK: call float @norm_pdf_f
define i1 @refuse_errno(float %x) {
  %y = call float @norm_pdf_f(float %x)
  %c = fcmp ogt float %y, 1.000000e-01
  ret i1 %c
}
