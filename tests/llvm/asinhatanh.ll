; RUN: opt -load-pass-plugin=build/AsIf.so -as-if-assume-math-contract -passes=as-if-asinh-atanh -verify-each -S %s | FileCheck %s

declare float @asinhf(float) #0
declare float @atanhf(float) #0
declare float @as_if_asinhf_cr(float) #0
declare float @as_if_atanhf_cr(float) #0
declare float @atanhf_errno(float)

; 1. asinhf(x) < 2.0 -> single fcmp ole without calling asinhf
; CHECK-LABEL: define i1 @asinh_lt_two(float %x)
; CHECK-NOT: call float @asinhf
; CHECK: fcmp ole float
; CHECK: ret i1
define i1 @asinh_lt_two(float %x) {
  %a = call float @asinhf(float %x)
  %c = fcmp olt float %a, 2.000000e+00
  ret i1 %c
}

; 2. asinhf(x) == +Inf -> single fcmp oeq %x, +Inf (no finite overflow!)
; CHECK-LABEL: define i1 @asinh_eq_inf(float %x)
; CHECK-NOT: call float @asinhf
; CHECK: fcmp oeq float %asif.input, +inf
; CHECK: ret i1
define i1 @asinh_eq_inf(float %x) {
  %a = call float @asinhf(float %x)
  %c = fcmp oeq float %a, 0x7FF0000000000000
  ret i1 %c
}

; 3. Surjective PoleDomainMonotone: atanhf(x) == +Inf -> single fcmp oeq %x, 1.0!
; CHECK-LABEL: define i1 @atanh_eq_pos_inf(float %x)
; CHECK-NOT: call float @atanhf
; CHECK: fcmp oeq float %asif.input, 1.000000e+00
; CHECK: ret i1
define i1 @atanh_eq_pos_inf(float %x) {
  %a = call float @atanhf(float %x)
  %c = fcmp oeq float %a, 0x7FF0000000000000
  ret i1 %c
}

; 4. Surjective PoleDomainMonotone: atanhf(x) == -Inf -> single fcmp oeq %x, -1.0!
; CHECK-LABEL: define i1 @atanh_eq_neg_inf(float %x)
; CHECK-NOT: call float @atanhf
; CHECK: fcmp oeq float %asif.input, -1.000000e+00
; CHECK: ret i1
define i1 @atanh_eq_neg_inf(float %x) {
  %a = call float @atanhf(float %x)
  %c = fcmp oeq float %a, 0xFFF0000000000000
  ret i1 %c
}

; 5. PoleDomainMonotone: atanhf(x) < +Inf -> closed interval [-1.0, prev(1.0)] (excludes +1.0 and |x|>1!)
; CHECK-LABEL: define i1 @atanh_lt_pos_inf(float %x)
; CHECK-NOT: call float @atanhf
; CHECK: fcmp oge float %asif.input, -1.000000e+00
; CHECK: fcmp ole float %asif.input,
; CHECK: and i1
; CHECK: ret i1
define i1 @atanh_lt_pos_inf(float %x) {
  %a = call float @atanhf(float %x)
  %c = fcmp olt float %a, 0x7FF0000000000000
  ret i1 %c
}

; 6. Unordered predicate: atanhf(x) ugt 1.0 -> negated closed interval [-1.0, cut]!
; CHECK-LABEL: define i1 @atanh_ugt_one(float %x)
; CHECK-NOT: call float @atanhf
; CHECK: fcmp oge float %asif.input, -1.000000e+00
; CHECK: fcmp ole float %asif.input,
; CHECK: and i1
; CHECK: xor i1
; CHECK: ret i1
define i1 @atanh_ugt_one(float %x) {
  %a = call float @atanhf(float %x)
  %c = fcmp ugt float %a, 1.000000e+00
  ret i1 %c
}

; 7. Refusal controls: fast-math, dynamic threshold, errno, NaN threshold
; CHECK-LABEL: define i1 @refuse_fast(float %x)
; CHECK: call float @atanhf
; CHECK: fcmp fast olt
define i1 @refuse_fast(float %x) {
  %a = call float @atanhf(float %x)
  %c = fcmp fast olt float %a, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_dynamic(float %x, float %y)
; CHECK: call float @asinhf
; CHECK: fcmp ogt
define i1 @refuse_dynamic(float %x, float %y) {
  %a = call float @asinhf(float %x)
  %c = fcmp ogt float %a, %y
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_errno(float %x)
; CHECK: call float @atanhf_errno
define i1 @refuse_errno(float %x) {
  %a = call float @atanhf_errno(float %x)
  %c = fcmp olt float %a, 1.000000e+00
  ret i1 %c
}

; CHECK-LABEL: define i1 @refuse_nan_const(float %x)
; CHECK: call float @atanhf
; CHECK: fcmp olt float %a, +qnan
define i1 @refuse_nan_const(float %x) {
  %a = call float @atanhf(float %x)
  %c = fcmp olt float %a, 0x7FF8000000000000
  ret i1 %c
}

attributes #0 = { nounwind willreturn memory(none) }
