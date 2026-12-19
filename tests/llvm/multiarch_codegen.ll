; Multi-target LLVM 23 codegen verification for As-If passes (as-if-hypot, as-if-cbrt).
; Verifies that IR transformed by build/AsIf.so lowers cleanly via llc to:
;   1. NVIDIA Hopper GPU (nvptx64-nvidia-cuda, sm_90)
;   2. AMD RDNA 3 GPU    (amdgcn-amd-amdhsa, gfx1100)
;   3. ARM64             (aarch64-unknown-linux-gnu)
;   4. RISC-V RV64GCV    (riscv64-unknown-linux-gnu, +d,+v)

declare float @cbrtf(float) #0
declare float @hypotf(float, float) #0

; cbrtf(x) < 2.0f  -->  single exact ordered comparison (zero libm call on every target!)
define i1 @cbrt_lt_two(float %x) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) cbrt_lt_two
; NVPTX-NOT:   cbrtf
; NVPTX:       setp.le.f32 {{%p[0-9]+}}, {{%r[0-9]+}}, 0f40FFFFFE
;
; AMDGCN-LABEL: cbrt_lt_two:
; AMDGCN-NOT:   cbrtf
; AMDGCN:       v_cmp_ge_f32_e32 vcc_lo, 0x40fffffe
;
; AARCH64-LABEL: cbrt_lt_two:
; AARCH64-NOT:   cbrtf
; AARCH64:       fcmp
;
; RISCV-LABEL: cbrt_lt_two:
; RISCV-NOT:   cbrtf
; RISCV:       fle.s
  %c = call float @cbrtf(float %x)
  %r = fcmp olt float %c, 2.000000e+00
  ret i1 %r
}

; hypotf(x, y) < 1.0f  -->  branchless exact binary64 Sterbenz (zero hypotf, zero sqrt!)
define i1 @hypot_lt_one(float %x, float %y) {
; NVPTX-LABEL: .visible .func (.param .b32 func_retval0) hypot_lt_one
; NVPTX-NOT:   hypotf
; NVPTX-NOT:   sqrt
; NVPTX:       cvt.f64.f32
; NVPTX:       mul.rn.f64
; NVPTX:       sub.rn.f64
;
; AMDGCN-LABEL: hypot_lt_one:
; AMDGCN-NOT:   hypotf
; AMDGCN-NOT:   v_sqrt
; AMDGCN:       v_cvt_f64_f32
; AMDGCN:       v_mul_f64
;
; AARCH64-LABEL: hypot_lt_one:
; AARCH64-NOT:   hypotf
; AARCH64-NOT:   fsqrt
; AARCH64:       fcvt
; AARCH64:       fmul
;
; RISCV-LABEL: hypot_lt_one:
; RISCV-NOT:   hypotf
; RISCV-NOT:   fsqrt
; RISCV:       fcvt.d.s
; RISCV:       fmul.d
  %h = call float @hypotf(float %x, float %y)
  %r = fcmp olt float %h, 1.000000e+00
  ret i1 %r
}

attributes #0 = { nounwind readnone willreturn }
