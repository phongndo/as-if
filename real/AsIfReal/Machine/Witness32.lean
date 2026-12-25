import AsIfReal.Machine.Functions32

/-!
The hypotheses of the final binary32 theorems can be met: for each function and every argument word
there is a state that satisfies them, so none of these theorems is empty. Each function has a
theorem with its name for each CPU, so that real/Audit.lean and leanchecker see it.
-/

namespace AsIfReal.Machine.Witness32
open AsIf AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIfReal.Machine

/-- For every word `x` there are an environment and a state with `x` in the low half of the register
`r` that satisfy the hypotheses of `Rounded32` for the function `c`. From this state the function
comes back with a result that is right for `x`. -/
def Met (A : Abi) (P : List Chunk) (r : ℕ) (S : Spec32) (c : Call) : Prop :=
  ∀ x : W, ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧ Ready A P E c.frame s ∧
    lo (s.reg r) = x ∧ Reach A.dec E (fun t => Returned A c s t ∧ S.Correct x (lo (t.reg r))) s

/-- `Met` for the x86-64 image, with the float in `xmm0`. -/
def Met86 : Spec32 → Call → Prop := Met X64.abi [X64.text32, X64.rodata32] 16

/-- `Met` for the AArch64 image, with the float in `s0`. -/
def MetArm : Spec32 → Call → Prop := Met A64.abi [A64.text32, A64.rodata32] 32

theorem x86 {S : Spec32} {c : Call} (h : S.X86 c) (args : c.args = [(16, .half)])
    (hc : Call.plain X64.abi c = true) : Met86 S c := by
  intro x
  obtain ⟨E, s, pc, ready, a, -⟩ := X64.exists_state32 c [up x] hc (by rw [args]; rfl)
  rw [args] at a
  have e : lo (s.reg 16) = x := Eq.trans a.1 (Sym.lo_up x)
  exact ⟨E, s, pc, ready, e, e ▸ h E s pc ready⟩

theorem arm64 {S : Spec32} {c : Call} (h : S.Arm64 c) (args : c.args = [(32, .half)])
    (hc : Call.plain A64.abi c = true) : MetArm S c := by
  intro x
  obtain ⟨E, s, pc, ready, a, -⟩ := A64.exists_state32 c [up x] hc (by rw [args]; rfl)
  rw [args] at a
  have e : lo (s.reg 32) = x := Eq.trans a.1 (Sym.lo_up x)
  exact ⟨E, s, pc, ready, e, e ▸ h E s pc ready⟩

/-! ## The functions with one result -/

theorem expf_x86 : Met86 Spec32.expf X86.Calls32.as_if_expf_cr :=
  x86 Machine.expf_x86 rfl (by decide)
theorem exp2f_x86 : Met86 Spec32.exp2f X86.Calls32.as_if_exp2f_cr :=
  x86 Machine.exp2f_x86 rfl (by decide)
theorem exp10f_x86 : Met86 Spec32.exp10f X86.Calls32.as_if_exp10f_cr :=
  x86 Machine.exp10f_x86 rfl (by decide)
theorem expm1f_x86 : Met86 Spec32.expm1f X86.Calls32.as_if_expm1f_cr :=
  x86 Machine.expm1f_x86 rfl (by decide)
theorem exp2m1f_x86 : Met86 Spec32.exp2m1f X86.Calls32.as_if_exp2m1f_cr :=
  x86 Machine.exp2m1f_x86 rfl (by decide)
theorem exp10m1f_x86 : Met86 Spec32.exp10m1f X86.Calls32.as_if_exp10m1f_cr :=
  x86 Machine.exp10m1f_x86 rfl (by decide)
theorem logf_x86 : Met86 Spec32.logf X86.Calls32.as_if_logf_cr :=
  x86 Machine.logf_x86 rfl (by decide)
theorem log2f_x86 : Met86 Spec32.log2f X86.Calls32.as_if_log2f_cr :=
  x86 Machine.log2f_x86 rfl (by decide)
theorem log10f_x86 : Met86 Spec32.log10f X86.Calls32.as_if_log10f_cr :=
  x86 Machine.log10f_x86 rfl (by decide)
theorem log1pf_x86 : Met86 Spec32.log1pf X86.Calls32.as_if_log1pf_cr :=
  x86 Machine.log1pf_x86 rfl (by decide)
theorem log2p1f_x86 : Met86 Spec32.log2p1f X86.Calls32.as_if_log2p1f_cr :=
  x86 Machine.log2p1f_x86 rfl (by decide)
theorem log10p1f_x86 : Met86 Spec32.log10p1f X86.Calls32.as_if_log10p1f_cr :=
  x86 Machine.log10p1f_x86 rfl (by decide)
theorem sinf_x86 : Met86 Spec32.sinf X86.Calls32.as_if_sinf_cr :=
  x86 Machine.sinf_x86 rfl (by decide)
theorem cosf_x86 : Met86 Spec32.cosf X86.Calls32.as_if_cosf_cr :=
  x86 Machine.cosf_x86 rfl (by decide)
theorem tanf_x86 : Met86 Spec32.tanf X86.Calls32.as_if_tanf_cr :=
  x86 Machine.tanf_x86 rfl (by decide)
theorem sinpif_x86 : Met86 Spec32.sinpif X86.Calls32.as_if_sinpif_cr :=
  x86 Machine.sinpif_x86 rfl (by decide)
theorem cospif_x86 : Met86 Spec32.cospif X86.Calls32.as_if_cospif_cr :=
  x86 Machine.cospif_x86 rfl (by decide)
theorem tanpif_x86 : Met86 Spec32.tanpif X86.Calls32.as_if_tanpif_cr :=
  x86 Machine.tanpif_x86 rfl (by decide)
theorem asinf_x86 : Met86 Spec32.asinf X86.Calls32.as_if_asinf_cr :=
  x86 Machine.asinf_x86 rfl (by decide)
theorem acosf_x86 : Met86 Spec32.acosf X86.Calls32.as_if_acosf_cr :=
  x86 Machine.acosf_x86 rfl (by decide)
theorem atanf_x86 : Met86 Spec32.atanf X86.Calls32.as_if_atanf_cr :=
  x86 Machine.atanf_x86 rfl (by decide)
theorem asinpif_x86 : Met86 Spec32.asinpif X86.Calls32.as_if_asinpif_cr :=
  x86 Machine.asinpif_x86 rfl (by decide)
theorem acospif_x86 : Met86 Spec32.acospif X86.Calls32.as_if_acospif_cr :=
  x86 Machine.acospif_x86 rfl (by decide)
theorem atanpif_x86 : Met86 Spec32.atanpif X86.Calls32.as_if_atanpif_cr :=
  x86 Machine.atanpif_x86 rfl (by decide)
theorem sinhf_x86 : Met86 Spec32.sinhf X86.Calls32.as_if_sinhf_cr :=
  x86 Machine.sinhf_x86 rfl (by decide)
theorem coshf_x86 : Met86 Spec32.coshf X86.Calls32.as_if_coshf_cr :=
  x86 Machine.coshf_x86 rfl (by decide)
theorem tanhf_x86 : Met86 Spec32.tanhf X86.Calls32.as_if_tanhf_cr :=
  x86 Machine.tanhf_x86 rfl (by decide)
theorem asinhf_x86 : Met86 Spec32.asinhf X86.Calls32.as_if_asinhf_cr :=
  x86 Machine.asinhf_x86 rfl (by decide)
theorem acoshf_x86 : Met86 Spec32.acoshf X86.Calls32.as_if_acoshf_cr :=
  x86 Machine.acoshf_x86 rfl (by decide)
theorem atanhf_x86 : Met86 Spec32.atanhf X86.Calls32.as_if_atanhf_cr :=
  x86 Machine.atanhf_x86 rfl (by decide)
theorem erfinvf_x86 : Met86 Spec32.erfinvf X86.Calls32.as_if_erfinvf_cr :=
  x86 Machine.erfinvf_x86 rfl (by decide)
theorem cbrtf_x86 : Met86 Spec32.cbrtf X86.Calls32.as_if_cbrtf_cr :=
  x86 Machine.cbrtf_x86 rfl (by decide)
theorem rsqrtf_x86 : Met86 Spec32.rsqrtf X86.Calls32.as_if_rsqrtf_cr :=
  x86 Machine.rsqrtf_x86 rfl (by decide)
theorem rcbrtf_x86 : Met86 Spec32.rcbrtf X86.Calls32.as_if_rcbrtf_cr :=
  x86 Machine.rcbrtf_x86 rfl (by decide)
theorem sigmoidf_x86 : Met86 Spec32.sigmoidf X86.Calls32.as_if_sigmoidf_cr :=
  x86 Machine.sigmoidf_x86 rfl (by decide)
theorem siluf_x86 : Met86 Spec32.siluf X86.Calls32.as_if_siluf_cr :=
  x86 Machine.siluf_x86 rfl (by decide)
theorem geluf_x86 : Met86 Spec32.geluf X86.Calls32.as_if_geluf_cr :=
  x86 Machine.geluf_x86 rfl (by decide)
theorem gelu_tanhf_x86 : Met86 Spec32.gelu_tanhf X86.Calls32.as_if_gelu_tanhf_cr :=
  x86 Machine.gelu_tanhf_x86 rfl (by decide)
theorem softplusf_x86 : Met86 Spec32.softplusf X86.Calls32.as_if_softplusf_cr :=
  x86 Machine.softplusf_x86 rfl (by decide)
theorem logsigmoidf_x86 : Met86 Spec32.logsigmoidf X86.Calls32.as_if_logsigmoidf_cr :=
  x86 Machine.logsigmoidf_x86 rfl (by decide)
theorem mishf_x86 : Met86 Spec32.mishf X86.Calls32.as_if_mishf_cr :=
  x86 Machine.mishf_x86 rfl (by decide)
theorem softsignf_x86 : Met86 Spec32.softsignf X86.Calls32.as_if_softsignf_cr :=
  x86 Machine.softsignf_x86 rfl (by decide)
theorem eluf_x86 : Met86 Spec32.eluf X86.Calls32.as_if_eluf_cr :=
  x86 Machine.eluf_x86 rfl (by decide)
theorem seluf_x86 : Met86 Spec32.seluf X86.Calls32.as_if_seluf_cr :=
  x86 Machine.seluf_x86 rfl (by decide)
theorem erff_x86 : Met86 Spec32.erff X86.Calls32.as_if_erff_cr :=
  x86 Machine.erff_x86 rfl (by decide)
theorem erfcf_x86 : Met86 Spec32.erfcf X86.Calls32.as_if_erfcf_cr :=
  x86 Machine.erfcf_x86 rfl (by decide)
theorem erfcxf_x86 : Met86 Spec32.erfcxf X86.Calls32.as_if_erfcxf_cr :=
  x86 Machine.erfcxf_x86 rfl (by decide)
theorem normcdff_x86 : Met86 Spec32.normcdff X86.Calls32.as_if_normcdff_cr :=
  x86 Machine.normcdff_x86 rfl (by decide)
theorem logndtrf_x86 : Met86 Spec32.logndtrf X86.Calls32.as_if_logndtrf_cr :=
  x86 Machine.logndtrf_x86 rfl (by decide)
theorem logerfcf_x86 : Met86 Spec32.logerfcf X86.Calls32.as_if_logerfcf_cr :=
  x86 Machine.logerfcf_x86 rfl (by decide)
theorem logitf_x86 : Met86 Spec32.logitf X86.Calls32.as_if_logitf_cr :=
  x86 Machine.logitf_x86 rfl (by decide)
theorem normcdfinvf_x86 : Met86 Spec32.normcdfinvf X86.Calls32.as_if_normcdfinvf_cr :=
  x86 Machine.normcdfinvf_x86 rfl (by decide)
theorem cloglogf_x86 : Met86 Spec32.cloglogf X86.Calls32.as_if_cloglogf_cr :=
  x86 Machine.cloglogf_x86 rfl (by decide)
theorem invcloglogf_x86 : Met86 Spec32.invcloglogf X86.Calls32.as_if_invcloglogf_cr :=
  x86 Machine.invcloglogf_x86 rfl (by decide)
theorem erfcinvf_x86 : Met86 Spec32.erfcinvf X86.Calls32.as_if_erfcinvf_cr :=
  x86 Machine.erfcinvf_x86 rfl (by decide)
theorem tgammaf_x86 : Met86 Spec32.tgammaf X86.Calls32.as_if_tgammaf_cr :=
  x86 Machine.tgammaf_x86 rfl (by decide)
theorem lgammaf_x86 : Met86 Spec32.lgammaf X86.Calls32.as_if_lgammaf_cr :=
  x86 Machine.lgammaf_x86 rfl (by decide)
theorem digammaf_x86 : Met86 Spec32.digammaf X86.Calls32.as_if_digammaf_cr :=
  x86 Machine.digammaf_x86 rfl (by decide)
theorem trigammaf_x86 : Met86 Spec32.trigammaf X86.Calls32.as_if_trigammaf_cr :=
  x86 Machine.trigammaf_x86 rfl (by decide)
theorem j0f_x86 : Met86 Spec32.j0f X86.Calls32.as_if_j0f_cr :=
  x86 Machine.j0f_x86 rfl (by decide)
theorem j1f_x86 : Met86 Spec32.j1f X86.Calls32.as_if_j1f_cr :=
  x86 Machine.j1f_x86 rfl (by decide)
theorem y0f_x86 : Met86 Spec32.y0f X86.Calls32.as_if_y0f_cr :=
  x86 Machine.y0f_x86 rfl (by decide)
theorem y1f_x86 : Met86 Spec32.y1f X86.Calls32.as_if_y1f_cr :=
  x86 Machine.y1f_x86 rfl (by decide)
theorem i0f_x86 : Met86 Spec32.i0f X86.Calls32.as_if_i0f_cr :=
  x86 Machine.i0f_x86 rfl (by decide)
theorem i1f_x86 : Met86 Spec32.i1f X86.Calls32.as_if_i1f_cr :=
  x86 Machine.i1f_x86 rfl (by decide)
theorem i0ef_x86 : Met86 Spec32.i0ef X86.Calls32.as_if_i0ef_cr :=
  x86 Machine.i0ef_x86 rfl (by decide)
theorem i1ef_x86 : Met86 Spec32.i1ef X86.Calls32.as_if_i1ef_cr :=
  x86 Machine.i1ef_x86 rfl (by decide)
theorem k0f_x86 : Met86 Spec32.k0f X86.Calls32.as_if_k0f_cr :=
  x86 Machine.k0f_x86 rfl (by decide)
theorem k1f_x86 : Met86 Spec32.k1f X86.Calls32.as_if_k1f_cr :=
  x86 Machine.k1f_x86 rfl (by decide)
theorem k0ef_x86 : Met86 Spec32.k0ef X86.Calls32.as_if_k0ef_cr :=
  x86 Machine.k0ef_x86 rfl (by decide)
theorem k1ef_x86 : Met86 Spec32.k1ef X86.Calls32.as_if_k1ef_cr :=
  x86 Machine.k1ef_x86 rfl (by decide)
theorem e1f_x86 : Met86 Spec32.e1f X86.Calls32.as_if_e1f_cr :=
  x86 Machine.e1f_x86 rfl (by decide)
theorem e1ef_x86 : Met86 Spec32.e1ef X86.Calls32.as_if_e1ef_cr :=
  x86 Machine.e1ef_x86 rfl (by decide)
theorem log1mexpf_x86 : Met86 Spec32.log1mexpf X86.Calls32.as_if_log1mexpf_cr :=
  x86 Machine.log1mexpf_x86 rfl (by decide)
theorem invsoftplusf_x86 : Met86 Spec32.invsoftplusf X86.Calls32.as_if_invsoftplusf_cr :=
  x86 Machine.invsoftplusf_x86 rfl (by decide)
theorem lambert_w0f_x86 : Met86 Spec32.lambert_w0f X86.Calls32.as_if_lambert_w0f_cr :=
  x86 Machine.lambert_w0f_x86 rfl (by decide)
theorem dawsnf_x86 : Met86 Spec32.dawsnf X86.Calls32.as_if_dawsnf_cr :=
  x86 Machine.dawsnf_x86 rfl (by decide)
theorem sincf_x86 : Met86 Spec32.sincf X86.Calls32.as_if_sincf_cr :=
  x86 Machine.sincf_x86 rfl (by decide)
theorem exprelf_x86 : Met86 Spec32.exprelf X86.Calls32.as_if_exprelf_cr :=
  x86 Machine.exprelf_x86 rfl (by decide)
theorem log1p_div_xf_x86 : Met86 Spec32.log1p_div_xf X86.Calls32.as_if_log1p_div_xf_cr :=
  x86 Machine.log1p_div_xf_x86 rfl (by decide)
theorem tanh_over_xf_x86 : Met86 Spec32.tanh_over_xf X86.Calls32.as_if_tanh_over_xf_cr :=
  x86 Machine.tanh_over_xf_x86 rfl (by decide)
theorem atan_over_xf_x86 : Met86 Spec32.atan_over_xf X86.Calls32.as_if_atan_over_xf_cr :=
  x86 Machine.atan_over_xf_x86 rfl (by decide)
theorem sinh_over_xf_x86 : Met86 Spec32.sinh_over_xf X86.Calls32.as_if_sinh_over_xf_cr :=
  x86 Machine.sinh_over_xf_x86 rfl (by decide)
theorem sigmoid_derivf_x86 : Met86 Spec32.sigmoid_derivf X86.Calls32.as_if_sigmoid_derivf_cr :=
  x86 Machine.sigmoid_derivf_x86 rfl (by decide)
theorem tanh_derivf_x86 : Met86 Spec32.tanh_derivf X86.Calls32.as_if_tanh_derivf_cr :=
  x86 Machine.tanh_derivf_x86 rfl (by decide)
theorem coshm1f_x86 : Met86 Spec32.coshm1f X86.Calls32.as_if_coshm1f_cr :=
  x86 Machine.coshm1f_x86 rfl (by decide)
theorem logcoshf_x86 : Met86 Spec32.logcoshf X86.Calls32.as_if_logcoshf_cr :=
  x86 Machine.logcoshf_x86 rfl (by decide)
theorem sechf_x86 : Met86 Spec32.sechf X86.Calls32.as_if_sechf_cr :=
  x86 Machine.sechf_x86 rfl (by decide)
theorem exp_neg_sqf_x86 : Met86 Spec32.exp_neg_sqf X86.Calls32.as_if_exp_neg_sqf_cr :=
  x86 Machine.exp_neg_sqf_x86 rfl (by decide)
theorem rsqrt1pf_x86 : Met86 Spec32.rsqrt1pf X86.Calls32.as_if_rsqrt1pf_cr :=
  x86 Machine.rsqrt1pf_x86 rfl (by decide)
theorem sqrt1pm1f_x86 : Met86 Spec32.sqrt1pm1f X86.Calls32.as_if_sqrt1pm1f_cr :=
  x86 Machine.sqrt1pm1f_x86 rfl (by decide)
theorem hypot1f_x86 : Met86 Spec32.hypot1f X86.Calls32.as_if_hypot1f_cr :=
  x86 Machine.hypot1f_x86 rfl (by decide)
theorem lorentz_gammaf_x86 : Met86 Spec32.lorentz_gammaf X86.Calls32.as_if_lorentz_gammaf_cr :=
  x86 Machine.lorentz_gammaf_x86 rfl (by decide)
theorem norm_pdf_f_x86 : Met86 Spec32.norm_pdf_f X86.Calls32.as_if_norm_pdf_f_cr :=
  x86 Machine.norm_pdf_f_x86 rfl (by decide)
theorem log_norm_pdf_f_x86 : Met86 Spec32.log_norm_pdf_f X86.Calls32.as_if_log_norm_pdf_f_cr :=
  x86 Machine.log_norm_pdf_f_x86 rfl (by decide)
theorem cauchy_pdff_x86 : Met86 Spec32.cauchy_pdff X86.Calls32.as_if_cauchy_pdff_cr :=
  x86 Machine.cauchy_pdff_x86 rfl (by decide)
theorem cauchy_cdff_x86 : Met86 Spec32.cauchy_cdff X86.Calls32.as_if_cauchy_cdff_cr :=
  x86 Machine.cauchy_cdff_x86 rfl (by decide)
theorem log_cauchy_pdff_x86 : Met86 Spec32.log_cauchy_pdff X86.Calls32.as_if_log_cauchy_pdff_cr :=
  x86 Machine.log_cauchy_pdff_x86 rfl (by decide)
theorem laplace_cdff_x86 : Met86 Spec32.laplace_cdff X86.Calls32.as_if_laplace_cdff_cr :=
  x86 Machine.laplace_cdff_x86 rfl (by decide)
theorem gumbel_cdff_x86 : Met86 Spec32.gumbel_cdff X86.Calls32.as_if_gumbel_cdff_cr :=
  x86 Machine.gumbel_cdff_x86 rfl (by decide)
theorem expf_arm64 : MetArm Spec32.expf AArch64.Calls32.as_if_expf_cr :=
  arm64 Machine.expf_arm64 rfl (by decide)
theorem exp2f_arm64 : MetArm Spec32.exp2f AArch64.Calls32.as_if_exp2f_cr :=
  arm64 Machine.exp2f_arm64 rfl (by decide)
theorem exp10f_arm64 : MetArm Spec32.exp10f AArch64.Calls32.as_if_exp10f_cr :=
  arm64 Machine.exp10f_arm64 rfl (by decide)
theorem expm1f_arm64 : MetArm Spec32.expm1f AArch64.Calls32.as_if_expm1f_cr :=
  arm64 Machine.expm1f_arm64 rfl (by decide)
theorem exp2m1f_arm64 : MetArm Spec32.exp2m1f AArch64.Calls32.as_if_exp2m1f_cr :=
  arm64 Machine.exp2m1f_arm64 rfl (by decide)
theorem exp10m1f_arm64 : MetArm Spec32.exp10m1f AArch64.Calls32.as_if_exp10m1f_cr :=
  arm64 Machine.exp10m1f_arm64 rfl (by decide)
theorem logf_arm64 : MetArm Spec32.logf AArch64.Calls32.as_if_logf_cr :=
  arm64 Machine.logf_arm64 rfl (by decide)
theorem log2f_arm64 : MetArm Spec32.log2f AArch64.Calls32.as_if_log2f_cr :=
  arm64 Machine.log2f_arm64 rfl (by decide)
theorem log10f_arm64 : MetArm Spec32.log10f AArch64.Calls32.as_if_log10f_cr :=
  arm64 Machine.log10f_arm64 rfl (by decide)
theorem log1pf_arm64 : MetArm Spec32.log1pf AArch64.Calls32.as_if_log1pf_cr :=
  arm64 Machine.log1pf_arm64 rfl (by decide)
theorem log2p1f_arm64 : MetArm Spec32.log2p1f AArch64.Calls32.as_if_log2p1f_cr :=
  arm64 Machine.log2p1f_arm64 rfl (by decide)
theorem log10p1f_arm64 : MetArm Spec32.log10p1f AArch64.Calls32.as_if_log10p1f_cr :=
  arm64 Machine.log10p1f_arm64 rfl (by decide)
theorem sinf_arm64 : MetArm Spec32.sinf AArch64.Calls32.as_if_sinf_cr :=
  arm64 Machine.sinf_arm64 rfl (by decide)
theorem cosf_arm64 : MetArm Spec32.cosf AArch64.Calls32.as_if_cosf_cr :=
  arm64 Machine.cosf_arm64 rfl (by decide)
theorem tanf_arm64 : MetArm Spec32.tanf AArch64.Calls32.as_if_tanf_cr :=
  arm64 Machine.tanf_arm64 rfl (by decide)
theorem sinpif_arm64 : MetArm Spec32.sinpif AArch64.Calls32.as_if_sinpif_cr :=
  arm64 Machine.sinpif_arm64 rfl (by decide)
theorem cospif_arm64 : MetArm Spec32.cospif AArch64.Calls32.as_if_cospif_cr :=
  arm64 Machine.cospif_arm64 rfl (by decide)
theorem tanpif_arm64 : MetArm Spec32.tanpif AArch64.Calls32.as_if_tanpif_cr :=
  arm64 Machine.tanpif_arm64 rfl (by decide)
theorem asinf_arm64 : MetArm Spec32.asinf AArch64.Calls32.as_if_asinf_cr :=
  arm64 Machine.asinf_arm64 rfl (by decide)
theorem acosf_arm64 : MetArm Spec32.acosf AArch64.Calls32.as_if_acosf_cr :=
  arm64 Machine.acosf_arm64 rfl (by decide)
theorem atanf_arm64 : MetArm Spec32.atanf AArch64.Calls32.as_if_atanf_cr :=
  arm64 Machine.atanf_arm64 rfl (by decide)
theorem asinpif_arm64 : MetArm Spec32.asinpif AArch64.Calls32.as_if_asinpif_cr :=
  arm64 Machine.asinpif_arm64 rfl (by decide)
theorem acospif_arm64 : MetArm Spec32.acospif AArch64.Calls32.as_if_acospif_cr :=
  arm64 Machine.acospif_arm64 rfl (by decide)
theorem atanpif_arm64 : MetArm Spec32.atanpif AArch64.Calls32.as_if_atanpif_cr :=
  arm64 Machine.atanpif_arm64 rfl (by decide)
theorem sinhf_arm64 : MetArm Spec32.sinhf AArch64.Calls32.as_if_sinhf_cr :=
  arm64 Machine.sinhf_arm64 rfl (by decide)
theorem coshf_arm64 : MetArm Spec32.coshf AArch64.Calls32.as_if_coshf_cr :=
  arm64 Machine.coshf_arm64 rfl (by decide)
theorem tanhf_arm64 : MetArm Spec32.tanhf AArch64.Calls32.as_if_tanhf_cr :=
  arm64 Machine.tanhf_arm64 rfl (by decide)
theorem asinhf_arm64 : MetArm Spec32.asinhf AArch64.Calls32.as_if_asinhf_cr :=
  arm64 Machine.asinhf_arm64 rfl (by decide)
theorem acoshf_arm64 : MetArm Spec32.acoshf AArch64.Calls32.as_if_acoshf_cr :=
  arm64 Machine.acoshf_arm64 rfl (by decide)
theorem atanhf_arm64 : MetArm Spec32.atanhf AArch64.Calls32.as_if_atanhf_cr :=
  arm64 Machine.atanhf_arm64 rfl (by decide)
theorem erfinvf_arm64 : MetArm Spec32.erfinvf AArch64.Calls32.as_if_erfinvf_cr :=
  arm64 Machine.erfinvf_arm64 rfl (by decide)
theorem cbrtf_arm64 : MetArm Spec32.cbrtf AArch64.Calls32.as_if_cbrtf_cr :=
  arm64 Machine.cbrtf_arm64 rfl (by decide)
theorem rsqrtf_arm64 : MetArm Spec32.rsqrtf AArch64.Calls32.as_if_rsqrtf_cr :=
  arm64 Machine.rsqrtf_arm64 rfl (by decide)
theorem rcbrtf_arm64 : MetArm Spec32.rcbrtf AArch64.Calls32.as_if_rcbrtf_cr :=
  arm64 Machine.rcbrtf_arm64 rfl (by decide)
theorem sigmoidf_arm64 : MetArm Spec32.sigmoidf AArch64.Calls32.as_if_sigmoidf_cr :=
  arm64 Machine.sigmoidf_arm64 rfl (by decide)
theorem siluf_arm64 : MetArm Spec32.siluf AArch64.Calls32.as_if_siluf_cr :=
  arm64 Machine.siluf_arm64 rfl (by decide)
theorem geluf_arm64 : MetArm Spec32.geluf AArch64.Calls32.as_if_geluf_cr :=
  arm64 Machine.geluf_arm64 rfl (by decide)
theorem gelu_tanhf_arm64 : MetArm Spec32.gelu_tanhf AArch64.Calls32.as_if_gelu_tanhf_cr :=
  arm64 Machine.gelu_tanhf_arm64 rfl (by decide)
theorem softplusf_arm64 : MetArm Spec32.softplusf AArch64.Calls32.as_if_softplusf_cr :=
  arm64 Machine.softplusf_arm64 rfl (by decide)
theorem logsigmoidf_arm64 : MetArm Spec32.logsigmoidf AArch64.Calls32.as_if_logsigmoidf_cr :=
  arm64 Machine.logsigmoidf_arm64 rfl (by decide)
theorem mishf_arm64 : MetArm Spec32.mishf AArch64.Calls32.as_if_mishf_cr :=
  arm64 Machine.mishf_arm64 rfl (by decide)
theorem softsignf_arm64 : MetArm Spec32.softsignf AArch64.Calls32.as_if_softsignf_cr :=
  arm64 Machine.softsignf_arm64 rfl (by decide)
theorem eluf_arm64 : MetArm Spec32.eluf AArch64.Calls32.as_if_eluf_cr :=
  arm64 Machine.eluf_arm64 rfl (by decide)
theorem seluf_arm64 : MetArm Spec32.seluf AArch64.Calls32.as_if_seluf_cr :=
  arm64 Machine.seluf_arm64 rfl (by decide)
theorem erff_arm64 : MetArm Spec32.erff AArch64.Calls32.as_if_erff_cr :=
  arm64 Machine.erff_arm64 rfl (by decide)
theorem erfcf_arm64 : MetArm Spec32.erfcf AArch64.Calls32.as_if_erfcf_cr :=
  arm64 Machine.erfcf_arm64 rfl (by decide)
theorem erfcxf_arm64 : MetArm Spec32.erfcxf AArch64.Calls32.as_if_erfcxf_cr :=
  arm64 Machine.erfcxf_arm64 rfl (by decide)
theorem normcdff_arm64 : MetArm Spec32.normcdff AArch64.Calls32.as_if_normcdff_cr :=
  arm64 Machine.normcdff_arm64 rfl (by decide)
theorem logndtrf_arm64 : MetArm Spec32.logndtrf AArch64.Calls32.as_if_logndtrf_cr :=
  arm64 Machine.logndtrf_arm64 rfl (by decide)
theorem logerfcf_arm64 : MetArm Spec32.logerfcf AArch64.Calls32.as_if_logerfcf_cr :=
  arm64 Machine.logerfcf_arm64 rfl (by decide)
theorem logitf_arm64 : MetArm Spec32.logitf AArch64.Calls32.as_if_logitf_cr :=
  arm64 Machine.logitf_arm64 rfl (by decide)
theorem normcdfinvf_arm64 : MetArm Spec32.normcdfinvf AArch64.Calls32.as_if_normcdfinvf_cr :=
  arm64 Machine.normcdfinvf_arm64 rfl (by decide)
theorem cloglogf_arm64 : MetArm Spec32.cloglogf AArch64.Calls32.as_if_cloglogf_cr :=
  arm64 Machine.cloglogf_arm64 rfl (by decide)
theorem invcloglogf_arm64 : MetArm Spec32.invcloglogf AArch64.Calls32.as_if_invcloglogf_cr :=
  arm64 Machine.invcloglogf_arm64 rfl (by decide)
theorem erfcinvf_arm64 : MetArm Spec32.erfcinvf AArch64.Calls32.as_if_erfcinvf_cr :=
  arm64 Machine.erfcinvf_arm64 rfl (by decide)
theorem tgammaf_arm64 : MetArm Spec32.tgammaf AArch64.Calls32.as_if_tgammaf_cr :=
  arm64 Machine.tgammaf_arm64 rfl (by decide)
theorem lgammaf_arm64 : MetArm Spec32.lgammaf AArch64.Calls32.as_if_lgammaf_cr :=
  arm64 Machine.lgammaf_arm64 rfl (by decide)
theorem digammaf_arm64 : MetArm Spec32.digammaf AArch64.Calls32.as_if_digammaf_cr :=
  arm64 Machine.digammaf_arm64 rfl (by decide)
theorem trigammaf_arm64 : MetArm Spec32.trigammaf AArch64.Calls32.as_if_trigammaf_cr :=
  arm64 Machine.trigammaf_arm64 rfl (by decide)
theorem j0f_arm64 : MetArm Spec32.j0f AArch64.Calls32.as_if_j0f_cr :=
  arm64 Machine.j0f_arm64 rfl (by decide)
theorem j1f_arm64 : MetArm Spec32.j1f AArch64.Calls32.as_if_j1f_cr :=
  arm64 Machine.j1f_arm64 rfl (by decide)
theorem y0f_arm64 : MetArm Spec32.y0f AArch64.Calls32.as_if_y0f_cr :=
  arm64 Machine.y0f_arm64 rfl (by decide)
theorem y1f_arm64 : MetArm Spec32.y1f AArch64.Calls32.as_if_y1f_cr :=
  arm64 Machine.y1f_arm64 rfl (by decide)
theorem i0f_arm64 : MetArm Spec32.i0f AArch64.Calls32.as_if_i0f_cr :=
  arm64 Machine.i0f_arm64 rfl (by decide)
theorem i1f_arm64 : MetArm Spec32.i1f AArch64.Calls32.as_if_i1f_cr :=
  arm64 Machine.i1f_arm64 rfl (by decide)
theorem i0ef_arm64 : MetArm Spec32.i0ef AArch64.Calls32.as_if_i0ef_cr :=
  arm64 Machine.i0ef_arm64 rfl (by decide)
theorem i1ef_arm64 : MetArm Spec32.i1ef AArch64.Calls32.as_if_i1ef_cr :=
  arm64 Machine.i1ef_arm64 rfl (by decide)
theorem k0f_arm64 : MetArm Spec32.k0f AArch64.Calls32.as_if_k0f_cr :=
  arm64 Machine.k0f_arm64 rfl (by decide)
theorem k1f_arm64 : MetArm Spec32.k1f AArch64.Calls32.as_if_k1f_cr :=
  arm64 Machine.k1f_arm64 rfl (by decide)
theorem k0ef_arm64 : MetArm Spec32.k0ef AArch64.Calls32.as_if_k0ef_cr :=
  arm64 Machine.k0ef_arm64 rfl (by decide)
theorem k1ef_arm64 : MetArm Spec32.k1ef AArch64.Calls32.as_if_k1ef_cr :=
  arm64 Machine.k1ef_arm64 rfl (by decide)
theorem e1f_arm64 : MetArm Spec32.e1f AArch64.Calls32.as_if_e1f_cr :=
  arm64 Machine.e1f_arm64 rfl (by decide)
theorem e1ef_arm64 : MetArm Spec32.e1ef AArch64.Calls32.as_if_e1ef_cr :=
  arm64 Machine.e1ef_arm64 rfl (by decide)
theorem log1mexpf_arm64 : MetArm Spec32.log1mexpf AArch64.Calls32.as_if_log1mexpf_cr :=
  arm64 Machine.log1mexpf_arm64 rfl (by decide)
theorem invsoftplusf_arm64 : MetArm Spec32.invsoftplusf AArch64.Calls32.as_if_invsoftplusf_cr :=
  arm64 Machine.invsoftplusf_arm64 rfl (by decide)
theorem lambert_w0f_arm64 : MetArm Spec32.lambert_w0f AArch64.Calls32.as_if_lambert_w0f_cr :=
  arm64 Machine.lambert_w0f_arm64 rfl (by decide)
theorem dawsnf_arm64 : MetArm Spec32.dawsnf AArch64.Calls32.as_if_dawsnf_cr :=
  arm64 Machine.dawsnf_arm64 rfl (by decide)
theorem sincf_arm64 : MetArm Spec32.sincf AArch64.Calls32.as_if_sincf_cr :=
  arm64 Machine.sincf_arm64 rfl (by decide)
theorem exprelf_arm64 : MetArm Spec32.exprelf AArch64.Calls32.as_if_exprelf_cr :=
  arm64 Machine.exprelf_arm64 rfl (by decide)
theorem log1p_div_xf_arm64 : MetArm Spec32.log1p_div_xf AArch64.Calls32.as_if_log1p_div_xf_cr :=
  arm64 Machine.log1p_div_xf_arm64 rfl (by decide)
theorem tanh_over_xf_arm64 : MetArm Spec32.tanh_over_xf AArch64.Calls32.as_if_tanh_over_xf_cr :=
  arm64 Machine.tanh_over_xf_arm64 rfl (by decide)
theorem atan_over_xf_arm64 : MetArm Spec32.atan_over_xf AArch64.Calls32.as_if_atan_over_xf_cr :=
  arm64 Machine.atan_over_xf_arm64 rfl (by decide)
theorem sinh_over_xf_arm64 : MetArm Spec32.sinh_over_xf AArch64.Calls32.as_if_sinh_over_xf_cr :=
  arm64 Machine.sinh_over_xf_arm64 rfl (by decide)
theorem sigmoid_derivf_arm64 :
    MetArm Spec32.sigmoid_derivf AArch64.Calls32.as_if_sigmoid_derivf_cr :=
  arm64 Machine.sigmoid_derivf_arm64 rfl (by decide)
theorem tanh_derivf_arm64 : MetArm Spec32.tanh_derivf AArch64.Calls32.as_if_tanh_derivf_cr :=
  arm64 Machine.tanh_derivf_arm64 rfl (by decide)
theorem coshm1f_arm64 : MetArm Spec32.coshm1f AArch64.Calls32.as_if_coshm1f_cr :=
  arm64 Machine.coshm1f_arm64 rfl (by decide)
theorem logcoshf_arm64 : MetArm Spec32.logcoshf AArch64.Calls32.as_if_logcoshf_cr :=
  arm64 Machine.logcoshf_arm64 rfl (by decide)
theorem sechf_arm64 : MetArm Spec32.sechf AArch64.Calls32.as_if_sechf_cr :=
  arm64 Machine.sechf_arm64 rfl (by decide)
theorem exp_neg_sqf_arm64 : MetArm Spec32.exp_neg_sqf AArch64.Calls32.as_if_exp_neg_sqf_cr :=
  arm64 Machine.exp_neg_sqf_arm64 rfl (by decide)
theorem rsqrt1pf_arm64 : MetArm Spec32.rsqrt1pf AArch64.Calls32.as_if_rsqrt1pf_cr :=
  arm64 Machine.rsqrt1pf_arm64 rfl (by decide)
theorem sqrt1pm1f_arm64 : MetArm Spec32.sqrt1pm1f AArch64.Calls32.as_if_sqrt1pm1f_cr :=
  arm64 Machine.sqrt1pm1f_arm64 rfl (by decide)
theorem hypot1f_arm64 : MetArm Spec32.hypot1f AArch64.Calls32.as_if_hypot1f_cr :=
  arm64 Machine.hypot1f_arm64 rfl (by decide)
theorem lorentz_gammaf_arm64 :
    MetArm Spec32.lorentz_gammaf AArch64.Calls32.as_if_lorentz_gammaf_cr :=
  arm64 Machine.lorentz_gammaf_arm64 rfl (by decide)
theorem norm_pdf_f_arm64 : MetArm Spec32.norm_pdf_f AArch64.Calls32.as_if_norm_pdf_f_cr :=
  arm64 Machine.norm_pdf_f_arm64 rfl (by decide)
theorem log_norm_pdf_f_arm64 :
    MetArm Spec32.log_norm_pdf_f AArch64.Calls32.as_if_log_norm_pdf_f_cr :=
  arm64 Machine.log_norm_pdf_f_arm64 rfl (by decide)
theorem cauchy_pdff_arm64 : MetArm Spec32.cauchy_pdff AArch64.Calls32.as_if_cauchy_pdff_cr :=
  arm64 Machine.cauchy_pdff_arm64 rfl (by decide)
theorem cauchy_cdff_arm64 : MetArm Spec32.cauchy_cdff AArch64.Calls32.as_if_cauchy_cdff_cr :=
  arm64 Machine.cauchy_cdff_arm64 rfl (by decide)
theorem log_cauchy_pdff_arm64 :
    MetArm Spec32.log_cauchy_pdff AArch64.Calls32.as_if_log_cauchy_pdff_cr :=
  arm64 Machine.log_cauchy_pdff_arm64 rfl (by decide)
theorem laplace_cdff_arm64 : MetArm Spec32.laplace_cdff AArch64.Calls32.as_if_laplace_cdff_cr :=
  arm64 Machine.laplace_cdff_arm64 rfl (by decide)
theorem gumbel_cdff_arm64 : MetArm Spec32.gumbel_cdff AArch64.Calls32.as_if_gumbel_cdff_cr :=
  arm64 Machine.gumbel_cdff_arm64 rfl (by decide)

/-! ## The sine and the cosine together -/

/-- The same for `Sincos32`: for every word `x` there are an environment and a state with `x` in the
low half of the register `r` and two places of 4 bytes that do not overlap, at the addresses in `rp`
and `rq`, that satisfy the hypotheses. From this state the function comes back with a sine and a
cosine that are right for `x` at these places. -/
def MetSincos (A : Abi) (P : List Chunk) (r rp rq : ℕ) (c : Call) : Prop :=
  ∀ x : W, ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
    allowed (fun a => s.rd a && s.wr a) (s.reg rp).toNat 4 = true ∧
    allowed (fun a => s.rd a && s.wr a) (s.reg rq).toNat 4 = true ∧
    Ready A P E c.frame (hide (s.reg rp) (s.reg rq) s) ∧
    Apart (s.reg rp).toNat 4 (s.reg rq).toNat 4 ∧ lo (s.reg r) = x ∧
    Reach A.dec E (fun t => ∃ a b : W,
      Returned A c (hide (s.reg rp) (s.reg rq) s) (hide (s.reg rp) (s.reg rq) t) ∧
      Spec32.sinf.Correct x a ∧ Spec32.cosf.Correct x b ∧
      t.mem.read (s.reg rp).toNat 4 = a.toNat ∧ t.mem.read (s.reg rq).toNat 4 = b.toNat) s

/-- `state` is what `exists_sincos32` says about the machine. -/
theorem sincos {A : Abi} {P : List Chunk} {c : Call} {r rp rq : ℕ} {ctl : W64}
    (h : ∀ E, Sincos32 A P E c r rp rq)
    (state : ∀ x : W64, ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      allowed (fun a => s.rd a && s.wr a) (s.reg rp).toNat 4 = true ∧
      allowed (fun a => s.rd a && s.wr a) (s.reg rq).toNat 4 = true ∧
      Ready A P E c.frame (hide (s.reg rp) (s.reg rq) s) ∧
      Apart (s.reg rp).toNat 4 (s.reg rq).toNat 4 ∧ s.reg r = x ∧ s.ctl = ctl) :
    MetSincos A P r rp rq c := by
  intro x
  obtain ⟨E, s, pc, hp, hq, ready, ap, e, -⟩ := state (up x)
  have e : lo (s.reg r) = x := (congrArg lo e).trans (Sym.lo_up x)
  refine ⟨E, s, pc, hp, hq, ready, ap, e, (h E s pc hp hq ready).mono fun t g => ?_⟩
  obtain ⟨a, b, back, -, -, sin, cos, atq, atp⟩ := g
  rw [e] at sin cos
  exact ⟨a, b, back, sin, cos, atp ap, atq⟩

/-- The addresses are in `rdi` and `rsi`. -/
theorem sincosf_x86 : MetSincos X64.abi [X64.text32, X64.rodata32] 16 7 6
    X86.Calls32.as_if_sincosf_cr :=
  sincos Machine.sincosf_x86 fun x => exists_sincos32 X64.abi [X64.text32, X64.rodata32]
    X86.Calls32.as_if_sincosf_cr 16 7 6 x 0x1f80#64 (by decide +kernel) (by decide +kernel)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ e => by cases e; decide) (fun _ e => by cases e)

/-- The addresses are in `x0` and `x1`. -/
theorem sincosf_arm64 : MetSincos A64.abi [A64.text32, A64.rodata32] 32 0 1
    AArch64.Calls32.as_if_sincosf_cr :=
  sincos Machine.sincosf_arm64 fun x => exists_sincos32 A64.abi [A64.text32, A64.rodata32]
    AArch64.Calls32.as_if_sincosf_cr 32 0 1 x 0#64 (by decide +kernel) (by decide +kernel)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ e => by cases e; decide) (fun _ e => by cases e; decide)

-- Controls: an argument in the stack pointer is no such call, and one place for both results of
-- `sincosf` is not `Apart`.
example : Call.plain X64.abi { X86.Calls32.as_if_expf_cr with args := [(X64.abi.sp, .half)] } =
    false := by decide
example (p : W64) : ¬ Apart p.toNat 4 p.toNat 4 := fun h => h.elim (by omega) (by omega)

end AsIfReal.Machine.Witness32
