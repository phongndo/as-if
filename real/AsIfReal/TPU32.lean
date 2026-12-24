import AsIf.TPU.HLO.Text32
import AsIfReal.Machine.Spec32

/-!
From the StableHLO text of the 100 binary32 functions to real numbers.

`AsIf.TPU.HLO.Text32` proves that each public function of `kernels/tpu/hlo/math32.mlir` computes its
Lean definition in each lane, and `Machine/Spec32.lean` says and proves for all words what the
definition gives. Here both are one statement. It is about the text, with the meaning that
`AsIf.TPU.HLO.Sem` gives to its operations. XLA and the machine code of a TPU are not part of it.

`Gives g x S`: the function `g` gives one word for the word `x`, `S` holds for it, and this is so
for each choice `E` of what StableHLO leaves open. There is no flag. A NaN gives a NaN, and `Right`
leaves its sign and payload open.
-/

namespace AsIfReal.TPU32
open AsIf AsIf.MathCore AsIf.TPU.HLO AsIfReal.Machine AsIfReal.Machine.Spec32

set_option maxRecDepth 10000

def Gives (g : ℕ) (x : W) (S : W → Prop) : Prop :=
  ∀ E : Free, ∃ y, run E Text32.module g [.w x] = some [.w y] ∧ S y

/-- A theorem about the text and one about the definition give one about the text. -/
theorem gives {g : ℕ} {S : Spec32} {f : W → W} (h : S.Holds f)
    (t : ∀ E x, run E Text32.module g [.w x] = some [.w (f x)]) (x : W) : Gives g x (S.Right x) :=
  fun E => ⟨f x, t E x, h x⟩

theorem expf (x : W) : Gives (txt% "@as_if_expf_cr") x (Spec32.expf.Right x) :=
  gives expf_holds (fun E x => as_if_expf_cr_text E x) x

theorem exp2f (x : W) : Gives (txt% "@as_if_exp2f_cr") x (Spec32.exp2f.Right x) :=
  gives exp2f_holds (fun E x => as_if_exp2f_cr_text E x) x

theorem exp10f (x : W) : Gives (txt% "@as_if_exp10f_cr") x (Spec32.exp10f.Right x) :=
  gives exp10f_holds (fun E x => as_if_exp10f_cr_text E x) x

theorem expm1f (x : W) : Gives (txt% "@as_if_expm1f_cr") x (Spec32.expm1f.Right x) :=
  gives expm1f_holds (fun E x => as_if_expm1f_cr_text E x) x

theorem exp2m1f (x : W) : Gives (txt% "@as_if_exp2m1f_cr") x (Spec32.exp2m1f.Right x) :=
  gives exp2m1f_holds (fun E x => as_if_exp2m1f_cr_text E x) x

theorem exp10m1f (x : W) : Gives (txt% "@as_if_exp10m1f_cr") x (Spec32.exp10m1f.Right x) :=
  gives exp10m1f_holds (fun E x => as_if_exp10m1f_cr_text E x) x

theorem logf (x : W) : Gives (txt% "@as_if_logf_cr") x (Spec32.logf.Right x) :=
  gives logf_holds (fun E x => as_if_logf_cr_text E x) x

theorem log2f (x : W) : Gives (txt% "@as_if_log2f_cr") x (Spec32.log2f.Right x) :=
  gives log2f_holds (fun E x => as_if_log2f_cr_text E x) x

theorem log10f (x : W) : Gives (txt% "@as_if_log10f_cr") x (Spec32.log10f.Right x) :=
  gives log10f_holds (fun E x => as_if_log10f_cr_text E x) x

theorem log1pf (x : W) : Gives (txt% "@as_if_log1pf_cr") x (Spec32.log1pf.Right x) :=
  gives log1pf_holds (fun E x => as_if_log1pf_cr_text E x) x

theorem log2p1f (x : W) : Gives (txt% "@as_if_log2p1f_cr") x (Spec32.log2p1f.Right x) :=
  gives log2p1f_holds (fun E x => as_if_log2p1f_cr_text E x) x

theorem log10p1f (x : W) : Gives (txt% "@as_if_log10p1f_cr") x (Spec32.log10p1f.Right x) :=
  gives log10p1f_holds (fun E x => as_if_log10p1f_cr_text E x) x

theorem sinf (x : W) : Gives (txt% "@as_if_sinf_cr") x (Spec32.sinf.Right x) :=
  gives sinf_holds (fun E x => as_if_sinf_cr_text E x) x

theorem cosf (x : W) : Gives (txt% "@as_if_cosf_cr") x (Spec32.cosf.Right x) :=
  gives cosf_holds (fun E x => as_if_cosf_cr_text E x) x

theorem tanf (x : W) : Gives (txt% "@as_if_tanf_cr") x (Spec32.tanf.Right x) :=
  gives tanf_holds (fun E x => as_if_tanf_cr_text E x) x

theorem sinpif (x : W) : Gives (txt% "@as_if_sinpif_cr") x (Spec32.sinpif.Right x) :=
  gives sinpif_holds (fun E x => as_if_sinpif_cr_text E x) x

theorem cospif (x : W) : Gives (txt% "@as_if_cospif_cr") x (Spec32.cospif.Right x) :=
  gives cospif_holds (fun E x => as_if_cospif_cr_text E x) x

theorem tanpif (x : W) : Gives (txt% "@as_if_tanpif_cr") x (Spec32.tanpif.Right x) :=
  gives tanpif_holds (fun E x => as_if_tanpif_cr_text E x) x

theorem asinf (x : W) : Gives (txt% "@as_if_asinf_cr") x (Spec32.asinf.Right x) :=
  gives asinf_holds (fun E x => as_if_asinf_cr_text E x) x

theorem acosf (x : W) : Gives (txt% "@as_if_acosf_cr") x (Spec32.acosf.Right x) :=
  gives acosf_holds (fun E x => as_if_acosf_cr_text E x) x

theorem atanf (x : W) : Gives (txt% "@as_if_atanf_cr") x (Spec32.atanf.Right x) :=
  gives atanf_holds (fun E x => as_if_atanf_cr_text E x) x

theorem asinpif (x : W) : Gives (txt% "@as_if_asinpif_cr") x (Spec32.asinpif.Right x) :=
  gives asinpif_holds (fun E x => as_if_asinpif_cr_text E x) x

theorem acospif (x : W) : Gives (txt% "@as_if_acospif_cr") x (Spec32.acospif.Right x) :=
  gives acospif_holds (fun E x => as_if_acospif_cr_text E x) x

theorem atanpif (x : W) : Gives (txt% "@as_if_atanpif_cr") x (Spec32.atanpif.Right x) :=
  gives atanpif_holds (fun E x => as_if_atanpif_cr_text E x) x

theorem sinhf (x : W) : Gives (txt% "@as_if_sinhf_cr") x (Spec32.sinhf.Right x) :=
  gives sinhf_holds (fun E x => as_if_sinhf_cr_text E x) x

theorem coshf (x : W) : Gives (txt% "@as_if_coshf_cr") x (Spec32.coshf.Right x) :=
  gives coshf_holds (fun E x => as_if_coshf_cr_text E x) x

theorem tanhf (x : W) : Gives (txt% "@as_if_tanhf_cr") x (Spec32.tanhf.Right x) :=
  gives tanhf_holds (fun E x => as_if_tanhf_cr_text E x) x

theorem asinhf (x : W) : Gives (txt% "@as_if_asinhf_cr") x (Spec32.asinhf.Right x) :=
  gives asinhf_holds (fun E x => as_if_asinhf_cr_text E x) x

theorem acoshf (x : W) : Gives (txt% "@as_if_acoshf_cr") x (Spec32.acoshf.Right x) :=
  gives acoshf_holds (fun E x => as_if_acoshf_cr_text E x) x

theorem atanhf (x : W) : Gives (txt% "@as_if_atanhf_cr") x (Spec32.atanhf.Right x) :=
  gives atanhf_holds (fun E x => as_if_atanhf_cr_text E x) x

theorem erfinvf (x : W) : Gives (txt% "@as_if_erfinvf_cr") x (Spec32.erfinvf.Right x) :=
  gives erfinvf_holds (fun E x => as_if_erfinvf_cr_text E x) x

theorem cbrtf (x : W) : Gives (txt% "@as_if_cbrtf_cr") x (Spec32.cbrtf.Right x) :=
  gives cbrtf_holds (fun E x => as_if_cbrtf_cr_text E x) x

theorem rsqrtf (x : W) : Gives (txt% "@as_if_rsqrtf_cr") x (Spec32.rsqrtf.Right x) :=
  gives rsqrtf_holds (fun E x => as_if_rsqrtf_cr_text E x) x

theorem rcbrtf (x : W) : Gives (txt% "@as_if_rcbrtf_cr") x (Spec32.rcbrtf.Right x) :=
  gives rcbrtf_holds (fun E x => as_if_rcbrtf_cr_text E x) x

theorem sigmoidf (x : W) : Gives (txt% "@as_if_sigmoidf_cr") x (Spec32.sigmoidf.Right x) :=
  gives sigmoidf_holds (fun E x => as_if_sigmoidf_cr_text E x) x

theorem siluf (x : W) : Gives (txt% "@as_if_siluf_cr") x (Spec32.siluf.Right x) :=
  gives siluf_holds (fun E x => as_if_siluf_cr_text E x) x

theorem geluf (x : W) : Gives (txt% "@as_if_geluf_cr") x (Spec32.geluf.Right x) :=
  gives geluf_holds (fun E x => as_if_geluf_cr_text E x) x

theorem gelu_tanhf (x : W) : Gives (txt% "@as_if_gelu_tanhf_cr") x (Spec32.gelu_tanhf.Right x) :=
  gives gelu_tanhf_holds (fun E x => as_if_gelu_tanhf_cr_text E x) x

theorem softplusf (x : W) : Gives (txt% "@as_if_softplusf_cr") x (Spec32.softplusf.Right x) :=
  gives softplusf_holds (fun E x => as_if_softplusf_cr_text E x) x

theorem logsigmoidf (x : W) : Gives (txt% "@as_if_logsigmoidf_cr") x (Spec32.logsigmoidf.Right x) :=
  gives logsigmoidf_holds (fun E x => as_if_logsigmoidf_cr_text E x) x

theorem mishf (x : W) : Gives (txt% "@as_if_mishf_cr") x (Spec32.mishf.Right x) :=
  gives mishf_holds (fun E x => as_if_mishf_cr_text E x) x

theorem softsignf (x : W) : Gives (txt% "@as_if_softsignf_cr") x (Spec32.softsignf.Right x) :=
  gives softsignf_holds (fun E x => as_if_softsignf_cr_text E x) x

theorem eluf (x : W) : Gives (txt% "@as_if_eluf_cr") x (Spec32.eluf.Right x) :=
  gives eluf_holds (fun E x => as_if_eluf_cr_text E x) x

theorem seluf (x : W) : Gives (txt% "@as_if_seluf_cr") x (Spec32.seluf.Right x) :=
  gives seluf_holds (fun E x => as_if_seluf_cr_text E x) x

theorem erff (x : W) : Gives (txt% "@as_if_erff_cr") x (Spec32.erff.Right x) :=
  gives erff_holds (fun E x => as_if_erff_cr_text E x) x

theorem erfcf (x : W) : Gives (txt% "@as_if_erfcf_cr") x (Spec32.erfcf.Right x) :=
  gives erfcf_holds (fun E x => as_if_erfcf_cr_text E x) x

theorem erfcxf (x : W) : Gives (txt% "@as_if_erfcxf_cr") x (Spec32.erfcxf.Right x) :=
  gives erfcxf_holds (fun E x => as_if_erfcxf_cr_text E x) x

theorem normcdff (x : W) : Gives (txt% "@as_if_normcdff_cr") x (Spec32.normcdff.Right x) :=
  gives normcdff_holds (fun E x => as_if_normcdff_cr_text E x) x

theorem logndtrf (x : W) : Gives (txt% "@as_if_logndtrf_cr") x (Spec32.logndtrf.Right x) :=
  gives logndtrf_holds (fun E x => as_if_logndtrf_cr_text E x) x

theorem logerfcf (x : W) : Gives (txt% "@as_if_logerfcf_cr") x (Spec32.logerfcf.Right x) :=
  gives logerfcf_holds (fun E x => as_if_logerfcf_cr_text E x) x

theorem logitf (x : W) : Gives (txt% "@as_if_logitf_cr") x (Spec32.logitf.Right x) :=
  gives logitf_holds (fun E x => as_if_logitf_cr_text E x) x

theorem normcdfinvf (x : W) : Gives (txt% "@as_if_normcdfinvf_cr") x (Spec32.normcdfinvf.Right x) :=
  gives normcdfinvf_holds (fun E x => as_if_normcdfinvf_cr_text E x) x

theorem cloglogf (x : W) : Gives (txt% "@as_if_cloglogf_cr") x (Spec32.cloglogf.Right x) :=
  gives cloglogf_holds (fun E x => as_if_cloglogf_cr_text E x) x

theorem invcloglogf (x : W) : Gives (txt% "@as_if_invcloglogf_cr") x (Spec32.invcloglogf.Right x) :=
  gives invcloglogf_holds (fun E x => as_if_invcloglogf_cr_text E x) x

theorem erfcinvf (x : W) : Gives (txt% "@as_if_erfcinvf_cr") x (Spec32.erfcinvf.Right x) :=
  gives erfcinvf_holds (fun E x => as_if_erfcinvf_cr_text E x) x

theorem tgammaf (x : W) : Gives (txt% "@as_if_tgammaf_cr") x (Spec32.tgammaf.Right x) :=
  gives tgammaf_holds (fun E x => as_if_tgammaf_cr_text E x) x

theorem lgammaf (x : W) : Gives (txt% "@as_if_lgammaf_cr") x (Spec32.lgammaf.Right x) :=
  gives lgammaf_holds (fun E x => as_if_lgammaf_cr_text E x) x

theorem digammaf (x : W) : Gives (txt% "@as_if_digammaf_cr") x (Spec32.digammaf.Right x) :=
  gives digammaf_holds (fun E x => as_if_digammaf_cr_text E x) x

theorem trigammaf (x : W) : Gives (txt% "@as_if_trigammaf_cr") x (Spec32.trigammaf.Right x) :=
  gives trigammaf_holds (fun E x => as_if_trigammaf_cr_text E x) x

theorem j0f (x : W) : Gives (txt% "@as_if_j0f_cr") x (Spec32.j0f.Right x) :=
  gives j0f_holds (fun E x => as_if_j0f_cr_text E x) x

theorem j1f (x : W) : Gives (txt% "@as_if_j1f_cr") x (Spec32.j1f.Right x) :=
  gives j1f_holds (fun E x => as_if_j1f_cr_text E x) x

theorem y0f (x : W) : Gives (txt% "@as_if_y0f_cr") x (Spec32.y0f.Right x) :=
  gives y0f_holds (fun E x => as_if_y0f_cr_text E x) x

theorem y1f (x : W) : Gives (txt% "@as_if_y1f_cr") x (Spec32.y1f.Right x) :=
  gives y1f_holds (fun E x => as_if_y1f_cr_text E x) x

theorem i0f (x : W) : Gives (txt% "@as_if_i0f_cr") x (Spec32.i0f.Right x) :=
  gives i0f_holds (fun E x => as_if_i0f_cr_text E x) x

theorem i1f (x : W) : Gives (txt% "@as_if_i1f_cr") x (Spec32.i1f.Right x) :=
  gives i1f_holds (fun E x => as_if_i1f_cr_text E x) x

theorem i0ef (x : W) : Gives (txt% "@as_if_i0ef_cr") x (Spec32.i0ef.Right x) :=
  gives i0ef_holds (fun E x => as_if_i0ef_cr_text E x) x

theorem i1ef (x : W) : Gives (txt% "@as_if_i1ef_cr") x (Spec32.i1ef.Right x) :=
  gives i1ef_holds (fun E x => as_if_i1ef_cr_text E x) x

theorem k0f (x : W) : Gives (txt% "@as_if_k0f_cr") x (Spec32.k0f.Right x) :=
  gives k0f_holds (fun E x => as_if_k0f_cr_text E x) x

theorem k1f (x : W) : Gives (txt% "@as_if_k1f_cr") x (Spec32.k1f.Right x) :=
  gives k1f_holds (fun E x => as_if_k1f_cr_text E x) x

theorem k0ef (x : W) : Gives (txt% "@as_if_k0ef_cr") x (Spec32.k0ef.Right x) :=
  gives k0ef_holds (fun E x => as_if_k0ef_cr_text E x) x

theorem k1ef (x : W) : Gives (txt% "@as_if_k1ef_cr") x (Spec32.k1ef.Right x) :=
  gives k1ef_holds (fun E x => as_if_k1ef_cr_text E x) x

theorem e1f (x : W) : Gives (txt% "@as_if_e1f_cr") x (Spec32.e1f.Right x) :=
  gives e1f_holds (fun E x => as_if_e1f_cr_text E x) x

theorem e1ef (x : W) : Gives (txt% "@as_if_e1ef_cr") x (Spec32.e1ef.Right x) :=
  gives e1ef_holds (fun E x => as_if_e1ef_cr_text E x) x

theorem log1mexpf (x : W) : Gives (txt% "@as_if_log1mexpf_cr") x (Spec32.log1mexpf.Right x) :=
  gives log1mexpf_holds (fun E x => as_if_log1mexpf_cr_text E x) x

theorem invsoftplusf (x : W) :
    Gives (txt% "@as_if_invsoftplusf_cr") x (Spec32.invsoftplusf.Right x) :=
  gives invsoftplusf_holds (fun E x => as_if_invsoftplusf_cr_text E x) x

theorem lambert_w0f (x : W) : Gives (txt% "@as_if_lambert_w0f_cr") x (Spec32.lambert_w0f.Right x) :=
  gives lambert_w0f_holds (fun E x => as_if_lambert_w0f_cr_text E x) x

theorem dawsnf (x : W) : Gives (txt% "@as_if_dawsnf_cr") x (Spec32.dawsnf.Right x) :=
  gives dawsnf_holds (fun E x => as_if_dawsnf_cr_text E x) x

theorem sincf (x : W) : Gives (txt% "@as_if_sincf_cr") x (Spec32.sincf.Right x) :=
  gives sincf_holds (fun E x => as_if_sincf_cr_text E x) x

theorem exprelf (x : W) : Gives (txt% "@as_if_exprelf_cr") x (Spec32.exprelf.Right x) :=
  gives exprelf_holds (fun E x => as_if_exprelf_cr_text E x) x

theorem log1p_div_xf (x : W) :
    Gives (txt% "@as_if_log1p_div_xf_cr") x (Spec32.log1p_div_xf.Right x) :=
  gives log1p_div_xf_holds (fun E x => as_if_log1p_div_xf_cr_text E x) x

theorem tanh_over_xf (x : W) :
    Gives (txt% "@as_if_tanh_over_xf_cr") x (Spec32.tanh_over_xf.Right x) :=
  gives tanh_over_xf_holds (fun E x => as_if_tanh_over_xf_cr_text E x) x

theorem atan_over_xf (x : W) :
    Gives (txt% "@as_if_atan_over_xf_cr") x (Spec32.atan_over_xf.Right x) :=
  gives atan_over_xf_holds (fun E x => as_if_atan_over_xf_cr_text E x) x

theorem sinh_over_xf (x : W) :
    Gives (txt% "@as_if_sinh_over_xf_cr") x (Spec32.sinh_over_xf.Right x) :=
  gives sinh_over_xf_holds (fun E x => as_if_sinh_over_xf_cr_text E x) x

theorem sigmoid_derivf (x : W) :
    Gives (txt% "@as_if_sigmoid_derivf_cr") x (Spec32.sigmoid_derivf.Right x) :=
  gives sigmoid_derivf_holds (fun E x => as_if_sigmoid_derivf_cr_text E x) x

theorem tanh_derivf (x : W) : Gives (txt% "@as_if_tanh_derivf_cr") x (Spec32.tanh_derivf.Right x) :=
  gives tanh_derivf_holds (fun E x => as_if_tanh_derivf_cr_text E x) x

theorem coshm1f (x : W) : Gives (txt% "@as_if_coshm1f_cr") x (Spec32.coshm1f.Right x) :=
  gives coshm1f_holds (fun E x => as_if_coshm1f_cr_text E x) x

theorem logcoshf (x : W) : Gives (txt% "@as_if_logcoshf_cr") x (Spec32.logcoshf.Right x) :=
  gives logcoshf_holds (fun E x => as_if_logcoshf_cr_text E x) x

theorem sechf (x : W) : Gives (txt% "@as_if_sechf_cr") x (Spec32.sechf.Right x) :=
  gives sechf_holds (fun E x => as_if_sechf_cr_text E x) x

theorem exp_neg_sqf (x : W) : Gives (txt% "@as_if_exp_neg_sqf_cr") x (Spec32.exp_neg_sqf.Right x) :=
  gives exp_neg_sqf_holds (fun E x => as_if_exp_neg_sqf_cr_text E x) x

theorem rsqrt1pf (x : W) : Gives (txt% "@as_if_rsqrt1pf_cr") x (Spec32.rsqrt1pf.Right x) :=
  gives rsqrt1pf_holds (fun E x => as_if_rsqrt1pf_cr_text E x) x

theorem sqrt1pm1f (x : W) : Gives (txt% "@as_if_sqrt1pm1f_cr") x (Spec32.sqrt1pm1f.Right x) :=
  gives sqrt1pm1f_holds (fun E x => as_if_sqrt1pm1f_cr_text E x) x

theorem hypot1f (x : W) : Gives (txt% "@as_if_hypot1f_cr") x (Spec32.hypot1f.Right x) :=
  gives hypot1f_holds (fun E x => as_if_hypot1f_cr_text E x) x

theorem lorentz_gammaf (x : W) :
    Gives (txt% "@as_if_lorentz_gammaf_cr") x (Spec32.lorentz_gammaf.Right x) :=
  gives lorentz_gammaf_holds (fun E x => as_if_lorentz_gammaf_cr_text E x) x

theorem norm_pdf_f (x : W) : Gives (txt% "@as_if_norm_pdf_f_cr") x (Spec32.norm_pdf_f.Right x) :=
  gives norm_pdf_f_holds (fun E x => as_if_norm_pdf_f_cr_text E x) x

theorem log_norm_pdf_f (x : W) :
    Gives (txt% "@as_if_log_norm_pdf_f_cr") x (Spec32.log_norm_pdf_f.Right x) :=
  gives log_norm_pdf_f_holds (fun E x => as_if_log_norm_pdf_f_cr_text E x) x

theorem cauchy_pdff (x : W) : Gives (txt% "@as_if_cauchy_pdff_cr") x (Spec32.cauchy_pdff.Right x) :=
  gives cauchy_pdff_holds (fun E x => as_if_cauchy_pdff_cr_text E x) x

theorem cauchy_cdff (x : W) : Gives (txt% "@as_if_cauchy_cdff_cr") x (Spec32.cauchy_cdff.Right x) :=
  gives cauchy_cdff_holds (fun E x => as_if_cauchy_cdff_cr_text E x) x

theorem log_cauchy_pdff (x : W) :
    Gives (txt% "@as_if_log_cauchy_pdff_cr") x (Spec32.log_cauchy_pdff.Right x) :=
  gives log_cauchy_pdff_holds (fun E x => as_if_log_cauchy_pdff_cr_text E x) x

theorem laplace_cdff (x : W) :
    Gives (txt% "@as_if_laplace_cdff_cr") x (Spec32.laplace_cdff.Right x) :=
  gives laplace_cdff_holds (fun E x => as_if_laplace_cdff_cr_text E x) x

theorem gumbel_cdff (x : W) : Gives (txt% "@as_if_gumbel_cdff_cr") x (Spec32.gumbel_cdff.Right x) :=
  gives gumbel_cdff_holds (fun E x => as_if_gumbel_cdff_cr_text E x) x

end AsIfReal.TPU32
