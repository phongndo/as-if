import AsIf.AArch64.Math64.ArcAll
import AsIf.AArch64.Math64.AsinPublic
import AsIf.AArch64.Math64.Atan2
import AsIf.AArch64.Math64.Atan2f
import AsIf.AArch64.Math64.AtanPublic
import AsIf.AArch64.Math64.CbrtPublic
import AsIf.AArch64.Math64.Exact
import AsIf.AArch64.Math64.ExpAll
import AsIf.AArch64.Math64.Fma
import AsIf.AArch64.Math64.Fmod
import AsIf.AArch64.Math64.Fmodf
import AsIf.AArch64.Math64.HyperSideAll
import AsIf.AArch64.Math64.HypotPublic
import AsIf.AArch64.Math64.Hypotf
import AsIf.AArch64.Math64.LogAll
import AsIf.AArch64.Math64.PowAll
import AsIf.AArch64.Math64.Rsqrt
import AsIf.AArch64.Math64.TrigAll
import AsIf.Machine.Example
import AsIf.X86.Math64.ArcAll
import AsIf.X86.Math64.AsinPublic
import AsIf.X86.Math64.Atan2
import AsIf.X86.Math64.Atan2f
import AsIf.X86.Math64.AtanPublic
import AsIf.X86.Math64.CbrtPublic
import AsIf.X86.Math64.Exact
import AsIf.X86.Math64.ExpAll
import AsIf.X86.Math64.Fma
import AsIf.X86.Math64.Fmod
import AsIf.X86.Math64.Fmodf
import AsIf.X86.Math64.HyperSideAll
import AsIf.X86.Math64.HypotPublic
import AsIf.X86.Math64.Hypotf
import AsIf.X86.Math64.LogAll
import AsIf.X86.Math64.PowAll
import AsIf.X86.Math64.Rsqrt
import AsIf.X86.Math64.TrigAll

/-!
The hypotheses of the theorems about the 38 public functions of the two images can be met, all at
once.

A theorem `X64.Fn E Ab c` starts with a state that has the program in memory (`Ready`), arguments in
the registers (`Args`), the condition `c.pre` on them, and a C library (`Library`). If no machine
had all of these, the theorem would say nothing. `Runs c` says that there is one for all arguments
with `c.pre`, that some arguments have `c.pre`, and that from there every run comes to a return with
the result of the contract, or to `abort`. The machine is the one of `Machine/Example.lean`. Its
`calloc` can return 0 and can return a block (`X64.calloc_block`).

This does not say how the machine compares with a real process. Most functions here have a slow
path, and `c.pre` says that some number of its steps is enough. `real/AsIfReal/Machine` proves this
for all arguments, and also `Places`, which some of the theorems take.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- Some number of steps is enough if `n` steps are. -/
theorem ends_of {α : Type} {g : Nat → Option α} (n : Nat) (h : (g n).isSome = true) : Ends g :=
  (Option.isSome_iff_exists.1 h).imp fun _ e => ⟨n, e⟩

/-- There are arguments with the precondition of `c`. For all such arguments there are a machine and
a state with all hypotheses of `Fn E Ab c`, and every run from there comes to a return with the
results of the contract, or to `abort`, which is at 0x3000. -/
structure X64.Runs (c : Callee) : Prop where
  some : ∃ args, args.length = c.call.args.length ∧ c.pre args
  all : ∀ args, args.length = c.call.args.length → c.pre args →
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.call.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.call.frame s ∧ Args s c.call.args args ∧
      Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 ∧
      Reach abi.dec E (fun t => t.pc = 0x3000#64 ∨ Returned abi c.call s t ∧
        Results t (c.f · args) 0 c.call.res) s

theorem X64.runs {c : Callee} (h : ∀ E Ab, Fn E Ab c) (hc : Call.plain abi c.call = true)
    (args : List W64) (len : args.length = c.call.args.length) (p : c.pre args) : Runs c :=
  ⟨⟨args, len, p⟩, fun args len p => fn_runs h args hc len p⟩

@[inherit_doc X64.Runs]
structure A64.Runs (c : Callee) : Prop where
  some : ∃ args, args.length = c.call.args.length ∧ c.pre args
  all : ∀ args, args.length = c.call.args.length → c.pre args →
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.call.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.call.frame s ∧ Args s c.call.args args ∧
      Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 ∧
      Reach abi.dec E (fun t => t.pc = 0x3000#64 ∨ Returned abi c.call s t ∧
        Results t (c.f · args) 0 c.call.res) s

theorem A64.runs {c : Callee} (h : ∀ E Ab, Fn E Ab c) (hc : Call.plain abi c.call = true)
    (args : List W64) (len : args.length = c.call.args.length) (p : c.pre args) : Runs c :=
  ⟨⟨args, len, p⟩, fun args len p => fn_runs h args hc len p⟩

end AsIf.Machine

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace AsIf.X86.Machine64.Runs

open X64 Math64

theorem sin : Runs (unary as_if_sin_cr Calls64.as_if_sin_cr) :=
  runs (fun _ _ => Machine64.sin_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem cos : Runs (unary as_if_cos_cr Calls64.as_if_cos_cr) :=
  runs (fun _ _ => Machine64.cos_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem sinpi : Runs (unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) :=
  runs (fun _ _ => Machine64.sinpi_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem cospi : Runs (unary as_if_cospi_cr Calls64.as_if_cospi_cr) :=
  runs (fun _ _ => Machine64.cospi_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem tan (P : Places) : Runs (unary as_if_tan_cr Calls64.as_if_tan_cr) :=
  runs (fun _ _ => Machine64.tan_cr P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem tanpi (P : Places) : Runs (unary as_if_tanpi_cr Calls64.as_if_tanpi_cr) :=
  runs (fun _ _ => Machine64.tanpi_cr P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem asin (P : Places) : Runs (unary as_if_asin_cr Calls64.as_if_asin_cr) :=
  runs (fun _ _ => Machine64.asin P trig_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem acos (P : Places) : Runs (unary as_if_acos_cr Calls64.as_if_acos_cr) :=
  runs (fun _ _ => Machine64.acos P trig_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem asinpi (P : Places) : Runs (unary as_if_asinpi_cr Calls64.as_if_asinpi_cr) :=
  runs (fun _ _ => Machine64.asinpi P sinpi_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem acospi (P : Places) : Runs (unary as_if_acospi_cr Calls64.as_if_acospi_cr) :=
  runs (fun _ _ => Machine64.acospi P sinpi_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem atan (P : Places) : Runs (unary as_if_atan_cr Calls64.as_if_atan_cr) :=
  runs (fun _ _ => Machine64.atan P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem atanpi (P : Places) : Runs (unary as_if_atanpi_cr Calls64.as_if_atanpi_cr) :=
  runs (fun _ _ => Machine64.atanpi P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem exp : Runs (unary as_if_exp_cr Calls64.as_if_exp_cr) :=
  runs (fun _ _ => Machine64.exp_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem exp2 : Runs (unary as_if_exp2_cr Calls64.as_if_exp2_cr) :=
  runs (fun _ _ => Machine64.exp2_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem exp10 : Runs (unary as_if_exp10_cr Calls64.as_if_exp10_cr) :=
  runs (fun _ _ => Machine64.exp10_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem expm1 : Runs (unary as_if_expm1_cr Calls64.as_if_expm1_cr) :=
  runs (fun _ _ => Machine64.expm1_all) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log : Runs (unary as_if_log_cr Calls64.as_if_log_cr) :=
  runs (fun _ _ => Machine64.log_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log2 : Runs (unary as_if_log2_cr Calls64.as_if_log2_cr) :=
  runs (fun _ _ => Machine64.log2_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log10 : Runs (unary as_if_log10_cr Calls64.as_if_log10_cr) :=
  runs (fun _ _ => Machine64.log10_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log1p : Runs (unary as_if_log1p_cr Calls64.as_if_log1p_cr) :=
  runs (fun _ _ => Machine64.log1p_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem sinh (P : Places) : Runs (unary as_if_sinh_cr Calls64.as_if_sinh_cr) :=
  runs (fun _ _ => Machine64.sinh_all P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem cosh (P : Places) : Runs (unary as_if_cosh_cr Calls64.as_if_cosh_cr) :=
  runs (fun _ _ => Machine64.cosh_all P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem tanh (P : Places) : Runs (unary as_if_tanh_cr Calls64.as_if_tanh_cr) :=
  runs (fun _ _ => Machine64.tanh_all P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem asinh : Runs (unary as_if_asinh_cr Calls64.as_if_asinh_cr) :=
  runs (fun _ _ => Machine64.asinh_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem acosh : Runs (unary as_if_acosh_cr Calls64.as_if_acosh_cr) :=
  runs (fun _ _ => Machine64.acosh_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem atanh : Runs (unary as_if_atanh_cr Calls64.as_if_atanh_cr) :=
  runs (fun _ _ => Machine64.atanh_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem pow : Runs (binary as_if_pow_cr Calls64.as_if_pow_cr) :=
  runs (fun _ _ => Machine64.pow_cr) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem atan2 (P : Places) : Runs (binary as_if_atan2_cr Calls64.as_if_atan2_cr) :=
  runs (fun _ _ => Machine64.atan2 P) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem powf : Runs (Math64.powf Calls64.as_if_powf_cr) :=
  runs (fun _ _ => Machine64.powf_cr) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem atan2f (P : Places) : Runs (Math64.atan2f_cr Calls64.as_if_atan2f_cr) :=
  runs (fun _ _ => Machine64.atan2f P) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem cbrt : Runs (unary' as_if_cbrt_cr Calls64.as_if_cbrt_cr) :=
  runs (fun _ _ => Machine64.cbrt.fn) (by decide) [0#64] rfl trivial

theorem rsqrt : Runs (unary' as_if_rsqrt_cr Calls64.as_if_rsqrt_cr) :=
  runs (fun _ _ => Machine64.rsqrt_cr.fn) (by decide) [0#64] rfl trivial

theorem hypot : Runs (binary' as_if_hypot_cr Calls64.as_if_hypot_cr) :=
  runs (fun _ _ => Machine64.hypot_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fmod : Runs (binary' as_if_fmod_cr Calls64.as_if_fmod_cr) :=
  runs (fun _ _ => Machine64.fmod_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fma : Runs (ternary' as_if_fma_cr Calls64.as_if_fma_cr) :=
  runs (fun _ _ => Machine64.fma_cr.fn) (by decide) [0#64, 0#64, 0#64] rfl trivial

theorem hypotf : Runs (Math64.hypotf_cr Calls64.as_if_hypotf_cr) :=
  runs (fun _ _ => Machine64.hypotf_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fmodf : Runs (Math64.fmodf_cr Calls64.as_if_fmodf_cr) :=
  runs (fun _ _ => Machine64.fmodf_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fmaf : Runs (Math64.fmaf_cr Calls64.as_if_fmaf_cr) :=
  runs (fun _ _ => Machine64.fmaf_cr.fn) (by decide) [0#64, 0#64, 0#64] rfl trivial

end AsIf.X86.Machine64.Runs

namespace AsIf.AArch64.Machine64.Runs

open A64 Math64

theorem sin : Runs (unary as_if_sin_cr Calls64.as_if_sin_cr) :=
  runs (fun _ _ => Machine64.sin_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem cos : Runs (unary as_if_cos_cr Calls64.as_if_cos_cr) :=
  runs (fun _ _ => Machine64.cos_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem sinpi : Runs (unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) :=
  runs (fun _ _ => Machine64.sinpi_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem cospi : Runs (unary as_if_cospi_cr Calls64.as_if_cospi_cr) :=
  runs (fun _ _ => Machine64.cospi_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem tan (P : Places) : Runs (unary as_if_tan_cr Calls64.as_if_tan_cr) :=
  runs (fun _ _ => Machine64.tan_cr P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem tanpi (P : Places) : Runs (unary as_if_tanpi_cr Calls64.as_if_tanpi_cr) :=
  runs (fun _ _ => Machine64.tanpi_cr P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem asin (P : Places) : Runs (unary as_if_asin_cr Calls64.as_if_asin_cr) :=
  runs (fun _ _ => Machine64.asin P trig_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem acos (P : Places) : Runs (unary as_if_acos_cr Calls64.as_if_acos_cr) :=
  runs (fun _ _ => Machine64.acos P trig_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem asinpi (P : Places) : Runs (unary as_if_asinpi_cr Calls64.as_if_asinpi_cr) :=
  runs (fun _ _ => Machine64.asinpi P sinpi_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem acospi (P : Places) : Runs (unary as_if_acospi_cr Calls64.as_if_acospi_cr) :=
  runs (fun _ _ => Machine64.acospi P sinpi_above) (by decide) [0#64] rfl
    (ends_of 1 (by decide +kernel))

theorem atan (P : Places) : Runs (unary as_if_atan_cr Calls64.as_if_atan_cr) :=
  runs (fun _ _ => Machine64.atan P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem atanpi (P : Places) : Runs (unary as_if_atanpi_cr Calls64.as_if_atanpi_cr) :=
  runs (fun _ _ => Machine64.atanpi P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem exp : Runs (unary as_if_exp_cr Calls64.as_if_exp_cr) :=
  runs (fun _ _ => Machine64.exp_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem exp2 : Runs (unary as_if_exp2_cr Calls64.as_if_exp2_cr) :=
  runs (fun _ _ => Machine64.exp2_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem exp10 : Runs (unary as_if_exp10_cr Calls64.as_if_exp10_cr) :=
  runs (fun _ _ => Machine64.exp10_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem expm1 : Runs (unary as_if_expm1_cr Calls64.as_if_expm1_cr) :=
  runs (fun _ _ => Machine64.expm1_all) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log : Runs (unary as_if_log_cr Calls64.as_if_log_cr) :=
  runs (fun _ _ => Machine64.log_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log2 : Runs (unary as_if_log2_cr Calls64.as_if_log2_cr) :=
  runs (fun _ _ => Machine64.log2_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log10 : Runs (unary as_if_log10_cr Calls64.as_if_log10_cr) :=
  runs (fun _ _ => Machine64.log10_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem log1p : Runs (unary as_if_log1p_cr Calls64.as_if_log1p_cr) :=
  runs (fun _ _ => Machine64.log1p_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem sinh (P : Places) : Runs (unary as_if_sinh_cr Calls64.as_if_sinh_cr) :=
  runs (fun _ _ => Machine64.sinh_all P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem cosh (P : Places) : Runs (unary as_if_cosh_cr Calls64.as_if_cosh_cr) :=
  runs (fun _ _ => Machine64.cosh_all P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem tanh (P : Places) : Runs (unary as_if_tanh_cr Calls64.as_if_tanh_cr) :=
  runs (fun _ _ => Machine64.tanh_all P) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem asinh : Runs (unary as_if_asinh_cr Calls64.as_if_asinh_cr) :=
  runs (fun _ _ => Machine64.asinh_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem acosh : Runs (unary as_if_acosh_cr Calls64.as_if_acosh_cr) :=
  runs (fun _ _ => Machine64.acosh_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem atanh : Runs (unary as_if_atanh_cr Calls64.as_if_atanh_cr) :=
  runs (fun _ _ => Machine64.atanh_cr) (by decide) [0#64] rfl (ends_of 1 (by decide +kernel))

theorem pow : Runs (binary as_if_pow_cr Calls64.as_if_pow_cr) :=
  runs (fun _ _ => Machine64.pow_cr) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem atan2 (P : Places) : Runs (binary as_if_atan2_cr Calls64.as_if_atan2_cr) :=
  runs (fun _ _ => Machine64.atan2 P) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem powf : Runs (Math64.powf Calls64.as_if_powf_cr) :=
  runs (fun _ _ => Machine64.powf_cr) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem atan2f (P : Places) : Runs (Math64.atan2f_cr Calls64.as_if_atan2f_cr) :=
  runs (fun _ _ => Machine64.atan2f P) (by decide) [0#64, 0#64] rfl (ends_of 1 (by decide +kernel))

theorem cbrt : Runs (unary' as_if_cbrt_cr Calls64.as_if_cbrt_cr) :=
  runs (fun _ _ => Machine64.cbrt.fn) (by decide) [0#64] rfl trivial

theorem rsqrt : Runs (unary' as_if_rsqrt_cr Calls64.as_if_rsqrt_cr) :=
  runs (fun _ _ => Machine64.rsqrt_cr.fn) (by decide) [0#64] rfl trivial

theorem hypot : Runs (binary' as_if_hypot_cr Calls64.as_if_hypot_cr) :=
  runs (fun _ _ => Machine64.hypot_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fmod : Runs (binary' as_if_fmod_cr Calls64.as_if_fmod_cr) :=
  runs (fun _ _ => Machine64.fmod_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fma : Runs (ternary' as_if_fma_cr Calls64.as_if_fma_cr) :=
  runs (fun _ _ => Machine64.fma_cr.fn) (by decide) [0#64, 0#64, 0#64] rfl trivial

theorem hypotf : Runs (Math64.hypotf_cr Calls64.as_if_hypotf_cr) :=
  runs (fun _ _ => Machine64.hypotf_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fmodf : Runs (Math64.fmodf_cr Calls64.as_if_fmodf_cr) :=
  runs (fun _ _ => Machine64.fmodf_cr.fn) (by decide) [0#64, 0#64] rfl trivial

theorem fmaf : Runs (Math64.fmaf_cr Calls64.as_if_fmaf_cr) :=
  runs (fun _ _ => Machine64.fmaf_cr.fn) (by decide) [0#64, 0#64, 0#64] rfl trivial

end AsIf.AArch64.Machine64.Runs
