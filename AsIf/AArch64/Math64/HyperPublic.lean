import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.HyperPublic

/-!
`as_if_expm1_cr`, `as_if_cosh_cr`, `as_if_sinh_cr` and `as_if_tanh_cr` in the image for
AArch64 macOS. The callees are hypotheses, and for `cosh`, `sinh` and `tanh` also `Places`, which
`real/AsIfReal/Machine/Places.lean` proves.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ExpWays AsIf.Machine.Math64.HyperWays

/-! ### `as_if_expm1_cr` -/

noncomputable abbrev Hyper.expm1Callees : Callees :=
  [Math64.expm1_guess Calls64.asif_m64_expm1_guess,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Expm1 (A64.cfg [Math64.regs Calls64.asif_m64_expm1_guess,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_expm1_cr 300

theorem expm1 {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ Hyper.expm1Callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_expm1_cr Calls64.as_if_expm1_cr) := by
  refine A64.fn_of Expm1.prog_eq Expm1.checks (l := Hyper.expm1Callees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 11 (x >>> 52))) 969#64 =
    BitVec.ult (mag x) 0x3c90000000000000#64 from small11 x (by decide)]
  simp only [greater, not_less]
  simp only [at_least]
  refine ⟨fun a => expm1_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
  · exact outside_arm (expm1_out a (by rw [b, (Bool.not_eq_true' _).mp c]; rfl))
  · exact expm1_way hp a (by rw [b, (Bool.not_eq_false' _).mp c]; rfl)
  · exact outside_arm (expm1_out a (by rw [b]; rfl))

/-! ### `as_if_cosh_cr` -/

noncomputable abbrev Hyper.coshCallees : Callees :=
  [Math64.cosh_dd Calls64.asif_m64_cosh_dd,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.exp_far Calls64.asif_m64_exp_far,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Cosh (A64.cfg [Math64.regs Calls64.asif_m64_cosh_dd,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_exp_far,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_cosh_cr 300

theorem cosh {E : Env} {Ab : State → Prop} (pl : Places)
    (h : ∀ d ∈ Hyper.coshCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_cosh_cr Calls64.as_if_cosh_cr) := by
  refine A64.fn_of Cosh.prog_eq Cosh.checks (l := Hyper.coshCallees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 54 &&& 0x1ff#64) 249#64 =
    BitVec.ult (mag x) 0x3e40000000000000#64 from small54 x (by decide)]
  refine ⟨fun a => cosh_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
  · exact cosh_near pl hp a b c
  · exact cosh_far hp a b c
  · exact cosh_large a b

/-! ### `as_if_sinh_cr` -/

noncomputable abbrev Hyper.sinhCallees : Callees :=
  [Math64.sinh_dd Calls64.asif_m64_sinh_dd,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.exp_far Calls64.asif_m64_exp_far,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Sinh (A64.cfg [Math64.regs Calls64.asif_m64_sinh_dd,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_exp_far,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_sinh_cr 300

theorem sinh {E : Env} {Ab : State → Prop} (pl : Places)
    (h : ∀ d ∈ Hyper.sinhCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_sinh_cr Calls64.as_if_sinh_cr) := by
  refine A64.fn_of Sinh.prog_eq Sinh.checks (l := Hyper.sinhCallees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 52 &&& 0x7ff#64) 997#64 =
    BitVec.ult (mag x) 0x3e50000000000000#64 from small52 x (by decide)]
  refine ⟨fun a => sinh_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
  · exact sinh_near pl hp rfl a b c
  · exact sinh_far hp rfl a b c
  · exact large_way (sinh_large a b) (sign_select x (by decide))

/-! ### `as_if_tanh_cr` -/

noncomputable abbrev Hyper.tanhCallees : Callees :=
  [Math64.tanh_dd Calls64.asif_m64_tanh_dd,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Tanh (A64.cfg [Math64.regs Calls64.asif_m64_tanh_dd,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_tanh_cr 300

theorem tanh {E : Env} {Ab : State → Prop} (pl : Places)
    (h : ∀ d ∈ Hyper.tanhCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_tanh_cr Calls64.as_if_tanh_cr) := by
  refine A64.fn_of Tanh.prog_eq Tanh.checks (l := Hyper.tanhCallees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 54 &&& 0x1ff#64) 249#64 =
    BitVec.ult (mag x) 0x3e40000000000000#64 from small54 x (by decide)]
  refine ⟨fun a => tanh_small a, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩
  · exact tanh_near pl hp rfl a b
  · exact large_way (tanh_large a b) (sign_select x (by decide))

end AsIf.AArch64.Machine64
