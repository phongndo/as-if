import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.HyperPublic

/-!
`as_if_expm1_cr`, `as_if_cosh_cr`, `as_if_sinh_cr` and `as_if_tanh_cr` in the image for
x86-64 Linux. The callees are hypotheses, and for `cosh`, `sinh` and `tanh` also `Places`, which
`real/AsIfReal/Machine/Places.lean` proves.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ExpWays AsIf.Machine.Math64.HyperWays

/-! ### `as_if_expm1_cr` -/

noncomputable abbrev Hyper.expm1Callees : Callees :=
  [Math64.expm1_guess Calls64.asif_m64_expm1_guess,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Expm1 (X64.cfg [Math64.regs Calls64.asif_m64_expm1_guess,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_expm1_cr 300

theorem expm1 {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ Hyper.expm1Callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_expm1_cr Calls64.as_if_expm1_cr) := by
  refine X64.fn_of Expm1.prog_eq Expm1.checks (l := Hyper.expm1Callees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 52 &&& 0x7ff#64) 969#64 =
    BitVec.ult (mag x) 0x3c90000000000000#64 from small52 x (by decide)]
  simp only [not_above]
  refine ⟨fun a => expm1_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
  · exact expm1_way hp a (by rw [b, c]; rfl)
  · exact outside_x86 (expm1_out a (by rw [b, c]; rfl))
  · exact outside_x86 (expm1_out a (by rw [b]; rfl))

/-! ### `as_if_cosh_cr` -/

noncomputable abbrev Hyper.coshCallees : Callees :=
  [Math64.cosh_dd Calls64.asif_m64_cosh_dd,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.exp_far Calls64.asif_m64_exp_far,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Cosh (X64.cfg [Math64.regs Calls64.asif_m64_cosh_dd,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_exp_far,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_cosh_cr 300

theorem cosh {E : Env} {Ab : State → Prop} (pl : Places)
    (h : ∀ d ∈ Hyper.coshCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_cosh_cr Calls64.as_if_cosh_cr) := by
  refine X64.fn_of Cosh.prog_eq Cosh.checks (l := Hyper.coshCallees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 54 &&& 0x1ff#64) 249#64 =
    BitVec.ult (mag x) 0x3e40000000000000#64 from small54 x (by decide)]
  simp only [not_above]
  refine ⟨fun a => cosh_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
  · exact cosh_far hp a b ((Bool.not_eq_true' _).mp c)
  · exact cosh_near pl hp a b ((Bool.not_eq_false' _).mp c)
  · exact large_way (cosh_large a b) rfl

/-! ### `as_if_sinh_cr` -/

noncomputable abbrev Hyper.sinhCallees : Callees :=
  [Math64.sinh_dd Calls64.asif_m64_sinh_dd,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.exp_far Calls64.asif_m64_exp_far,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Sinh (X64.cfg [Math64.regs Calls64.asif_m64_sinh_dd,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_exp_far,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_sinh_cr 300

theorem sinh {E : Env} {Ab : State → Prop} (pl : Places)
    (h : ∀ d ∈ Hyper.sinhCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_sinh_cr Calls64.as_if_sinh_cr) := by
  refine X64.fn_of Sinh.prog_eq Sinh.checks (l := Hyper.sinhCallees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 52 &&& 0x7ff#64) 997#64 =
    BitVec.ult (mag x) 0x3e50000000000000#64 from small52 x (by decide)]
  simp only [not_above]
  refine ⟨fun a => sinh_small a, fun a => ⟨fun b => ⟨fun c => ?_, fun c => ?_⟩, fun b => ?_⟩⟩
  · exact sinh_far hp (sign_mask ..) a b ((Bool.not_eq_true' _).mp c)
  · exact sinh_near pl hp (sign_mask ..) a b ((Bool.not_eq_false' _).mp c)
  · exact large_way (sinh_large a b) (sign_add x (by decide))

/-! ### `as_if_tanh_cr` -/

noncomputable abbrev Hyper.tanhCallees : Callees :=
  [Math64.tanh_dd Calls64.asif_m64_tanh_dd,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.hyper_near Calls64.asif_m64_hyper_near]

lift_program Tanh (X64.cfg [Math64.regs Calls64.asif_m64_tanh_dd,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_hyper_near])
  Calls64.as_if_tanh_cr 300

theorem tanh {E : Env} {Ab : State → Prop} (pl : Places)
    (h : ∀ d ∈ Hyper.tanhCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_tanh_cr Calls64.as_if_tanh_cr) := by
  refine X64.fn_of Tanh.prog_eq Tanh.checks (l := Hyper.tanhCallees) h ?_
  machine_goal [x]
  rw [show BitVec.ult (x >>> 54 &&& 0x1ff#64) 249#64 =
    BitVec.ult (mag x) 0x3e40000000000000#64 from small54 x (by decide)]
  simp only [not_above]
  refine ⟨fun a => tanh_small a, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩
  · exact large_way (tanh_large a ((Bool.not_eq_true' _).mp b)) (sign_add x (by decide))
  · exact tanh_near pl hp (sign_mask ..) a ((Bool.not_eq_false' _).mp b)

end AsIf.X86.Machine64
