import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Hyper

/-!
The functions behind `expm1`, `cosh`, `sinh` and `tanh` in the image for x86-64 Linux. A callee is a
hypothesis: `Hyper.NAMECallees` lists them.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64 AsIf.Machine.Math64.Hyper
open AsIf.Machine.Math64.PowerRound

/-! ### The exponential in steps of `ln 2/128` -/

abbrev Hyper.partsCallees : Callees :=
  [Math64.exp_core Calls64.asif_m64_exp_core]
lift_program ExpParts (X64.cfg Hyper.partsCallees) Calls64.asif_m64_exp_parts 100

theorem exp_parts {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.partsCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.exp_parts Calls64.asif_m64_exp_parts) := by
  refine X64.fn_of ExpParts.prog_eq ExpParts.checks h ?_
  machine_goal [x]
  have t := (Places.exp_steps hp).1
  rw [exp_parts_eq (t.i32.1 ▸ Sym.lo_up _)]
  exact ⟨index_lt, rfl, rfl, rfl, BitVec.isLt _⟩

abbrev Hyper.ddCallees : Callees :=
  [Math64.exp_parts Calls64.asif_m64_exp_parts]
lift_program ExpDd (X64.cfg Hyper.ddCallees) Calls64.asif_m64_exp_dd 100

theorem exp_dd {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.ddCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.exp_dd Calls64.asif_m64_exp_dd) := by
  refine X64.fn_of ExpDd.prog_eq ExpDd.checks h ?_
  machine_goal [x]
  refine ⟨hp, ?_⟩
  rw [scale_eq]
  exact ⟨rfl, rfl⟩

abbrev Hyper.farCallees : Callees :=
  [Math64.exp_parts Calls64.asif_m64_exp_parts,
    Math64.dd_code Calls64.asif_m64_dd_code]
lift_program ExpFar (X64.cfg Hyper.farCallees) Calls64.asif_m64_exp_far 200

theorem exp_far {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.farCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.exp_far Calls64.asif_m64_exp_far) := by
  refine X64.fn_of ExpFar.prog_eq ExpFar.checks h ?_
  machine_goal [x, d]
  obtain ⟨hx, hd⟩ := hp
  refine ⟨hx, ?_⟩
  have n := exp_far_numbers hx
  have pre := exp_far_pre hx hd
  rw [exp_far_eq]
  intro x1 x2 w3 x5 x7 u8 x9 u10 x11 x12
  have n5 : isNaN64 x5 = false := n.1
  have n7 : isNaN64 x7 = false := n.2
  have e : (x12 &&& 255#64 &&& (x11 &&& 255#64 &&& (x9 &&& 255#64) &&& 255#64) &&& 255#64 == 1#64) =
      (deq x5 x7 && BitVec.slt w3 1023#32) := by
    simp only [x12, x11, x9, and_or_and _ _ _ _
      (show 0xffffffffffffff00#64 &&& 255#64 = 0#64 from rfl),
      bit64_byte, n5, n7, deq_flags n5 n7]
    cases dlt x5 x7 <;> cases dlt x7 x5 <;> cases BitVec.slt w3 1023#32 <;> rfl
  rw [e]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [show (deq (farU x) (farV x) && _) = true from c]
    exact ⟨n5, rfl, rfl, BitVec.isLt _⟩
  · rw [show (deq (farU x) (farV x) && _) = false from c]
    exact ⟨pre, rfl, rfl, BitVec.isLt _⟩

/-! ### `exp(x) - 1` -/

lift_program Expm1Ratio (X64.cfg []) Calls64.asif_m64_expm1_ratio 200

theorem expm1_ratio {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.expm1_ratio Calls64.asif_m64_expm1_ratio) := by
  refine X64.fn_of Expm1Ratio.prog_eq Expm1Ratio.checks nofun ?_
  machine_goal [x]
  unfold asif_m64_expm1_ratio asif_m64_two_prod asif_m64_fast_two_sum
  dsimp only
  rw [Math64.Trig.flip_sub (b := dmul (dmul x x) 0x3fc5555555555555#64)
    (Math64.Trig.ne_minus0 (Math64.Trig.dmul_plus (square_plus x) (by decide)))]
  refine ⟨?_, ?_⟩ <;> machine_norm

abbrev Hyper.coreCallees : Callees :=
  [Math64.expm1_ratio Calls64.asif_m64_expm1_ratio,
    Math64.exp_parts Calls64.asif_m64_exp_parts]
lift_program Expm1Core (X64.cfg Hyper.coreCallees) Calls64.asif_m64_expm1_core 200

theorem expm1_core {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.coreCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.expm1_core Calls64.asif_m64_expm1_core) := by
  refine X64.fn_of Expm1Core.prog_eq Expm1Core.checks h ?_
  machine_goal [x]
  rw [not_above]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c := (Bool.not_eq_true' _).mp c
    refine ⟨hp, ?_⟩
    simp only [asif_m64_expm1_core, c, Bool.cond_false, asif_m64_two_sum, asif_m64_fast_two_sum,
      minus_one, ← scale_eq]
    generalize (asif_m64_exp_parts x).p.hi = r
    generalize (asif_m64_exp_parts x).p.lo = l
    generalize up ((asif_m64_exp_parts x).k + 1023#32) <<< 52 = t
    refine ⟨?_, ?_⟩ <;> machine_norm
  · have c := (Bool.not_eq_false' _).mp c
    simp only [asif_m64_expm1_core, c, Bool.cond_true, asif_m64_dd_norm, asif_m64_dd_mul_d,
      asif_m64_two_prod, asif_m64_fast_two_sum]
    refine ⟨?_, ?_⟩ <;> machine_norm

abbrev Hyper.guessCallees : Callees :=
  [Math64.expm1_core Calls64.asif_m64_expm1_core,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.exp_far Calls64.asif_m64_exp_far]
lift_program Expm1Guess (X64.cfg Hyper.guessCallees) Calls64.asif_m64_expm1_guess 200

theorem expm1_guess {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.guessCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.expm1_guess Calls64.asif_m64_expm1_guess) := by
  refine X64.fn_of Expm1Guess.prog_eq Expm1Guess.checks h ?_
  machine_goal [x]
  have w : In x (Places.within 0x4087500000000000) := hp.le _ (by decide)
  refine ⟨fun c => ?_, fun c => ⟨w, ?_⟩⟩
  · rw [guess_far c]
    exact ⟨w, rfl, rfl, BitVec.isLt _⟩
  · have pre := guess_pre hp c
    rw [guess_near c, not_above]
    have s (b : Bool) : BitVec.slt (0#64 - bit64 b) 0#64 = b := by cases b <;> rfl
    rw [s]
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have a := (Bool.not_eq_true' _).mp a
      have pre := pre false
      rw [a]
      exact ⟨pre, rfl, rfl, BitVec.isLt _⟩
    · have a := (Bool.not_eq_false' _).mp a
      have pre := pre true
      rw [a]
      exact ⟨pre, rfl, rfl, BitVec.isLt _⟩

/-! ### The pairs of `cosh`, `sinh` and `tanh` -/

abbrev Hyper.coshDdCallees : Callees :=
  [Math64.exp_dd Calls64.asif_m64_exp_dd]
lift_program CoshDd (X64.cfg Hyper.coshDdCallees) Calls64.asif_m64_cosh_dd 200

theorem cosh_dd {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.coshDdCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.cosh_dd Calls64.asif_m64_cosh_dd) := by
  refine X64.fn_of CoshDd.prog_eq CoshDd.checks h ?_
  machine_goal [a]
  refine ⟨hp, ?_⟩
  simp only [asif_m64_cosh_dd, asif_m64_dd_add, asif_m64_dd_div, asif_m64_two_sum]
  refine ⟨?_, ?_⟩ <;> machine_norm

abbrev Hyper.sinhDdCallees : Callees :=
  [Math64.expm1_core Calls64.asif_m64_expm1_core]
lift_program SinhDd (X64.cfg Hyper.sinhDdCallees) Calls64.asif_m64_sinh_dd 200

theorem sinh_dd {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.sinhDdCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.sinh_dd Calls64.asif_m64_sinh_dd) := by
  refine X64.fn_of SinhDd.prog_eq SinhDd.checks h ?_
  machine_goal [a]
  refine ⟨hp, ?_⟩
  simp only [asif_m64_sinh_dd, asif_m64_dd_add, asif_m64_dd_div, asif_m64_two_sum,
    flip_const (b := 0x3ff0000000000000#64)]
  refine ⟨?_, ?_⟩ <;> machine_norm

lift_program TanhDd (X64.cfg Hyper.sinhDdCallees) Calls64.asif_m64_tanh_dd 200

theorem tanh_dd {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Hyper.sinhDdCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.tanh_dd Calls64.asif_m64_tanh_dd) := by
  refine X64.fn_of TanhDd.prog_eq TanhDd.checks h ?_
  machine_goal [a]
  refine ⟨twice hp, ?_⟩
  simp only [asif_m64_tanh_dd, asif_m64_dd_add, asif_m64_dd_div, asif_m64_two_sum,
    flip_const (b := 0x4000000000000000#64)]
  refine ⟨?_, ?_⟩ <;> machine_norm

/-! ### The slow path -/

lift_program HyperNear (X64.cfg [Math64.regs Calls64.asif_m64_hyper_above])
  Calls64.asif_m64_hyper_near 200

theorem hyper_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    X64.Fn E Ab (Math64.hyper_near Calls64.asif_m64_hyper_near) := by
  refine X64.fn_of HyperNear.prog_eq HyperNear.checks
    (l := [Math64.hyper_above Calls64.asif_m64_hyper_above]) (List.forall_mem_singleton.2 h) ?_
  machine_goal [kind, u, c]
  obtain ⟨z, e⟩ := mid_parts c
  extract_lets x1 x2 x3 x4 w5 w6
  have m : x2 + 1#64 = midM c := (midM_eq c).symm
  exact hyper_near_way hp rfl rfl (by rw [z, ← m]) (by rw [e, ← m])

end AsIf.X86.Machine64
