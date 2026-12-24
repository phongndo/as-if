import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.ArcWays

/-! `as_if_asinh_cr`, `as_if_atanh_cr` and `as_if_acosh_cr` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ArcWays

/-- The functions that `as_if_asinh_cr` calls. -/
noncomputable abbrev Asinh.callees : Callees :=
  [Math64.asinh_core Calls64.asif_m64_asinh_core, Math64.normalize Calls64.asif_m64_normalize,
    Math64.ln Calls64.asif_m64_ln, Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.arc_near Calls64.asif_m64_arc_near]

lift_program Asinh (A64.cfg [Math64.regs Calls64.asif_m64_asinh_core,
  Math64.regs Calls64.asif_m64_normalize, Math64.regs Calls64.asif_m64_ln,
  Math64.regs Calls64.asif_m64_dd_near, Math64.regs Calls64.asif_m64_arc_near])
  Calls64.as_if_asinh_cr 300

theorem asinh {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Asinh.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_asinh_cr Calls64.as_if_asinh_cr) := by
  refine A64.fn_of Asinh.prog_eq Asinh.checks (l := Asinh.callees) h ?_
  machine_goal [x]
  obtain ⟨-, big, rest⟩ := guess_ways (asinh_eq · x) (arc_near_mono ..)
  dsimp only
  rw [field_7ff, field_3e5, field_427]
  simp only [field_3fe, lo_accuracy]
  refine ⟨fun p => ?_, fun p => big ((Bool.not_eq_false' _).mp p)⟩
  have p := (Bool.not_eq_true' _).mp p
  refine ⟨(rest p).1, fun q => ?_⟩
  have way := (rest p).2 q
  obtain ⟨b0, b1⟩ := between (a := 0x3e50000000000000) (by decide) p q
  have pos : 0 < (x &&& 0x7fffffffffffffff#64).toNat := by omega
  obtain ⟨small, normal⟩ := positive_normal pos b1
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have k1 := below k
    refine ⟨⟨b0, k1⟩, near_pre (Places.asinh_core
      (range_of_bits b0 (Nat.le_of_lt k1) (by decide))) _, ?_⟩
    rw [asinhR, k, Bool.cond_true] at way
    exact arc_end (F := fun c => c ||| x &&& 0x8000000000000000#64)
      (G := fun c => c ||| x &&& 0x8000000000000000#64)
      way hp small (fun _ => BitVec.or_comm ..) (fun _ => BitVec.or_comm ..)
  · have fin := ln_twice_finite pos b1
    rw [asinhR, k, Bool.cond_false, ln_twice_form] at way
    rw [ln_twice_form] at fin
    refine ⟨small, normal, near_pre fin _, ?_⟩
    exact arc_end (F := fun c => c ||| x &&& 0x8000000000000000#64)
      (G := fun c => c ||| x &&& 0x8000000000000000#64)
      way hp small (fun _ => BitVec.or_comm ..) (fun _ => BitVec.or_comm ..)

/-- The functions that `as_if_atanh_cr` calls. -/
noncomputable abbrev Atanh.callees : Callees :=
  [Math64.atanh_core Calls64.asif_m64_atanh_core, Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.arc_near Calls64.asif_m64_arc_near]

lift_program Atanh (A64.cfg [Math64.regs Calls64.asif_m64_atanh_core,
  Math64.regs Calls64.asif_m64_dd_near, Math64.regs Calls64.asif_m64_arc_near])
  Calls64.as_if_atanh_cr 300

theorem atanh {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Atanh.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_atanh_cr Calls64.as_if_atanh_cr) := by
  refine A64.fn_of Atanh.prog_eq Atanh.checks (l := Atanh.callees) h ?_
  machine_goal [x]
  obtain ⟨-, edge, rest⟩ := guess_ways (atanh_eq · x) (arc_near_mono ..)
  dsimp only
  rw [field_3ff, field_3e4]
  simp only [field_3fd, lo_accuracy]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have p := (Bool.not_eq_true' _).mp p
    refine ⟨(rest p).1, fun q => ?_⟩
    have way := (rest p).2 q
    obtain ⟨b0, b1⟩ := between (a := 0x3e40000000000000) (by decide) p q
    rw [atanhR] at way
    refine ⟨b1, near_pre (Places.atanh_core
      (range_of_bits (Nat.zero_le _) (Nat.le_pred_of_lt b1) (by decide))) _, ?_⟩
    exact arc_end (F := fun c => c ||| x &&& 0x8000000000000000#64)
      (G := fun c => c ||| x &&& 0x8000000000000000#64)
      way hp ⟨by omega, by omega⟩ (fun _ => BitVec.or_comm ..) (fun _ => BitVec.or_comm ..)
  · have edge := edge ((Bool.not_eq_false' _).mp p)
    exact edge


/-- The functions that `as_if_acosh_cr` calls. -/
noncomputable abbrev Acosh.callees : Callees :=
  [Math64.acosh_core Calls64.asif_m64_acosh_core, Math64.normalize Calls64.asif_m64_normalize,
    Math64.ln Calls64.asif_m64_ln, Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.arc_near Calls64.asif_m64_arc_near]

lift_program Acosh (A64.cfg [Math64.regs Calls64.asif_m64_acosh_core,
  Math64.regs Calls64.asif_m64_normalize, Math64.regs Calls64.asif_m64_ln,
  Math64.regs Calls64.asif_m64_dd_near, Math64.regs Calls64.asif_m64_arc_near])
  Calls64.as_if_acosh_cr 300

theorem acosh {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Acosh.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_acosh_cr Calls64.as_if_acosh_cr) := by
  refine A64.fn_of Acosh.prog_eq Acosh.checks (l := Acosh.callees) h ?_
  machine_goal [x]
  obtain ⟨-, edge, rest⟩ := guess_ways (acosh_eq · x) (arc_near_mono ..)
  dsimp only
  rw [top_427]
  simp only [lo_accuracy]
  rw [(acosh_test x).1]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have p := (Bool.not_eq_true' _).mp p
    have way := (rest p).2 rfl
    obtain ⟨b0, b1⟩ := (acosh_test x).2 p
    have pos : 0 < x.toNat := by omega
    obtain ⟨small, normal⟩ := positive_normal pos b1
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have k1 := below k
      have fin := Places.acosh_core (range_of_bits b0 (Nat.le_of_lt k1) (by decide))
      rw [acoshR, k, Bool.cond_true] at way
      exact ⟨⟨b0, k1⟩, near_pre fin _, arc_end_plain way hp small⟩
    · have fin := ln_twice_finite pos b1
      rw [acoshR, k, Bool.cond_false, ln_twice_form] at way
      rw [ln_twice_form] at fin
      exact ⟨small, normal, near_pre fin _, arc_end_plain way hp small⟩
  · have edge := edge ((Bool.not_eq_false' _).mp p)
    unfold asif_m64_acosh_special at edge
    refine Eq.trans ?_ edge
    cases k : x == 0x7ff0000000000000#64
    · rfl
    · rw [beq_iff_eq.mp k]

end AsIf.AArch64.Machine64
