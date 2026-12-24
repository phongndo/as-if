import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Atan
import AsIf.X86.Math64.Cbrt

/-! The functions behind the arc tangents in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

lift_program AtanUnit (X64.cfg []) Calls64.asif_m64_atan_unit 100

/-- The table of `atan_unit` in the image. -/
theorem atan_table {i : W} (h : i.toNat ≤ 128) :
    X64.rodata.get 8 (up (i <<< 4) + 0x9460#64) = get (get ASIF_M64_ATAN i) 0#32 ∧
      X64.rodata.get 8 (up (i <<< 4) + 0x9468#64) = get (get ASIF_M64_ATAN i) 1#32 :=
  index_cases (P := fun i =>
      X64.rodata.get 8 (up (i <<< 4) + 0x9460#64) = get (get ASIF_M64_ATAN i) 0#32 ∧
        X64.rodata.get 8 (up (i <<< 4) + 0x9468#64) = get (get ASIF_M64_ATAN i) 1#32)
    128 h (by decide +kernel)

theorem atan_unit {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.atan_unit Calls64.asif_m64_atan_unit) := by
  refine X64.fn_of AtanUnit.prog_eq AtanUnit.checks nofun ?_
  machine_goal [h, l]
  have := In.of_finite (Places.FiniteDD.hi hp)
  extract_lets x1 x2 x3 x4 x5 x6 w7 x8
  have e : w7 = atanIndex x1 <<< 4 := by rw [← atanIndex_word]
  obtain ⟨t0, t1⟩ := atan_table (atanIndex_le x1)
  rw [← e] at t0 t1
  change x8 = _ at t0
  refine ⟨by num64_range, by num64_range, by num64_range, ?_⟩
  have src : asif_m64_atan_unit ⟨h, l⟩ = atanUnit ⟨h, l⟩
    (get (get ASIF_M64_ATAN (atanIndex x1)) 0#32)
    (get (get ASIF_M64_ATAN (atanIndex x1)) 1#32) := rfl
  rw [t0, t1, src]
  generalize get (get ASIF_M64_ATAN (atanIndex x1)) 0#32 = u
  generalize get (get ASIF_M64_ATAN (atanIndex x1)) 1#32 = v
  simp +zetaDelta only [atanUnit, asif_m64_two_prod, asif_m64_fast_two_sum, asif_m64_dd_div]
  simp only [machine_simp, machine_float]

/-- The quarter turns in the image. -/
theorem turn_table {i : W} (h : i.toNat ≤ 3) :
    X64.rodata.get 8 (up (i <<< 4) + 0x9420#64) = get (get ASIF_M64_ATAN_TURN i) 0#32 ∧
      X64.rodata.get 8 (up (i <<< 4) + 0x9428#64) = get (get ASIF_M64_ATAN_TURN i) 1#32 :=
  index_cases (P := fun i =>
      X64.rodata.get 8 (up (i <<< 4) + 0x9420#64) = get (get ASIF_M64_ATAN_TURN i) 0#32 ∧
        X64.rodata.get 8 (up (i <<< 4) + 0x9428#64) = get (get ASIF_M64_ATAN_TURN i) 1#32)
    3 h (by decide +kernel)

lift_program AtanLeg (X64.cfg []) Calls64.asif_m64_atan_leg 100

theorem atan_leg {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.atan_leg Calls64.asif_m64_atan_leg) := by
  refine X64.fn_of AtanLeg.prog_eq AtanLeg.checks nofun ?_
  machine_goal [v]
  simp only [asif_m64_atan_leg, asif_m64_two_prod, asif_m64_fast_two_sum, asif_m64_dd_sqrt]
  simp only [machine_simp, machine_float]

lift_program AtanHalfTurns (X64.cfg []) Calls64.asif_m64_atan_half_turns 100

theorem atan_half_turns {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.atan_half_turns Calls64.asif_m64_atan_half_turns) := by
  refine X64.fn_of AtanHalfTurns.prog_eq AtanHalfTurns.checks nofun ?_
  machine_goal [h, l]
  simp only [asif_m64_atan_half_turns, asif_m64_two_prod, asif_m64_dd_mul]
  simp only [machine_simp, machine_float]

abbrev atanCallees : Callees := [Math64.atan_unit Calls64.asif_m64_atan_unit]

theorem atanCalls {E : Env} {Ab : State → Prop} : ∀ d ∈ atanCallees, X64.Fn E Ab d := by
  intro d hd
  cases List.mem_singleton.mp hd
  exact atan_unit

theorem turn_has {i : W} (h : i.toNat ≤ 3) :
    X64.rodata.Has 8 (up (i <<< 4) + 0x9420#64) ∧
      X64.rodata.Has 8 (up (i <<< 4) + 0x9428#64) := by
  have := In.of_nat32 (Nat.zero_le _) h
  constructor <;> num64_range

lift_program AtanCore (X64.cfg atanCallees) Calls64.asif_m64_atan_core 200

theorem atan_core {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.atan_core Calls64.asif_m64_atan_core) := by
  refine X64.fn_of AtanCore.prog_eq AtanCore.checks atanCalls ?_
  machine_goal [yh, yl, xh, xl, left]
  have fin : Places.FiniteDD _ := hp
  clear hp
  rw [atan_core_eq, atan_above, Bool.not_not]
  simp only [same_steep, quarter_shift, quarter_steep]
  unfold atanQuotient at fin ⊢
  cases s : dlt xh yh
  all_goals
    obtain ⟨t0, t1⟩ := turn_table (atanQuarter_le (dlt xh yh) (lo left))
    obtain ⟨u0, u1⟩ := turn_has (atanQuarter_le (dlt xh yh) (lo left))
    rw [s] at t0 t1 u0 u1
    generalize get (get ASIF_M64_ATAN_TURN _) 0#32 = a0 at t0 ⊢
    generalize get (get ASIF_M64_ATAN_TURN _) 1#32 = a1 at t1 ⊢
    generalize (bit _ == lo left) = b
    cases b
    all_goals
      simp only [s, branch_true, branch_false, t0, t1, u0, u1, atanTurn,
        asif_m64_dd_div, asif_m64_fast_two_sum, machine_simp, machine_float] at fin ⊢
      exact fin

lift_program AtanWord (X64.cfg atanCallees) Calls64.asif_m64_atan_word 200

theorem atan_word {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.atan_word Calls64.asif_m64_atan_word) := by
  refine X64.fn_of AtanWord.prog_eq AtanWord.checks atanCalls ?_
  machine_goal [v]
  have fin := wordQuotient_finite hp
  rw [atan_word_eq]
  simp only [atan_above, atan_mask]
  unfold wordQuotient at fin ⊢
  cases c : dlt 0x3ff0000000000000#64 v
  all_goals
    simp only [c, branch_true, branch_false, atanTurn, asif_m64_dd_div,
      asif_m64_fast_two_sum, machine_simp, machine_float] at fin ⊢
    exact fin

abbrev tinyCallees : Callees :=
  [Math64.normalize Calls64.asif_m64_normalize, Math64.dd_code Calls64.asif_m64_dd_code]

lift_program AtanpiTiny (X64.cfg tinyCallees) Calls64.asif_m64_atanpi_tiny 200

theorem atanpi_tiny {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.dd_code Calls64.asif_m64_dd_code)) :
    X64.Fn E Ab (Math64.atanpi_tiny Calls64.asif_m64_atanpi_tiny) := by
  refine X64.fn_of AtanpiTiny.prog_eq AtanpiTiny.checks ?_ ?_
  · intro d hd
    simp only [tinyCallees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact normalize.fn
    · exact h
  machine_goal [u]
  obtain ⟨h0, h1⟩ : 0 < u.toNat ∧ u.toNat < 0x7ff0000000000000 := hp
  obtain ⟨-, m1, e1, -⟩ := normalize_eq h0 h1
  have fin := Places.atanpi_tiny m1
  have t := tiny_exponent e1
  refine ⟨⟨h0, by omega⟩, ?_⟩
  simp only [asif_m64_atanpi_tiny, asif_m64_dd_mul_d, asif_m64_two_prod, i2d_word,
    machine_simp, machine_float] at fin t ⊢
  exact ⟨⟨fin.hi, fin.lo, t⟩, BitVec.isLt _⟩

lift_program Atan2Near (X64.cfg [Math64.regs Calls64.asif_m64_atan2_above])
  Calls64.asif_m64_atan2_near 200

theorem atan2_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.atan2_above Calls64.asif_m64_atan2_above)) :
    X64.Fn E Ab (Math64.atan2_near Calls64.asif_m64_atan2_near) := by
  refine X64.fn_of (l := [Math64.atan2_above Calls64.asif_m64_atan2_above]) Atan2Near.prog_eq
    Atan2Near.checks (fun d hd => by cases List.mem_singleton.mp hd; exact h) ?_
  machine_goal [m, d, k, left, c]
  obtain ⟨e, l⟩ := near_limit (atan2_near_eq m d (lo k) (lo left) c)
    (Math64.atan2_above_mono ..) hp
  extract_lets x1 x2 x3 w4 w5 x6 w7
  rw [show w5 = _ from neg_x86 (lo k), show x6 = midArg c from midArg_x86 rfl,
    show w7 = _ from midBits_10_x86 rfl]
  exact ⟨e, (BitVec.add_comm ..).trans l.symm⟩

lift_program AtanpiNear (X64.cfg [Math64.regs Calls64.asif_m64_atanpi_above])
  Calls64.asif_m64_atanpi_near 200

theorem atanpi_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.atanpi_above Calls64.asif_m64_atanpi_above)) :
    X64.Fn E Ab (Math64.atanpi_near Calls64.asif_m64_atanpi_near) := by
  refine X64.fn_of (l := [Math64.atanpi_above Calls64.asif_m64_atanpi_above]) AtanpiNear.prog_eq
    AtanpiNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, c]
  obtain ⟨e, l⟩ := near_limit (atanpi_near_eq u c) (Math64.atanpi_above_mono ..) hp
  extract_lets x1 x2 x3 x4 x5 w6 w7 x8 w9
  rw [show x8 = midArg c from midArg_x86 rfl,
    show w9 = _ from midBits_10_x86 rfl]
  exact ⟨e, (BitVec.add_comm ..).trans l.symm⟩

end AsIf.X86.Machine64
