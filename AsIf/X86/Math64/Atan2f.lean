import AsIf.Machine.Math64.Atan2f
import AsIf.Machine.Math64.AsinWays
import AsIf.X86.Math64.Atan
import AsIf.X86.Math64.AtanAbove

/-! The machine code of `atan2f` on x86-64. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

theorem base_table {i : W} (h : i.toNat ≤ 19) :
    X64.rodata.get 8 (up i <<< 3 + 0xa8b0#64) = get ASIF_M64_ATAN2_BASE i :=
  index_cases (P := fun i => X64.rodata.get 8 (up i <<< 3 + 0xa8b0#64) = get ASIF_M64_ATAN2_BASE i)
    19 h (by decide +kernel)

theorem base_has {i : W} (h : i.toNat ≤ 19) : X64.rodata.Has 8 (up i <<< 3 + 0xa8b0#64) := by
  have := In.of_nat32 (Nat.zero_le _) h
  num64_range

lift_program Atan2Fast (X64.cfg []) Calls64.asif_m64_atan2_fast 200

theorem atan2_fast {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.atan2_fast Calls64.asif_m64_atan2_fast) := by
  refine X64.fn_of Atan2Fast.prog_eq Atan2Fast.checks nofun ?_
  machine_goal [b, a, left]
  intro b1 x2 x3 w4 x5
  have src : asif_m64_atan2_fast b a (lo left) = fastSum x2 x3 (u32d (fastStep x2 x3))
      (get ASIF_M64_ATAN2_BASE (fastIndex (dlt a b) (lo left) (fastStep x2 x3)))
      (bit (dlt a b) == lo left) := atan2_fast_eq ..
  have e1 : b1 = dlt a b := (congrArg (!·) (atan_above b a)).trans (Bool.not_not _)
  have e4 : w4 = fastStep x2 x3 := by
    show (bit _ + bit _) + (bit _ + bit _) = _
    simp only [atan_above, Bool.not_not, fastStep_x86]
    unfold fastStep
    simp only [machine_float]
  have hi := fastStep_le x2 x3
  have t := base_table (fastIndex_le (dlt a b) hp hi)
  have u := base_has (fastIndex_le (dlt a b) hp hi)
  have x5e : x5 = dmul x3 (u32d (fastStep x2 x3)) := by
    show dmul x3 (i32d w4) = _
    rw [e4, step_i32d hi]
  clear_value x5 w4 b1
  subst e1 e4 x5e
  simp only [same_steep, fastIndex_x86, step_i32d hi, t, u, src]
  generalize get ASIF_M64_ATAN2_BASE _ = e, u32d (fastStep x2 x3) = c,
    (bit (dlt a b) == lo left) = s
  cases s
  all_goals
    simp only [branch_true, branch_false, fastSum, asif_m64_atan_series, machine_simp,
      machine_float]

lift_program Atan2Slow (X64.cfg [Math64.regs Calls64.asif_m64_atan2_above])
  Calls64.asif_m64_atan2_slow 200

theorem atan2_slow {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.atan2_above Calls64.asif_m64_atan2_above)) :
    X64.Fn E Ab (Math64.atan2_slow Calls64.asif_m64_atan2_slow) := by
  refine X64.fn_of (l := [Math64.atan2_above Calls64.asif_m64_atan2_above]) Atan2Slow.prog_eq
    Atan2Slow.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [b, a, left, c]
  have g := atan2_slow_goal hp
  simp only [mid24_x86]
  exact ⟨fun h => ⟨(g.yes h).1,
    (g.yes h).2, BitVec.isLt _⟩,
    fun h => ⟨g.no h, BitVec.isLt _⟩⟩

lift_program Atan2fCr (X64.cfg [Math64.regs Calls64.asif_m64_atan2_fast,
  Math64.regs Calls64.asif_m64_atan2_slow]) Calls64.as_if_atan2f_cr 300

theorem atan2f {E : Env} {Ab : State → Prop} (P : Places) :
    X64.Fn E Ab (Math64.atan2f_cr Calls64.as_if_atan2f_cr) := by
  refine X64.fn_of (l := [Math64.atan2_fast Calls64.asif_m64_atan2_fast,
    Math64.atan2_slow Calls64.asif_m64_atan2_slow]) Atan2fCr.prog_eq Atan2fCr.checks
    (List.forall_mem_cons.mpr ⟨atan2_fast,
      List.forall_mem_singleton.mpr (atan2_slow AtanAbove.atan2)⟩) ?_
  machine_goal [y, x]
  obtain ⟨b, hb⟩ : ∃ b, lo y &&& 0x7fffffff#32 = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, lo x &&& 0x7fffffff#32 = a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, BitVec.slt (lo x) 0#32 = s := ⟨_, rfl⟩
  simp only [fabsf, hb, ha, hs, special_x86, flags_x86, bit64_one, above_inf]
  have add : ∀ v : W, v &&& 0x7fffffff#32 = v → ∀ u : W64, lo u = lo y →
      (v &&& 0x7fffffff#32) + (lo u &&& 0x80000000#32) = v ||| lo y &&& 0x80000000#32 :=
    fun v h u e => by rw [e]; exact sign32_add _ v h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨fun g => ⟨(atan2f_nan hb ha hs h ((Bool.or_comm ..).trans g)).symm, BitVec.isLt _⟩,
      fun g => ?_⟩
    have edge := atan2f_edge hb ha hs h ((Bool.or_comm ..).trans g)
    refine ⟨fun c u e => ⟨?_, BitVec.isLt _⟩, fun c => ⟨fun z u e => ⟨?_, BitVec.isLt _⟩,
      fun z => ⟨fun i u e => ⟨?_, BitVec.isLt _⟩, fun i u e => ⟨?_, BitVec.isLt _⟩⟩⟩⟩
    · rw [edge, edge_both s c]; exact add _ (by cases s <;> rfl) u e
    · rw [edge, edge_axis s c (by rw [z]; rfl)]; exact add _ (by cases s <;> rfl) u e
    · rw [edge, edge_axis s c (by rw [i, Bool.or_true])]; exact add _ (by cases s <;> rfl) u e
    · rw [edge, edge_half s c (by rw [z, i]; rfl)]
      exact (BitVec.add_comm ..).trans (add 0x3fc90fdb#32 rfl u e)
  · have p := Bool.or_eq_false_iff.mp h
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := atan2f_range P (special_false p.1) (special_false p.2) s
    intro u6 e6 u7 _
    rw [sign32_mask e6]
    refine ⟨bit_le s, n1, n2, fun g => ⟨?_, BitVec.isLt _⟩, fun g => ⟨fun t => ?_, fun t => ?_⟩⟩
    · exact (BitVec.or_comm ..).trans (atan2f_equal hb ha hs h g).symm
    · rw [atan_above, Bool.not_eq_true'] at t
      obtain ⟨e, l⟩ := atan2f_near hb ha hs h g t hp
      exact ⟨n3, n4, e, l.symm, BitVec.isLt _⟩
    · rw [atan_above, Bool.not_eq_false'] at t
      refine ⟨n5, fun v same => ⟨?_, BitVec.isLt _⟩⟩
      have q : lo v = d2f (ddiv (f2d b) (f2d a) - 1#64) := by
        rcases same with q | ⟨-, q⟩
        · exact q.trans (Machine.lo_up _)
        · rw [Machine.lo_up] at q; exact absurd (q.symm.trans n6) (by decide)
      rw [q]
      exact (atan2f_tiny hb ha hs h g t).symm

end AsIf.X86.Machine64
