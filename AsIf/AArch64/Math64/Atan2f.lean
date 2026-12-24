import AsIf.Machine.Math64.Atan2f
import AsIf.Machine.Math64.AsinWays
import AsIf.AArch64.Math64.Atan
import AsIf.AArch64.Math64.AtanAbove

/-! The machine code of `atan2f` on AArch64. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

theorem base_table {i : W} (h : i.toNat ≤ 19) :
    A64.rodata.get 8 (up i <<< 3 + 0xa168#64) = get ASIF_M64_ATAN2_BASE i :=
  index_cases (P := fun i => A64.rodata.get 8 (up i <<< 3 + 0xa168#64) = get ASIF_M64_ATAN2_BASE i)
    19 h (by decide +kernel)

theorem base_has {i : W} (h : i.toNat ≤ 19) : A64.rodata.Has 8 (up i <<< 3 + 0xa168#64) := by
  have := In.of_nat32 (Nat.zero_le _) h
  num64_range

lift_program Atan2Fast (A64.cfg []) Calls64.asif_m64_atan2_fast 200

theorem atan2_fast {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.atan2_fast Calls64.asif_m64_atan2_fast) := by
  refine A64.fn_of Atan2Fast.prog_eq Atan2Fast.checks nofun ?_
  machine_goal [b, a, left]
  intro x1 x2 w3 x4 x5 x6 x7
  have src : asif_m64_atan2_fast b a (lo left) = fastSum x1 x2 (u32d (fastStep x1 x2))
      (get ASIF_M64_ATAN2_BASE (fastIndex (dlt a b) (lo left) (fastStep x1 x2)))
      (bit (dlt a b) == lo left) := atan2_fast_eq ..
  have e6 : lo x6 = fastStep x1 x2 := by
    refine (fastStep_arm ..).trans ?_
    unfold fastStep
    simp only [machine_float]
  have hi := fastStep_le x1 x2
  have t := base_table (fastIndex_le (dlt a b) hp hi)
  have u := base_has (fastIndex_le (dlt a b) hp hi)
  have x7e : x7 = dmul x2 (u32d (fastStep x1 x2)) := by
    show dmul x2 (u32d (lo x6)) = _
    rw [e6]
  clear_value x7 x6
  subst x7e
  rw [show w3 = (bif dlt a b then 2#32 else 0#32) + lo left from rfl]
  simp only [same_steep, e6, fastIndex_arm, t, u, src]
  generalize get ASIF_M64_ATAN2_BASE _ = e, u32d (fastStep x1 x2) = c,
    (bit (dlt a b) == lo left) = s
  cases s
  all_goals
    simp only [fastSum, asif_m64_atan_series, machine_simp, machine_float]

lift_program Atan2Slow (A64.cfg [Math64.regs Calls64.asif_m64_atan2_above])
  Calls64.asif_m64_atan2_slow 200

theorem atan2_slow {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.atan2_above Calls64.asif_m64_atan2_above)) :
    A64.Fn E Ab (Math64.atan2_slow Calls64.asif_m64_atan2_slow) := by
  refine A64.fn_of (l := [Math64.atan2_above Calls64.asif_m64_atan2_above]) Atan2Slow.prog_eq
    Atan2Slow.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [b, a, left, c]
  have g := atan2_slow_goal hp
  simp only [mid24_arm]
  exact ⟨fun h => ⟨(g.yes h).1,
    (BitVec.add_comm ..).trans (g.yes h).2, BitVec.isLt _⟩,
    fun h => ⟨g.no h, BitVec.isLt _⟩⟩

lift_program Atan2fCr (A64.cfg [Math64.regs Calls64.asif_m64_atan2_fast,
  Math64.regs Calls64.asif_m64_atan2_slow]) Calls64.as_if_atan2f_cr 300

theorem atan2f {E : Env} {Ab : State → Prop} (P : Places) :
    A64.Fn E Ab (Math64.atan2f_cr Calls64.as_if_atan2f_cr) := by
  refine A64.fn_of (l := [Math64.atan2_fast Calls64.asif_m64_atan2_fast,
    Math64.atan2_slow Calls64.asif_m64_atan2_slow]) Atan2fCr.prog_eq Atan2fCr.checks
    (List.forall_mem_cons.mpr ⟨atan2_fast,
      List.forall_mem_singleton.mpr (atan2_slow AtanAbove.atan2)⟩) ?_
  machine_goal [y, x]
  obtain ⟨b, hb⟩ : ∃ b, lo y &&& 0x7fffffff#32 = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, lo x &&& 0x7fffffff#32 = a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, BitVec.slt (lo x) 0#32 = s := ⟨_, rfl⟩
  simp only [mag_up, hb, ha, hs, special_arm, not_left32, up_beq, Bool.cond_not,
    show 0x7f800001#64 = up 0x7f800001#32 from rfl, show 0x7f800000#64 = up 0x7f800000#32 from rfl,
    show 0#64 = up 0#32 from rfl, up_ult, nan_arm]
  have add : ∀ v : W, v &&& 0x7fffffff#32 = v → ∀ u : W64, lo u = lo y →
      (v &&& 0x7fffffff#32) + (lo u &&& 0x80000000#32) = v ||| lo y &&& 0x80000000#32 :=
    fun v h u e => by rw [e]; exact sign32_add _ v h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have p := (Bool.and_eq_true _ _).mp h
    have p : special b = false ∧ special a = false :=
      ⟨(Bool.not_eq_true' _).mp p.2, (Bool.not_eq_true' _).mp p.1⟩
    have h := Bool.or_eq_false_iff.mpr p
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := atan2f_range P (special_false p.1) (special_false p.2) s
    refine ⟨bit_le s, n1, n2, fun g => ⟨?_, BitVec.isLt _⟩, fun g => ⟨fun t => ?_, fun t => ?_⟩⟩
    · exact (BitVec.or_comm ..).trans (atan2f_equal hb ha hs h g).symm
    · exact ⟨n5, n6, (BitVec.or_comm ..).trans (atan2f_tiny hb ha hs h g t).symm, BitVec.isLt _⟩
    · obtain ⟨e, l⟩ := atan2f_near hb ha hs h g t hp
      exact ⟨n3, n4, e, l.symm, BitVec.isLt _⟩
  · have h : (special b || special a) = true := by
      rw [Bool.or_comm, ← Bool.not_eq_false', Bool.not_or]; exact h
    refine ⟨fun g => ⟨(atan2f_nan hb ha hs h g).symm, BitVec.isLt _⟩, fun g => ?_⟩
    have edge := atan2f_edge hb ha hs h g
    refine ⟨fun c u e => ⟨?_, BitVec.isLt _⟩, fun c => ⟨fun z u e => ⟨?_, BitVec.isLt _⟩,
      fun z u e => ⟨?_, BitVec.isLt _⟩⟩⟩
    · rw [edge, edge_both s c]; exact add _ (by cases s <;> rfl) u e
    · rw [edge, edge_axis s c ((Bool.or_comm ..).trans z)]; exact add _ (by cases s <;> rfl) u e
    · rw [edge, edge_half s c ((Bool.or_comm ..).trans z)]
      exact (BitVec.add_comm ..).trans (add 0x3fc90fdb#32 rfl u e)

end AsIf.AArch64.Machine64
