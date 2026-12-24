import AsIf.Machine.Math64.CbrtPublic
import AsIf.AArch64.Math64.Cbrt
import AsIf.AArch64.Math64.CbrtSearch

/-!
**The bytes of `as_if_cbrt_cr` in the image for AArch64 macOS compute the Lean definition**, for all
words.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

theorem cbrtSearch {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.cbrtSearch Calls64.asif_m64_cbrt_search) := by
  intro s args pc r a p
  match args, a with
  | [m], a =>
    have h := CbrtSearch.implements E Ab s [m] pc r a p
    rw [Math64.search_result Calls64.asif_m64_cbrt_search] at h
    exact h

def cbrtCallees : Callees :=
  [Math64.normalize Calls64.asif_m64_normalize, Math64.cbrtGuess Calls64.asif_m64_cbrt_guess,
    Math64.cbrtSearch Calls64.asif_m64_cbrt_search]

lift_program Cbrt (A64.cfg cbrtCallees) Calls64.as_if_cbrt_cr 300

theorem cbrt {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.unary' as_if_cbrt_cr Calls64.as_if_cbrt_cr) := by
  refine A64.fn₀_of Cbrt.prog_eq Cbrt.checks ?_ ?_
  · intro d hd
    simp only [cbrtCallees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact normalize
    · exact cbrtGuess
    · exact cbrtSearch
  machine_goal [x]
  refine ⟨fun h => ?_, fun h => (Math64.cbrt_special fun g => ?_).symm⟩
  case refine_2 => rw [Math64.number_arm.mpr g] at h; cases h
  have h := Math64.number_arm.mp h
  obtain ⟨m0, m1, -⟩ := normalize_eq h.1 h.2
  refine ⟨⟨h.1, by omega⟩, ?_⟩
  extract_lets m e u y
  have r : (e % 3#64).toNat ≤ 2 := by
    rw [BitVec.toNat_umod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have ur : u = m <<< (e % 3#64).toNat := by
    show m <<< _ = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨m0, m1, r⟩, ?_⟩
  have source : as_if_cbrt_cr x = (x &&& 0x8000000000000000#64) + (e / 3#64 + 664#64) <<< 52 +
      cond (BitVec.ult y 0x40000000000000#64 && (asif_m64_cbrt_above u y != 0) &&
        !(asif_m64_cbrt_above u (y + 1#64) != 0)) y (asif_m64_cbrt_search u) := by
    rw [ur]; exact Math64.cbrt_number h
  rw [source]
  have t0 := Math64.above_arm u y (Math64.twice y)
  have t1 := Math64.above_arm u (y + 1#64) (Math64.twice_next y)
  refine ⟨fun a => ?_, fun a => ?_⟩
  case refine_2 => rw [a]; machine_norm
  extract_lets
  refine ⟨fun b => ?_, fun b => ?_⟩
  case refine_2 => rw [a, t0.symm.trans b]; machine_norm
  extract_lets
  refine ⟨fun c => ?_, fun c => ?_⟩
  all_goals
    rw [a, t0.symm.trans b, t1.symm.trans c]; machine_norm

end AsIf.AArch64.Machine64
