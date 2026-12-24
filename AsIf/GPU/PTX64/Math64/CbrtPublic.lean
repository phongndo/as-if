import AsIf.Machine.Math64.CbrtPublic
import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.CbrtSearch

/-!
**The PTX text of `as_if_cbrt_cr` computes the Lean definition**, for all words.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The sum of the result. -/
theorem cbrt_sum (s q y : W64) : q <<< 52 + s + y + 0x2980000000000000#64 =
    s + (q + 664#64) <<< 52 + y := by
  have h : (q + 664#64) <<< 52 = q <<< 52 + 0x2980000000000000#64 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
    rfl
  rw [h]
  generalize q <<< 52 = a
  generalize 0x2980000000000000#64 = c
  ac_rfl

theorem cbrt_from {r s q y z : W64} (h : r = s + (q + 664#64) <<< 52 + y) (k : z = y) :
    q <<< 52 + s + z + 0x2980000000000000#64 = r := by
  rw [h, k]
  exact cbrt_sum s q y

ptx_lift as_if_cbrt_cr

attribute [local irreducible] asif_m64_cbrt_search asif_m64_cbrt_above asif_m64_cbrt_guess
  asif_m64_normalize as_if_cbrt_cr in
theorem cbrt {W : World} (h : HasMath64 W) : Fulfils W Lib.as_if_cbrt_cr Specs.as_if_cbrt_cr := by
  ptx_start as_if_cbrt_cr [normalize, cbrtGuess h, cbrtSearch] [x]
  refine ⟨fun h => ?_, fun h => (Math64.cbrt_special fun g => ?_).symm⟩
  case refine_2 => rw [Math64.number_x86.mpr g] at h; cases h
  have h := Math64.number_x86.mp h
  obtain ⟨m0, m1, -⟩ := normalize_eq h.1 h.2
  refine ⟨⟨h.1, by omega⟩, ?_⟩
  extract_lets m e u y
  have r : (e % 3#64).toNat ≤ 2 := by
    rw [BitVec.toNat_umod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have ur : u = m <<< (e % 3#64).toNat := shl_fits (by omega)
  refine ⟨⟨m0, m1, r⟩, ?_⟩
  have source : as_if_cbrt_cr x = (x &&& 0x8000000000000000#64) + (e / 3#64 + 664#64) <<< 52 +
      cond (BitVec.ult y 0x40000000000000#64 && (asif_m64_cbrt_above u y != 0) &&
        !(asif_m64_cbrt_above u (y + 1#64) != 0)) y (asif_m64_cbrt_search u) := by
    rw [ur]; exact Math64.cbrt_number h
  have t0 := Math64.above_arm u y (Math64.twice y)
  have t1 := Math64.above_arm u (y + 1#64) (Math64.twice_next y)
  have goal := fun z => cbrt_from (z := z) source
  clear source
  refine ⟨fun a => ?_, fun a => ⟨trivial, goal _ ?_⟩⟩
  case refine_2 => rw [a]; machine_norm
  refine ⟨fun b => ⟨trivial, goal _ ?_⟩, fun b => ?_⟩
  case refine_1 => rw [a, borrow_from t0 b]; machine_norm
  refine ⟨fun c => goal _ ?_, fun c => ⟨trivial, goal _ ?_⟩⟩ <;>
    (rw [a, borrow_from t0 b, borrow_from t1 c]; machine_norm)

end AsIf.GPU.PTX64.Machine64
