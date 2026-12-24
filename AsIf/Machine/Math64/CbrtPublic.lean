import AsIf.Machine.Proof
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.CbrtSearch
import AsIf.Machine.Math64.Public
import AsIf.Math64.Fma

/-!
What the proofs of `as_if_cbrt_cr` on both machines share: the test of a root as the machines compute
it, and the function in the names of `machine_goal`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- The result of the proof in `CbrtSearch` is the one of the contract. -/
theorem search_result (c : Call) {m : W64} :
    (fun k => CbrtSearch.result k [m]) = fun k => (cbrtSearch c).f k [m] := by
  funext k
  dsimp only [CbrtSearch.result, cbrtSearch]
  exact congrArg asif_m64_cbrt_search (rfl : [m].getD 0 0 = m)

theorem cubeHi_eq (t : W64) : CbrtSearch.cubeHi t =
    mulhu (mulhu t t) t + bit64 (carryOut (mulhu t t * t) (mulhu (t * t) t) false) := by
  unfold CbrtSearch.cubeHi
  dsimp only
  rw [carry_zero]
  rfl

/-- The test of the root `y`, on x86-64. -/
theorem above_x86 (m y : W64) {t : W64} (ht : t = 2#64 * y - 1#64) :
    borrowOut (mulhu (mulhu t t) t + bit64 (carryOut (mulhu t t * t) (mulhu (t * t) t) false))
      (m >>> 21) (BitVec.ult (mulhu t t * t + mulhu (t * t) t) (m <<< 43)) =
      (asif_m64_cbrt_above m y != 0) := by
  have b : ∀ c : Bool, (bit64 c != 0#64) = c := by decide
  rw [← CbrtSearch.above_borrow m y ht, ← cubeHi_eq]
  show _ = (Tr.eval .borrow _ _ (bit64 _) != 0#64)
  rw [borrow_bit, b]
  rfl

/-- The test of the root `y`, on AArch64. -/
theorem above_arm (m y : W64) {t : W64} (ht : t = 2#64 * y - 1#64) :
    borrowOut (mulhu (mulhu t t) t + bit64 (carryOut (mulhu t (t * t)) (mulhu t t * t) false))
      (m >>> 21) (BitVec.ult (mulhu t (t * t) + mulhu t t * t) (m <<< 43)) =
      (asif_m64_cbrt_above m y != 0) := by
  rw [← above_x86 m y ht, carryOut_comm, BitVec.add_comm (mulhu t (t * t)),
    show mulhu t (t * t) = mulhu (t * t) t from CbrtSearch.mulhu_comm ..]

theorem twice (y : W64) : y <<< 1 - 1#64 = 2#64 * y - 1#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl
theorem twice_next (y : W64) : y <<< 1 + 1#64 = 2#64 * (y + 1#64) - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega
theorem twice_next' (y : W64) : y + y + 1#64 = 2#64 * (y + 1#64) - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The test for a positive finite number, on x86-64. -/
theorem number_x86 {u : W64} : BitVec.ult (u - 1#64) 0x7fefffffffffffff#64 = true ↔
    0 < u.toNat ∧ u.toNat < 0x7ff0000000000000 := by
  have l := u.isLt
  rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_sub]
  change (2^64 - 1 + u.toNat) % 2^64 < 0x7fefffffffffffff ↔ _
  omega

/-- The test for a positive finite number, on AArch64. -/
theorem number_arm {u : W64} :
    (BitVec.ult u 0x7ff0000000000000#64 && !(u == 0#64)) = true ↔
      0 < u.toNat ∧ u.toNat < 0x7ff0000000000000 := by
  rw [Bool.and_eq_true, BitVec.ult, decide_eq_true_iff, Bool.not_eq_true', beq_eq_false_iff_ne,
    Ne, ← BitVec.toNat_inj]
  change _ < 0x7ff0000000000000 ∧ ¬ u.toNat = 0 ↔ _
  omega

/-- `as_if_cbrt_cr` for a number, with the choice of the root as one condition. -/
theorem cbrt_number {x : W64} (h : 0 < (x &&& 0x7fffffffffffffff#64).toNat ∧
    (x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000) :
    let n := asif_m64_normalize (x &&& 0x7fffffffffffffff#64)
    let m := n.m <<< (n.e % 3#64).toNat
    let y := asif_m64_cbrt_guess n.m (n.e % 3#64)
    as_if_cbrt_cr x = (x &&& 0x8000000000000000#64) + (n.e / 3#64 + 664#64) <<< 52 +
      cond (BitVec.ult y 0x40000000000000#64 && (asif_m64_cbrt_above m y != 0) &&
        !(asif_m64_cbrt_above m (y + 1#64) != 0)) y (asif_m64_cbrt_search m) := by
  intro n m y
  unfold as_if_cbrt_cr
  dsimp only
  rw [Fma.special_word.mpr h, Bool.cond_false, Bool.cond_not]
  rfl

theorem cbrt_special {x : W64} (h : ¬ (0 < (x &&& 0x7fffffffffffffff#64).toNat ∧
    (x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000)) : as_if_cbrt_cr x = dadd x x := by
  rw [← Fma.special_word, Bool.not_eq_false] at h
  unfold as_if_cbrt_cr
  dsimp only
  rw [h, Bool.cond_true]

end AsIf.Machine.Math64
