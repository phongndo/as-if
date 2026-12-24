import AsIf.GPU.PTX64.Math64.Bisect
import AsIf.GPU.PTX64.Specs

/-! **The PTX text of `asif_m64_round_even` computes the Lean definition**, for
all words. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Exact

/-- The tests of the shift counts, for a count from 74 to 127. -/
theorem count {s : W64} (h : 74 ≤ s.toNat ∧ s.toNat < 128) :
    BitVec.slt (lo s) 64#32 = false ∧ BitVec.ult (lo s) 64#32 = false ∧
      BitVec.ult (lo s - 64#32) 64#32 = true ∧ BitVec.slt (lo s - 1#32) 64#32 = false ∧
      BitVec.ult (lo s - 1#32) 64#32 = false ∧ BitVec.ult (lo s - 65#32) 64#32 = true ∧
      (s - 64#64).toNat % 64 = s.toNat - 64 ∧
      (s - 65#64).toNat % 64 = (s - 1#64).toNat % 64 := by
  have key : ∀ k < 128, 74 ≤ k → BitVec.slt (lo (BitVec.ofNat 64 k)) 64#32 = false ∧
      BitVec.ult (lo (BitVec.ofNat 64 k)) 64#32 = false ∧
      BitVec.ult (lo (BitVec.ofNat 64 k) - 64#32) 64#32 = true ∧
      BitVec.slt (lo (BitVec.ofNat 64 k) - 1#32) 64#32 = false ∧
      BitVec.ult (lo (BitVec.ofNat 64 k) - 1#32) 64#32 = false ∧
      BitVec.ult (lo (BitVec.ofNat 64 k) - 65#32) 64#32 = true ∧
      (BitVec.ofNat 64 k - 64#64).toNat % 64 = k - 64 ∧
      (BitVec.ofNat 64 k - 65#64).toNat % 64 = (BitVec.ofNat 64 k - 1#64).toNat % 64 := by
    decide +kernel
  have := key s.toNat h.2 h.1
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The test for a half, after the two comparisons. -/
theorem tie {a b z v : Bool} (h : (!(b && a) || z) = v) : (false || a && b && !z) = !v := by
  revert h; cases a <;> cases b <;> cases z <;> cases v <;> decide

end Exact

ptx_lift asif_m64_round_even

theorem roundEven {W : World} : Fulfils W Lib.asif_m64_round_even Specs.asif_m64_round_even := by
  ptx_start asif_m64_round_even [] [l, h, e]
  intro x1
  refine ⟨fun t => ?_, fun t => (Math64.Exact.round_even_big rfl t).symm⟩
  have b : 74 ≤ x1.toNat ∧ x1.toNat < 128 := Math64.Exact.amount_range t
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := Exact.count b
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  simp only [Bool.cond_true, Bool.cond_false]
  have m : x1.toNat % 128 = x1.toNat := Nat.mod_eq_of_lt b.2
  have d : decide (x1.toNat < 64) = false := decide_eq_false (by omega)
  have d1 : decide ((x1 - 1#64).toNat % 128 < 64) = false := decide_eq_false (by
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega)
  have z : ∀ a : W64, a <<< x1.toNat = 0#64 := fun a => BitVec.shiftLeft_eq_zero (by omega)
  have q := Math64.Exact.round_even_of (l := l) (h := h) (e := e) (s := x1)
    (q := h >>> (x1.toNat - 64)) (r1 := h - h >>> (x1.toNat - 64) <<< (x1.toNat - 64) -
      bit64 (BitVec.ult l 0#64)) (r0 := l - 0#64) (h1 := 1#64 <<< ((x1 - 1#64).toNat % 64))
    (h0 := 0#64) rfl t (by rw [m, shrLo_eq, d, Bool.cond_false]) (by rw [m, z])
    (by rw [m, z, shlHi_eq, d, Bool.cond_false]) (by rw [d1, Bool.cond_false])
    (by rw [d1, Bool.cond_false]) rfl
  rw [Bisect.below_words]
  refine ⟨fun u => ?_, fun u => ⟨fun v => ?_, fun v => ?_⟩⟩
  · rw [q, u]; rfl
  · rw [q, u, Exact.tie v]; exact (Math64.Exact.cap_stay _).symm
  · rw [q, u, Exact.tie v]; rfl

end AsIf.GPU.PTX64.Machine64
