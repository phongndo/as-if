import AsIf.Math64.Hypot
import AsIf.Math64.Definedness
import AsIf.Math64.Defined.Hypot

/-!
C defines every operation that `hypot` of `kernels/math64/hypot.h` executes, for every pair of
words. The shifts are by `2d ≤ 52` and by the highest bit of a sum below `2^109`. No conversion from
binary64 to an integer occurs, so nothing is needed about the guess.
-/

namespace AsIf.Math64

namespace DefinedHypot
open Definedness

theorem sum {m n d : W64} (hd : d.toNat ≤ 26) : asif_m64_hypot_sum_defined m n d = true := by
  have e : (2#64 * d).toNat = 2 * d.toNat := Hypot.twice (by omega)
  unfold asif_m64_hypot_sum_defined
  dsimp only
  rw [blt_iff.mpr (by omega), blt_iff.mpr (by omega)]
  rfl

theorem above {t : Sradicand} (h : t.g.toNat < 64) (y : W64) :
    asif_m64_hypot_above_defined t y = true := blt_iff.mpr h

theorem search {t : Sradicand} (h : t.g.toNat < 64) : asif_m64_hypot_search_defined t = true :=
  loopD_true (fun _ => True) trivial fun _ _ _ _ => ⟨above h _, trivial⟩

/-- The shift by `g` stays small, for any significands of finite numbers. -/
theorem shift {m n d : W64} (hm : m.toNat < 2^53) (hn : n.toNat < 2^53) (hd : d.toNat ≤ 26) :
    (asif_m64_hypot_sum m n d).g.toNat < 64 := by
  obtain ⟨p, -, g⟩ := Hypot.sum_parts hm hn hd
  have := Hypot.square_lt hm
  have := Hypot.square_lt hn
  have := Nat.div_le_self (2*n.toNat * (2*n.toNat)) (2^(2*d.toNat))
  omega

end DefinedHypot
open DefinedHypot

/-- **`as_if_hypot_cr` executes no undefined operation**, for every pair of words. -/
theorem as_if_hypot_cr_is_defined (x y : W64) : as_if_hypot_cr_defined x y = true := by
  have hx : (x &&& 0x7fffffffffffffff#64).toNat < 2^63 := by
    rw [mag_eq]; exact Nat.mod_lt _ (by decide)
  have hy : (y &&& 0x7fffffffffffffff#64).toNat < 2^63 := by
    rw [mag_eq]; exact Nat.mod_lt _ (by decide)
  unfold as_if_hypot_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u at *
  generalize y &&& 0x7fffffffffffffff#64 = v at *
  obtain ⟨a, b, ea, eb, le⟩ : ∃ a b : W64, cond (BitVec.ult u v) v u = a ∧
      cond (BitVec.ult u v) u v = b ∧ b.toNat ≤ a.toNat := by
    rw [show BitVec.ult u v = decide (u.toNat < v.toNat) from BitVec.ult_eq_decide ..]
    by_cases c : u.toNat < v.toNat
    · rw [decide_eq_true c]; exact ⟨v, u, rfl, rfl, Nat.le_of_lt c⟩
    · rw [decide_eq_false c]; exact ⟨u, v, rfl, rfl, Nat.le_of_not_lt c⟩
  rw [ea, eb]
  cases below : BitVec.ule 0x7ff0000000000000#64 a
  case true => rfl
  have ha : a.toNat < Widen.D.inf := by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not] at below
    exact Nat.lt_of_not_le below
  obtain ⟨m, i, em, vm, -⟩ := Parts.parts a
  obtain ⟨n, j, en, vn, -⟩ := Parts.parts b
  have hm : m.toNat < 2^53 := by rw [vm]; exact (Parts.part_bounds ha).1
  have hn : n.toNat < 2^53 := by rw [vn]; exact (Parts.part_bounds (Nat.lt_of_le_of_lt le ha)).1
  rw [em, en]
  dsimp only
  cases far : (BitVec.ult 26#64 (i - j) || b == 0#64)
  case true => rfl
  have hd : (i - j).toNat ≤ 26 := by
    rw [Bool.or_eq_false_iff, BitVec.ult_eq_decide, decide_eq_false_iff_not] at far
    exact Nat.le_of_not_lt far.1
  have g := shift hm hn hd
  simp only [sum hd, search g, above g, Bool.cond_self, Bool.and_self]

end AsIf.Math64
