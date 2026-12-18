import AsIf.Float.Round
import AsIf.Float.Dyadic

/-!
Connect the integer grid to binary interchange encodings.
`p` counts stored fraction bits. Units are 2^(1-bias-p). With an
all-ones exponent the zero fraction is infinity. For deciding overflow
only, the grid places the next power of two at that code.
-/

namespace AsIf.Format
open Grid AsIf.Dyadic

structure Binary (f : Format) (p bias : Nat) : Prop where
  digits : f.n = 2^p
  unit : f.q+1 = bias+p
  last : f.inf = f.n * (2*bias+1)
  room : p+1 < bias
  sign : f.sign = f.inf + f.n
  width : ∃ e, 2*bias+2 = 2^e

namespace Binary

theorem half : Binary .binary16 10 15 := by
  constructor <;> first | decide | exact ⟨5, rfl⟩
theorem bfloat : Binary .bfloat16 7 127 := by
  constructor <;> first | decide | exact ⟨8, rfl⟩
theorem single : Binary .binary32 23 127 := by
  constructor <;> first | decide | exact ⟨8, rfl⟩
theorem double : Binary .binary64 52 1023 := by
  constructor <;> first | decide | exact ⟨11, rfl⟩

variable {f : Format} {p bias d : Nat}

theorem bits (h : Binary f p bias) : ∃ e, f.sign = 2^(p+e) := by
  obtain ⟨e, he⟩ := h.width
  exact ⟨e, by rw [h.sign, h.last, ← Nat.mul_succ, h.digits, Nat.pow_add, ← he]⟩

theorem even (h : Binary f p bias) : 2 ∣ f.n := by
  cases p with
  | zero => have := f.precision; rw [h.digits, Nat.pow_zero] at this; omega
  | succ p => exact ⟨2^p, by rw [h.digits, Nat.pow_succ']⟩

/-- The parity used by the decision procedure really is the least
significant bit of the significand, also at the normal/subnormal seam. -/
theorem parity (h : Binary f p bias) (i : Nat) : mant f.n i % 2 = i % 2 := by
  unfold mant
  split
  · rw [Nat.zero_add, Nat.mod_mod_of_dvd _ h.even]
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h.even, Nat.zero_add,
      Nat.mod_mod, Nat.mod_mod_of_dvd _ h.even]

theorem virtual (h : Binary f p bias) :
    value f.n f.inf = 2^(p+2*bias) := by
  rw [h.last, Nat.mul_succ, (encoding f.nt (by have := f.nt; omega)
    (.inr (Nat.le_refl _))).1, h.digits, Nat.pow_add]

theorem maximum (h : Binary f p bias) :
    value f.n f.last = (2*2^p-1) * 2^(2*bias-1) := by
  have hf : f.last = f.n*(2*bias-1)+(2*f.n-1) := by
    have := f.nt
    have := h.room
    have eq := Nat.mul_succ f.n (2*bias-1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)] at eq
    rw [Format.last, h.last, Nat.mul_succ]
    omega
  rw [hf, (encoding f.nt (by have := f.nt; omega)
    (.inr (by have := f.nt; omega))).1, h.digits]

/-- For nonnegative magnitudes z/d the exact midpoint above the
maximum finite value belongs to infinity (ties to even). -/
theorem overflow (h : Binary f p bias) (hd : 0 < d) (z : Nat) :
    round f d z = f.inf ↔
      d * ((2*2^p-1) * 2^(2*bias-1) + 2^(p+2*bias)) ≤ 2*z := by
  have ⟨bound, cut⟩ := round_correct f hd z
  have last := f.endpoint
  have even : f.inf % 2 = 0 := Nat.mod_eq_zero_of_dvd (by
    rw [h.last]; exact Nat.dvd_mul_right_of_dvd h.even _)
  have odd : f.last % 2 = 1 := by omega
  rw [show round f d z = f.inf ↔ f.last < round f d z by omega,
    cut _ (by omega), Above, last, h.maximum, h.virtual, Nat.mul_add]
  omega

theorem to_zero (f : Format) (hd : 0 < d) (z : Nat) :
    round f d z = 0 ↔ 2*z ≤ d := by
  have zero : value f.n 0 = 0 := by simp [value]
  have one : value f.n 1 = 1 := by
    rw [show 1 = 0+1 by rfl, step f.nt, zero]
    simp [spacing]
  have cut := (round_correct f hd z).2 0 f.pos
  rw [Above, zero, one, Nat.mul_zero, Nat.mul_one] at cut
  omega

/-- Away from overflow the finite result has least error over the
entire finite grid. Any distinct tied point has odd significand. -/
theorem nearest (h : Binary f p bias) (hd : 0 < d) (z : Nat)
    (small : 2*z < d * ((2*2^p-1)*2^(2*bias-1) + 2^(p+2*bias))) :
    let g i := d * value f.n i
    let k := round f d z
    k < f.inf ∧ ∀ j, j < f.inf → j ≠ k →
      distance z (g k) < distance z (g j) ∨
      (distance z (g k) = distance z (g j) ∧
        mant f.n k % 2 = 0 ∧ mant f.n j % 2 = 1) := by
  have above := (not_congr (h.overflow hd z)).mpr (Nat.not_le.mpr small)
  refine ⟨Nat.lt_of_le_of_ne (round_correct f hd z).1 above, fun j hj ne => ?_⟩
  rw [h.parity, h.parity]
  exact round_optimal f hd z j (Nat.le_of_lt hj) ne

end Binary
end AsIf.Format
