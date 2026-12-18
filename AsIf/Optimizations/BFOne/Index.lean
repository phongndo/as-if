import AsIf.Optimizations.BFOne.Error
import AsIf.Optimizations.BFOne.Count

/-!
Represent finite nonzero BF16 magnitudes as odd integers times powers
of two on the least-subnormal grid. The allowed exponent for the odd
integer `2*i+1` runs from zero through `cap i` inclusive.
-/

namespace AsIf.BFOne.Census
open Grid AsIf.Dyadic

private theorem less {x y : Nat} : value 128 x < value 128 y ↔ x < y := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x y with l|e|g
    · exact l
    · subst y; omega
    · have := increasing (n := 128) (by decide) g; omega
  · exact increasing (by decide)

theorem inj {x y : Nat} (h : value 128 x = value 128 y) : x = y := by
  have a := @less x y
  have b := @less y x
  omega

theorem pos {x : Nat} : 0 < value 128 x ↔ 0 < x := @less 0 x

private theorem nonzero (i : Nat) : odd i ≠ 0 := by unfold odd; omega

private theorem impossible {x y e f : Nat} (lt : e < f)
    (eq : odd x * 2^e = odd y * 2^f) : False := by
  have decom : f = f-(e+1)+1+e := by omega
  rw [decom, Nat.pow_add _ _ e, ← Nat.mul_assoc] at eq
  have h := Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 2)) eq
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h
  unfold odd at h; omega

theorem unique {x y e f : Nat} (h : odd x * 2^e = odd y * 2^f) :
    x = y ∧ e = f := by
  rcases Nat.lt_trichotomy e f with lt|eq|gt
  · exact (impossible lt h).elim
  · subst f
    have := Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 2)) h
    unfold odd at *; omega
  · exact (impossible gt h.symm).elim

private theorem peel (m : Nat) (h : 0 < m) :
    ∃ i d, odd i ≤ m ∧ m = odd i * 2^d := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases even : m%2 = 0
    · obtain ⟨i,d,le,eq⟩ := ih (m/2) (by omega) (by omega)
      exact ⟨i, d+1, by omega, by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega⟩
    · exact ⟨m/2, 0, by unfold odd; omega, by rw [Nat.pow_zero, Nat.mul_one]; unfold odd; omega⟩

set_option exponentiation.threshold 512 in
theorem limit {i e : Nat} (hi : i < 128) :
    odd i * 2^e < value 128 0x7f80 ↔ e ≤ cap i := by
  have h := cap_range hi
  have lo := Nat.mul_le_mul_right (2^e) (Nat.log2_self_le (nonzero i))
  have up := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := odd i))
    (Nat.pow_pos (n := e) (by decide : 0 < 2))
  rw [← Nat.pow_add] at lo up
  change _ < 2^261 ↔ _
  constructor
  · intro lt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lo lt)
    unfold cap; omega
  · intro le
    exact Nat.lt_of_lt_of_le up (Nat.pow_le_pow_right (by decide) (by unfold cap at le; omega))

theorem recover {m : Nat} (lo : 0 < m) (hi : m < 0x7f80) :
    ∃ i e, i < 128 ∧ e ≤ cap i ∧ value 128 m = odd i * 2^e := by
  have p := pos.mpr lo
  rw [fields] at p
  have nz : 0 < mant 128 m := Nat.pos_of_ne_zero fun z => by simp [z] at p
  obtain ⟨i,d,b,eq⟩ := peel _ nz
  have h : i < 128 := by have := mant_bound m; unfold odd at b; omega
  have v : value 128 m = odd i * 2^(d + shift 128 m) := by
    rw [fields, eq, Nat.mul_assoc, Nat.pow_add]
  refine ⟨_,_,h,(limit h).mp ?_,v⟩
  rw [← v]; exact less.mpr hi

def index (i e : Nat) :=
  let d := min e (7 - (odd i).log2)
  128 * (e-d) + odd i * 2^d

theorem index_eq {i : Nat} (hi : i < 128) (e : Nat) :
    value 128 (index i e) = odd i * 2^e := by
  let d := min e (7 - (odd i).log2)
  have ub := cap_range hi
  have low : e-d = 0 ∨ 128 ≤ odd i * 2^d := by
    by_cases eq : e = d
    · exact .inl (by omega)
    have h := Nat.mul_le_mul_right (2^d) (Nat.log2_self_le (nonzero i))
    rw [← Nat.pow_add, show (odd i).log2 + d = 7 by unfold d at *; omega] at h
    exact .inr h
  have high : odd i * 2^d < 2*128 := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := odd i))
      (Nat.pow_pos (n := d) (by decide : 0 < 2))
    rw [← Nat.pow_add] at h
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide)
      (show (odd i).log2 + 1 + d ≤ 8 by unfold d; omega))
  rw [index, (encoding (by decide) high low).1, Nat.mul_assoc, ← Nat.pow_add,
    show d + (e-d) = e by unfold d; omega]

theorem index_lt {i e : Nat} (hi : i < 128) (he : e ≤ cap i) : index i e < 0x7f80 := by
  rw [← less, index_eq hi]; exact (limit hi).mpr he

theorem mid_eq (i : Nat) :
    mid i = odd (mant 128 i) * 2^(132 + shift 128 i) := by
  rw [mid, ulp, show 65536 * mant 128 i + 32768 = odd (mant 128 i) * 2^15 by
    unfold odd; omega, Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc]

theorem choices_eq {w : Nat} (lo : 149 ≤ w) :
    value 128 (choices w) = 2^(w-149) := by
  rw [choices]
  split
  · have h : 2^(w-149) < 128 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (show w-149 < 7 by omega)
    have h' := (encoding (by decide : 0 < 128)
      (Nat.lt_trans h (by decide : 128 < 2*128)) (.inl (rfl : 0 = 0))).1
    simpa using h'
  · rw [show 128*(w-155) = 128*(w-156) + 128 by omega,
      (encoding (by decide : 0 < 128) (by decide : 128 < 2 * 128)
        (e := w-156) (.inr (Nat.le_refl _))).1,
      show 128 = 2^7 by decide, ← Nat.pow_add, show 7 + (w-156) = w-149 by omega]

theorem choices_lt {w : Nat} (h : w < 386) : choices w < 0x7f80 := by
  rw [choices]; split
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-149 ≤ 6 by omega); omega
  · omega

theorem minimum {i m d : Nat} (p : 0 < m) (h : 2*(value 128 m * 2^133) * 2^d ≤ ulp i) :
    149+d ≤ 132 + shift 128 i := by
  have low : 2^134 ≤ 2*(value 128 m * 2^133) := by have := pos.mpr p; omega
  have big : 2^(134+d) ≤ 2^(117 + shift 128 i) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ low) h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp big
  omega

theorem choices_iff {i w d : Nat} (lo : 149+d ≤ w) (h : w = 132 + shift 128 i) (m : Nat) :
    2*(value 128 m * 2^133) * 2^d ≤ ulp i ↔ m ≤ choices (w-d) := by
  have u : ulp i = 2^(w-d-149) * 2^134 * 2^d := by
    rw [ulp, ← Nat.pow_add, ← Nat.pow_add, show 117 + shift 128 i = w-d-149+134+d by omega]
  rw [u, ← choices_eq (by omega : 149 ≤ w-d), Nat.mul_left_comm 2,
    show 2 * 2^133 = 2^134 by decide, ← Nat.not_lt, Nat.mul_lt_mul_right
      (Nat.pow_pos (by decide)), Nat.mul_lt_mul_right (by decide)]
  have := @less (choices (w-d)) m
  omega

end AsIf.BFOne.Census
