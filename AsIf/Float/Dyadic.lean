import AsIf.Float.Directed

/-!
Encode the greatest finite magnitude below an exact dyadic bound. A
strict bound owns no point on the boundary. We only use strict bounds
when the numerator is positive. The `split` computation needs a highest
set bit and one shift with a sticky bit; no search or division by a
non-power of two.
-/

namespace AsIf.Dyadic
open Grid

def mant (n i : Nat) := (if i/n = 0 then 0 else n) + i%n
def shift (n i : Nat) := i/n - 1

theorem fields (n i : Nat) : value n i = mant n i * 2^shift n i := rfl

private theorem encoding {n e m : Nat} (hn : 0 < n) (hi : m < 2*n)
    (lo : e = 0 ∨ n ≤ m) :
    value n (n*e + m) = m * 2^e ∧ spacing n (n*e + m) = 2^e := by
  by_cases small : m < n
  · have eq : e = 0 := by omega
    simp [value, spacing, eq, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  · have h : n*e + m = n*(e+1) + (m-n) := by rw [Nat.mul_succ]; omega
    have rem : m-n < n := by omega
    simp [h, value, spacing, Nat.mul_add_div hn, Nat.div_eq_of_lt rem,
      Nat.mod_eq_of_lt rem, Nat.add_sub_of_le (show n ≤ m by omega)]

/-- Truncate `z * 2^a / 2^b` to an unbounded grid with `p` fraction
bits. The Boolean records whether any nonzero bit was discarded. -/
def split (p z a b : Nat) : Nat × Bool :=
  if z = 0 then (0, false) else
  let e := z.log2 + a - (b+p)
  let m := z * 2^a / 2^(b+e)
  (2^p * e + m, decide (z * 2^a % 2^(b+e) ≠ 0))

theorem split_spec (p z a b : Nat) :
    let (k, sticky) := split p z a b
    value (2^p) k * 2^b ≤ z * 2^a ∧
    z * 2^a < value (2^p) (k+1) * 2^b ∧
    (sticky = false ↔ value (2^p) k * 2^b = z * 2^a) := by
  have hn : 0 < 2^p := Nat.pow_pos (by decide)
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  by_cases hz : z = 0
  · have h := increasing hn (show 0 < 1 by decide)
    have h0 : value (2^p) 0 = 0 := by simp [value]
    rw [h0] at h
    simp [split, hz, h0, Nat.mul_pos h hb]
  let e := z.log2 + a - (b+p)
  let m := z * 2^a / 2^(b+e)
  have pos : 0 < 2^(b+e) := Nat.pow_pos (by decide)
  have hi : m < 2 * 2^p := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := z))
      (Nat.pow_pos (n := a) (by decide : 0 < 2))
    rw [← Nat.pow_add] at h
    rw [← Nat.pow_succ', ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  have lo : e = 0 ∨ 2^p ≤ m := by
    by_cases eq : e = 0
    · exact Or.inl eq
    apply Or.inr
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [← Nat.pow_add, show p + (b+e) = z.log2 + a by unfold e at *; omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hz)
  obtain ⟨v, s⟩ := encoding hn hi lo
  simp only [split, ite_eq_right hz]
  change value (2^p) (2^p*e+m) * 2^b ≤ _ ∧
    _ < value (2^p) (2^p*e+m+1) * 2^b ∧
    (decide (z*2^a % 2^(b+e) ≠ 0) = false ↔ value (2^p) (2^p*e+m) * 2^b = _)
  rw [step hn, v, s, ← Nat.succ_mul, Nat.mul_assoc, Nat.mul_assoc,
    Nat.mul_comm (2^e), ← Nat.pow_add]
  have h := Nat.lt_mul_div_succ (z*2^a) pos
  rw [Nat.mul_comm (2^(b+e))] at h
  refine ⟨Nat.div_mul_le_self .., h, ?_⟩
  have eq := Nat.div_add_mod (z*2^a) (2^(b+e))
  rw [Nat.mul_comm (2^(b+e))] at eq
  simp only [decide_eq_false_iff_not, ne_eq, m]
  omega

/-- Clamp *after* subtracting a unit for an exact, excluded boundary. -/
def encode (p last z a b : Nat) (strict : Bool) :=
  let (k, sticky) := split p z a b
  min last (if strict && !sticky then k-1 else k)

/-- Evaluate the shifted quotient without first materializing a wide
integer. The bound `w` is the storage width of the numerator. -/
def align (w z a b : Nat) : Nat × Bool :=
  if b ≤ a then (z <<< (a-b), false)
  else if w ≤ b-a then (0, decide (z ≠ 0))
  else
    let m := z >>> (b-a)
    (m, decide (m <<< (b-a) ≠ z))

/-- Whenever the normalizer calls for a left shift, the shift count is
at most the number of fraction bits and the shifted integer fits the
significand. All other shifts are explicitly guarded by `w`. -/
theorem align_left (p z a b : Nat) :
    let e := z.log2 + a - (b+p)
    b+e ≤ a → a-(b+e) ≤ p ∧ z <<< (a-(b+e)) < 2^(p+1) := by
  dsimp only
  intro h
  refine ⟨by omega, ?_⟩
  rw [Nat.shiftLeft_eq]
  have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := z))
    (Nat.pow_pos (n := a-(b + (z.log2 + a - (b+p)))) (by decide : 0 < 2))
  rw [← Nat.pow_add] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))

/-- Restoring the truncated quotient by shifting it back left cannot
overflow the input width. -/
theorem align_right {w z : Nat} (hz : z < 2^w) (r : Nat) :
    (z >>> r) <<< r < 2^w := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) hz

theorem align_spec {w z : Nat} (hz : z < 2^w) (a b : Nat) :
    align w z a b = (z * 2^a / 2^b, decide (z * 2^a % 2^b ≠ 0)) := by
  have ha : 0 < 2^a := Nat.pow_pos (by decide)
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  unfold align
  split
  · rename_i h
    have eq : z * 2^a = (z <<< (a-b)) * 2^b := by
      rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel h]
    simp [eq, Nat.mul_div_cancel _ hb]
  rename_i h
  have eq : 2^b = 2^(b-a) * 2^a := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [eq, Nat.mul_div_mul_right _ _ ha, Nat.mul_mod_mul_right]
  split
  · rename_i large
    have small := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) large)
    simp [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, Nat.mul_eq_zero]
  · have iff : (z / 2^(b-a)) * 2^(b-a) = z ↔ z % 2^(b-a) = 0 := by
      have := Nat.div_add_mod z (2^(b-a))
      rw [Nat.mul_comm] at this
      omega
    simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ne_eq, iff, Nat.mul_eq_zero]

def fast (w p last z a b : Nat) (strict : Bool) :=
  if z = 0 then 0 else
  let e := z.log2 + a - (b+p)
  let (m, sticky) := align w z a (b+e)
  min last ((e <<< p) + m - (strict && !sticky).toNat)

theorem fast_eq {w z : Nat} (hz : z < 2^w) (p last a b : Nat) (strict : Bool) :
    fast w p last z a b strict = encode p last z a b strict := by
  by_cases h : z = 0
  · cases strict <;> simp [h, fast, encode, split]
  simp only [fast, encode, split, ite_eq_right h, align_spec hz, Nat.shiftLeft_eq,
    Nat.mul_comm _ (2^p)]
  cases strict <;> simp [Bool.toNat]
  split <;> rfl

theorem aligned_size {w z : Nat} (hz : z < 2^w) (p a b : Nat) :
    let e := z.log2 + a - (b+p)
    (align w z a (b+e)).1 < 2^(p+1) := by
  dsimp only
  rw [align_spec hz]
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := z))
    (Nat.pow_pos (n := a) (by decide : 0 < 2))
  rw [← Nat.pow_add] at h ⊢
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- Conservative bound for both binary32 and binary64 encoders. A
128-bit temporary is used even before saturation to a finite code. -/
theorem packed_size {w z p a : Nat} (hw : w ≤ 128) (hz : z < 2^w)
    (hp : p ≤ 52) (ha : a ≤ 4096) (b : Nat) :
    let e := z.log2 + a - (b+p)
    e ≤ 4223 ∧ (e <<< p) + (align w z a (b+e)).1 < 2^65 := by
  let e := z.log2 + a - (b+p)
  have log : z.log2 < 128 := by
    by_cases z0 : z = 0
    · rw [z0]; decide
    · exact (Nat.log2_lt z0).mpr
        (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hw))
  have he : e ≤ 4223 := by unfold e; omega
  have hi : e <<< p ≤ 4223 * 2^52 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul he (Nat.pow_le_pow_right (by decide) hp)
  have lo : (align w z a (b+e)).1 < 2^53 := Nat.lt_of_lt_of_le
    (aligned_size hz p a b) (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨he, Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hi lo) (by decide)⟩

theorem no_borrow {w z : Nat} (hz : z < 2^w) (p a b : Nat) (nz : z ≠ 0) :
    let e := z.log2 + a - (b+p)
    (align w z a (b+e)).2 = false → 0 < (align w z a (b+e)).1 := by
  dsimp only
  rw [align_spec hz]
  simp only [decide_eq_false_iff_not, ne_eq]
  have h := Nat.div_add_mod (z*2^a) (2^(b+(z.log2+a-(b+p))))
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero nz) (Nat.pow_pos (n := a) (by decide : 0 < 2))
  intro exactPoint
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq, Nat.mul_zero] at h
  omega

theorem limited (p last z a b : Nat) (strict : Bool) :
    encode p last z a b strict ≤ last :=
  Nat.min_le_left ..

theorem encode_iff {last x : Nat} (p z a b : Nat) (strict : Bool)
    (ok : strict = true → 0 < z) (hx : x ≤ last) :
    x ≤ encode p last z a b strict ↔
      value (2^p) x * 2^b < z * 2^a ∨
      (value (2^p) x * 2^b = z * 2^a ∧ strict = false) := by
  have inc {i j} (h : i < j) :
      value (2^p) i * 2^b < value (2^p) j * 2^b :=
    Nat.mul_lt_mul_of_pos_right (increasing (Nat.pow_pos (by decide)) h)
      (Nat.pow_pos (by decide))
  have spec := split_spec p z a b
  unfold encode
  cases found : split p z a b with
  | mk k sticky =>
    rw [found] at spec
    dsimp only at spec
    simp only [Nat.le_min, hx, true_and]
    rcases Nat.lt_trichotomy x k with lt | eq | gt
    · have := inc lt
      split <;> omega
    · subst x
      have nz : strict = true → sticky = false → 0 < k := by
        intro hs exactPoint
        have h := Nat.mul_pos (ok hs) (Nat.pow_pos (n := a) (by decide : 0 < 2))
        have eqv := spec.2.2.mp exactPoint
        by_cases h0 : k = 0
        · rw [h0, show value (2^p) 0 = 0 by simp [value], Nat.zero_mul] at eqv
          omega
        · omega
      cases strict <;> cases sticky <;> simp_all <;> omega
    · have le := Nat.mul_le_mul_right (2^b)
        (monotone (n := 2^p) (Nat.pow_pos (by decide)) (show k+1 ≤ x by omega))
      split <;> omega

end AsIf.Dyadic
