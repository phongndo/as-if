import AsIf.Float.Ordered
import AsIf.Float.Dyadic

/-!
Division of two interchange words. The units of the finite numerator
and denominator cancel, so the numerator for rounding in subnormal units
is multiplied by 2^q. Invalid operations return the chosen NaN word.
The sign of a zero divisor is retained until after division.
-/

namespace AsIf.Division
open Grid Ordered AsIf.Dyadic

def divide (f : Format) (nan x y : Nat) : Nat :=
  let a := x % f.sign
  let b := y % f.sign
  let s := decide (f.sign ≤ x) ^^ decide (f.sign ≤ y)
  if f.inf < a ∨ f.inf < b ∨ (a = 0 ∧ b = 0) ∨ (a = f.inf ∧ b = f.inf) then nan
  else if a = f.inf ∨ b = 0 then f.pack s f.inf
  else if b = f.inf then f.pack s 0
  else f.pack s (round f (value f.n b) (value f.n a * 2^f.q))

def gt (f : Format) (x y : Nat) :=
  decide (0 < word f y ∧ word f y < word f x)

theorem positive {n i : Nat} (hn : 0 < n) (hi : 0 < i) : 0 < value n i := by
  simpa [value] using increasing hn hi

theorem mant_lt {n : Nat} (hn : 0 < n) (i : Nat) : mant n i < 2*n := by
  have := Nat.mod_lt i hn
  unfold mant
  split <;> omega

theorem normal {n i : Nat} (hn : 0 < n) (hi : n ≤ i) : n ≤ mant n i := by
  simp only [mant, ite_eq_right (Nat.ne_of_gt (Nat.div_pos hi hn))]
  omega

theorem midpoint (f : Format) (c : Nat) :
    value f.n c + value f.n (c+1) = (2 * mant f.n c + 1) * spacing f.n c := by
  rw [step f.nt, ← Nat.add_assoc, ← Nat.two_mul, fields, ← Nat.mul_assoc,
    Nat.succ_mul (2 * mant f.n c)]
  rfl

/-- The odd part of the midpoint of two adjacent normal values contains
more bits than the numerator's significand. Multiplying by the divisor
cannot remove that odd factor. The virtual overflow neighbor is allowed. -/
theorem no_tie (f : Format) {c y : Nat} (hc : f.n ≤ c) (hy : 0 < y) (x : Nat) :
    value f.n y * (value f.n c + value f.n (c+1)) ≠ 2 * (value f.n x * 2^f.q) := by
  intro eq
  have p : 0 < value f.n x := by
    have pos := Nat.mul_pos (positive f.nt hy) (Nat.lt_of_lt_of_le
      (positive f.nt (Nat.lt_of_lt_of_le f.nt hc))
      (Nat.le_add_right _ (value f.n (c+1))))
    rw [eq] at pos
    exact Nat.pos_of_ne_zero fun z => by simp [z] at pos
  let a := 2 * mant f.n c + 1
  have odd : a.Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, show a = 1 + 2 * mant f.n c by omega,
      Nat.gcd_add_mul_left_left, Nat.gcd_one_left]
  have dvd : a ∣ mant f.n x * 2^(shift f.n x + f.q + 1) := by
    rw [Nat.pow_succ', Nat.mul_left_comm, Nat.pow_add, ← Nat.mul_assoc (mant f.n x),
      ← fields, ← eq, midpoint]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
  have hi := mant_lt f.nt x
  have lo := normal f.nt hc
  have mp : 0 < mant f.n x := Nat.pos_of_ne_zero fun z => by rw [fields, z, Nat.zero_mul] at p; omega
  have := Nat.le_of_dvd mp ((odd.pow_right _).dvd_of_dvd_mul_right dvd)
  omega

def above (f : Format) (c x y : Nat) : Prop :=
  value f.n y * (value f.n c + value f.n (c+1)) < 2 * (value f.n x * 2^f.q)

instance (f : Format) (c x y : Nat) : Decidable (above f c x y) := by
  unfold above; infer_instance

theorem normal_gt {f : Format} {c y : Nat} (hc : f.n ≤ c) (hf : c < f.inf)
    (hy : 0 < y) (x : Nat) :
    c < round f (value f.n y) (value f.n x * 2^f.q) ↔ above f c x y := by
  rw [(round_correct f (positive f.nt hy) _).2 _ hf, Above, ← Nat.mul_add]
  simp [above, no_tie f hc hy x]

theorem gt_pack (f : Format) (s : Bool) {x y : Nat} (hx : x ≤ f.inf) (hy : y ≤ f.inf) :
    gt f (f.pack s x) y = decide (s = false ∧ y < x) := by
  change gt f (f.pack s x) (f.pack false y) = _
  rw [gt, word_pack f s hx, word_pack f false hy]
  cases s <;> simp [signed, zero] <;> omega

/-- A finite positive normal comparison constant. The two strict guards
also handle invalid zero/zero and infinity/infinity. -/
theorem source {f : Format} {c nan x y : Nat} (hc : f.n ≤ c) (hf : c < f.inf)
    (hn : f.inf < nan % f.sign) (s t : Bool) (hx : x < f.sign) (hy : y < f.sign) :
    gt f (divide f nan (f.pack s x) (f.pack t y)) c =
      decide (x ≤ f.inf ∧ y < f.inf ∧ (s ^^ t) = false ∧ (x = f.inf ∨ above f c x y)) := by
  have nan_gt : gt f nan c = false := by simp [gt, word_nan hn]
  have zero_gt : above f c 0 0 = False := by simp [above, value]
  have := f.pos
  simp only [divide, (Format.packed s hx).1, (Format.packed t hy).1,
    (Format.packed s hx).2, (Format.packed t hy).2]
  apply Bool.eq_iff_iff.mpr
  split
  · rw [nan_gt, decide_eq_true_eq]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have : x = 0 ∧ y = 0 := by omega
    simp [this.1, this.2, zero_gt] at h
    omega
  split
  · rw [gt_pack f _ (Nat.le_refl _) (Nat.le_of_lt hf), decide_eq_true_eq, decide_eq_true_eq]
    by_cases eq : x = f.inf
    · simp [eq, hf, show y < f.inf by omega]
    have pos := Nat.mul_pos (positive f.nt (show 0 < x by omega))
      (Nat.pow_pos (n := f.q) (by decide : 0 < 2))
    have h : above f c x y := by
      unfold above
      rw [show y = 0 by omega, show value f.n 0 = 0 by simp [value], Nat.zero_mul]
      omega
    simp [h, hf, show x ≤ f.inf by omega, show y < f.inf by omega]
  split
  · rw [gt_pack f _ (Nat.zero_le _) (Nat.le_of_lt hf), decide_eq_true_eq, decide_eq_true_eq]
    omega
  have yp : 0 < y := by omega
  rw [gt_pack f _ (round_correct f (positive f.nt yp) _).1 (Nat.le_of_lt hf),
    decide_eq_true_eq, decide_eq_true_eq, normal_gt hc hf yp]
  simp [show x ≤ f.inf by omega, show y < f.inf by omega, show x ≠ f.inf by omega]

end AsIf.Division
