import AsIf.Optimizations.DivideResidual

/-!
If the divisor has enough exponent headroom, form the half-ulp product
by subtracting from the exponent field. Keep the original divisor in
the FMA: the integer subtraction and FMA can then proceed independently.
For nonfinite divisors the FMA alone rules out a true decision, even
though exponent subtraction may produce an ordinary finite word.
-/

namespace AsIf.Division.Residual
open Grid Ordered Fused AsIf.Dyadic

variable {f : Format} {x y c m k r d t : Nat}

theorem lower_bits (f : Format) {b : Nat} (hs : k ≤ shift f.n b) :
    f.n*k ≤ b ∧ value f.n (b-f.n*k) * 2^k = value f.n b := by
  by_cases zero : k = 0
  · simp [zero]
  have le : f.n ≤ b := by
    have h : 0 < b / f.n := by unfold shift at hs; omega
    exact Nat.le_of_not_gt (fun lt => Nat.ne_of_gt h (Nat.div_eq_of_lt lt))
  have pre : f.n * shift f.n b + mant f.n b = b := by
    have h := Nat.div_pos le f.nt
    rw [shift, mant, ite_eq_right (Nat.ne_of_gt h), ← Nat.add_assoc, ← Nat.mul_succ,
      Nat.succ_eq_add_one,
      Nat.sub_add_cancel h, Nat.div_add_mod]
  have bound := Nat.mul_le_mul_left f.n hs
  have sub : b - f.n*k = f.n * (shift f.n b - k) + mant f.n b := by
    rw [Nat.mul_sub]; omega
  refine ⟨by omega, ?_⟩
  rw [sub, (encoding f.nt (mant_lt f.nt b) (.inr (normal f.nt le))).1, Nat.mul_assoc,
    Nat.pow_sub_mul_pow _ hs, ← fields]

theorem coefficient (h : Plan f c k m r d t) :
    value f.n m = value f.n c * 2^k := by
  have eq : value f.n c = mant f.n c * spacing f.n c := rfl
  rw [h.coeff.exact, eq, Nat.mul_right_comm _ (spacing f.n c),
    Nat.mul_assoc (mant f.n c), h.halfUlp, ← Nat.mul_assoc, Nat.mul_comm 2]

private theorem product_eq {a b i j : Nat} (ha : a < f.inf) (hb : b < f.inf)
    (hi : i < f.inf) (hj : j < f.inf)
    (eq : value f.n a * value f.n b = value f.n i * value f.n j) :
    (read f (f.pack true a)).mul (read f b) =
    (read f (f.pack true i)).mul (read f j) := by
  change (read f _).mul (read f (f.pack false b)) =
    (read f _).mul (read f (f.pack false j))
  rw [read_pack true (Nat.lt_trans ha f.room), read_pack false (Nat.lt_trans hb f.room),
    read_pack true (Nat.lt_trans hi f.room), read_pack false (Nat.lt_trans hj f.room)]
  have neg (v : Nat) : negative (-↑v) true = true := by
    apply Bool.eq_iff_iff.mpr; simp [negative]; omega
  simp only [Nat.not_lt.mpr (Nat.le_of_lt ha), Nat.ne_of_lt ha,
    Nat.not_lt.mpr (Nat.le_of_lt hb), Nat.ne_of_lt hb,
    Nat.not_lt.mpr (Nat.le_of_lt hi), Nat.ne_of_lt hi,
    Nat.not_lt.mpr (Nat.le_of_lt hj), Nat.ne_of_lt hj,
    ↓reduceIte, Bool.false_eq_true, Exact.mul, neg, Int.neg_mul, ← Int.natCast_mul, eq]
  simp [negative]; omega

/-- A threshold of any sign and magnitude is harmless in the comparison
when the original absolute divisor is infinity or NaN. -/
theorem nonfinite {nan : Nat} (hn : f.inf < nan % f.sign) (hc : 0 < c) (hf : c < f.inf)
    (hy : y < f.sign) (big : f.inf ≤ y) (a b : Nat) :
    gt f (fma f .nearest nan (read f (f.pack true c)) (read f y) (read f a)) b = false := by
  change gt _ (fma _ _ _ _ (read f (f.pack false y)) _) _ = _
  rw [fma, read_pack true (Nat.lt_trans hf f.room), read_pack false hy]
  have neg : negative (-↑(value f.n c)) true = true := by
    apply Bool.eq_iff_iff.mpr; simp [negative]; omega
  have val := positive f.nt hc
  have low : word f (f.pack true f.inf) = 1 := by
    rw [word_pack _ _ (Nat.le_refl _), signed, zero]; simp
  simp only [Nat.not_lt.mpr (Nat.le_of_lt hf), Nat.ne_of_lt hf, ↓reduceIte]
  rcases Nat.eq_or_lt_of_le big with e|g
  · subst y
    simp only [Nat.lt_irrefl, ↓reduceIte, Exact.mul, Int.neg_eq_zero,
      Int.natCast_eq_zero, Nat.ne_of_gt val, neg]
    cases read f a with
    | nan => simp [Exact.add, Exact.scale, write, gt, word_nan hn]
    | infinity s =>
      cases s <;> simp [Exact.add, Exact.scale, write, gt, word_nan hn, low] <;> omega
    | finite v s => simp [Exact.add, Exact.scale, write, gt, low]; omega
  · simp only [g, ↓reduceIte, Exact.mul]
    cases read f a <;> simp [Exact.add, write, gt, word_nan hn]

def direct (f : Format) (c k nan a b : Nat) :=
  gt f (fma f .nearest nan (read f (f.pack true c)) (read f b) (read f a)) (b-f.n*k)

theorem direct_eq (h : Plan f c k m r d t) {nan : Nat} (hn : f.inf < nan % f.sign)
    (hy : y < f.sign) (safe : k ≤ shift f.n y) (a : Nat) :
    direct f c k nan a y = test f m nan a (mul f nan y d) := by
  by_cases fin : y < f.inf
  · let j := y - f.n*k
    have hj : j < f.inf := Nat.lt_of_le_of_lt (Nat.sub_le ..) fin
    have eq := (lower_bits f safe).2
    have prod : value f.n y * value f.n d = 2^f.q * value f.n j := by
      change value f.n j * 2^k = _ at eq
      rw [← eq, ← h.down]; ac_rfl
    have down : mul f nan y d = j := by
      change mul _ _ (f.pack false y) d = _
      rw [mul_pack false fin h.downFinite, prod,
        round_exact f (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_of_lt hj)]
      rfl
    have coeff : value f.n c * value f.n y = value f.n m * value f.n j := by
      rw [coefficient h, ← eq]; unfold j; ac_rfl
    rw [direct, down, test, fma, fma, product_eq h.finite fin h.coeff.finite hj coeff]
  rw [direct, nonfinite hn (Nat.lt_of_lt_of_le f.nt h.normal) h.finite hy (by omega)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt fin) with eq|big
  · subst y
    have pos : 0 < value f.n d := by
      have := h.down
      apply Nat.pos_of_ne_zero
      intro z
      rw [z, Nat.zero_mul] at this
      exact Nat.ne_of_gt (Nat.pow_pos (by decide)) this.symm
    change false = test _ _ _ _ (mul f _ (f.pack false f.inf) _)
    rw [mul_inf false h.downFinite pos, test, gt, word_pack _ _ (Nat.le_refl _)]
    have := word_bound f (fma f .nearest nan (read f (f.pack true m))
      (read f (f.pack false f.inf)) (read f a))
    simp only [signed, Bool.false_eq_true, ↓reduceIte, zero, top] at *
    simp; omega
  · change false = test _ _ _ _ (mul f _ (f.pack false y) _)
    simp [mul_nan false hy big, test, gt, word_nan hn]

/-- A whole SIMD group may fall back to division when any divisor is
small. This theorem justifies every lane of a group passing the guard. -/
theorem guarded (hs : f.sign = 2^w) (h : Plan f c k m r d t) {n₀ n₁ : Nat}
    (h₀ : f.inf < n₀ % f.sign) (h₁ : f.inf < n₁ % f.sign) (x y : BitVec (w+1))
    (guard : t ≤ (absolute y).toNat) :
    gt f (fma f .nearest n₁ (read f (f.pack true c)) (read f (absolute y).toNat)
      (read f (transfer x y).toNat)) (absolute y - BitVec.ofNat (w+1) (f.n*k)).toNat =
      gt f (divide f n₀ x.toNat y.toNat) c := by
  have cap : 2^(w+1) = 2*f.sign := by rw [Nat.pow_succ', hs]
  have hy : (absolute y).toNat < f.sign := by
    rw [absolute, BitVec.toNat_and, BitVec.toNat_ofNat, ← hs, cap]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_le_of_lt (Nat.mod_le ..)
      (Nat.sub_lt (Nat.lt_trans f.pos f.room) (by decide)))
  have safe := Nat.le_trans h.safe (Nat.sub_le_sub_right (Nat.div_le_div_right guard) 1)
  have bound := (lower_bits f (b := (absolute y).toNat) safe).1
  have ok : (BitVec.ofNat (w+1) (f.n*k)).toNat = f.n*k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have le : BitVec.ofNat (w+1) (f.n*k) ≤ absolute y := by rw [BitVec.le_def, ok]; exact bound
  rw [BitVec.toNat_sub_of_le le, ok, ← correct hs h h₀ h₁ h₁, lane, applyPlan,
    ite_eq_right (Nat.not_lt.mpr guard)]
  exact direct_eq h h₁ hy safe _

/-- A branch-free variant. Select the FMA coefficient and compare against
either the divisor or its shifted exponent. The unselected subtraction is
modular, including at zero. The exponent test uses an unsigned comparison. -/
def mixed (f : Format) (c k m r t n₁ n₂ : Nat) (x y : BitVec (w+1)) :=
  let a := (transfer x y).toNat
  let b := absolute y
  let small := b.toNat < t
  let u := if small then mul f n₁ a r else a
  let v := if small then f.pack true m else f.pack true c
  let z := if small then b else b - BitVec.ofNat (w+1) (f.n*k)
  gt f (fma f .nearest n₂ (read f v) (read f b.toNat) (read f u)) z.toNat

theorem mixed_correct (hs : f.sign = 2^w) (h : Plan f c k m r d t) {n₀ n₁ n₂ : Nat}
    (h₀ : f.inf < n₀ % f.sign) (h₁ : f.inf < n₁ % f.sign) (h₂ : f.inf < n₂ % f.sign)
    (x y : BitVec (w+1)) :
    mixed f c k m r t n₁ n₂ x y = gt f (divide f n₀ x.toNat y.toNat) c := by
  by_cases small : (absolute y).toNat < t
  · simpa only [mixed, lane, applyPlan, test, small, ↓reduceIte] using
      correct hs h h₀ h₁ h₂ x y
  · simpa only [mixed, small, ↓reduceIte] using
      guarded hs h h₀ h₂ x y (Nat.le_of_not_gt small)

end AsIf.Division.Residual
