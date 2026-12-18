import AsIf.Optimizations.Add

/-!
Compare a rounded quotient with a threshold using the original precision,
including binary64. Scaling by the reciprocal of half an ulp of the
threshold turns its upper rounding midpoint into an odd integer C+1.
The even part C is representable; a single FMA computes the residual
against C. Compare this rounded residual directly to the divisor.
-/

namespace AsIf.Division.Residual
open Grid Ordered Fused AsIf.Dyadic

variable {f : Format} {x y c m k : Nat}

private theorem divides (f : Format) {x y : Nat} (le : y ≤ x) :
    spacing f.n y ∣ value f.n x := by
  rw [fields]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right
    (Nat.div_le_div_right le) 1)) _

/-- If the exact residual is strictly above y, it is at least next(y).
The smaller operand's spacing divides both terms. No requirement that
the product C·y, or even the residual itself, be representable. -/
theorem gap (f : Format) (x y C : Nat)
    (gt : (C+1)*value f.n y < value f.n x) :
    value f.n (y+1) ≤ value f.n x - C*value f.n y := by
  have le : y ≤ x := by
    rw [← le_value f.nt]
    rw [Nat.succ_mul] at gt
    omega
  have diff := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub (divides f le)
    (Nat.dvd_mul_left_of_dvd (divides f (Nat.le_refl y)) (C+1)))
  rw [Nat.succ_mul] at gt diff
  rw [step f.nt]
  omega

theorem test_round (f : Format) (x C : Nat) (hy : y < f.inf) :
    y < round f 1 (value f.n x - C*value f.n y) ↔ (C+1)*value f.n y < value f.n x := by
  rw [(round_correct f (by decide : 0 < 1) _).2 y hy, Nat.one_mul, Nat.one_mul, Above]
  have := increasing f.nt (show y < y+1 by omega)
  constructor
  · rw [Nat.succ_mul C]; omega
  · intro h
    have := gap f x y C h
    left; omega

private theorem written (f : Format) (v : Int) (z : Bool) (nan : Nat) (hy : y < f.inf) :
    gt f (write f .nearest nan ((Exact.finite v z).scale f.q)) y =
      decide (y < round f 1 v.toNat) := by
  have zero : round f 1 0 = 0 := by
    simpa [value] using round_exact f (by decide : 0 < 1) (Nat.zero_le f.inf)
  rw [Sum.write_scaled, gt_pack f _ (round_correct f (by decide) _).1 (Nat.le_of_lt hy)]
  rcases Int.lt_trichotomy v 0 with neg|eq|pos
  · simp [negative, neg, Int.toNat_of_nonpos (Int.le_of_lt neg), zero]
  · simp [eq, zero]
  · simp [negative, show ¬v < 0 by omega, show v ≠ 0 by omega,
      show v.natAbs = v.toNat by omega]

def test (f : Format) (m nan a b : Nat) :=
  gt f (fma f .nearest nan (read f (f.pack true m)) (read f b) (read f a)) b

structure Coefficient (f : Format) (C m : Nat) : Prop where
  finite : m < f.inf
  exact : value f.n m = C * 2^f.q

variable {C nan : Nat}

private theorem test_finite (h : Coefficient f C m) (s : Bool) (hx : x < f.inf) (hy : y < f.inf) :
    test f m nan (f.pack s x) y = decide (s = false ∧ (C+1)*value f.n y < value f.n x) := by
  change gt _ (fma f _ _ _ (read f (f.pack false y)) _) _ = _
  rw [fma, read_pack true (Nat.lt_trans h.finite f.room), read_pack false (Nat.lt_trans hy f.room),
    read_pack s (Nat.lt_trans hx f.room)]
  simp only [Nat.not_lt.mpr (Nat.le_of_lt h.finite), Nat.ne_of_lt h.finite,
    Nat.not_lt.mpr (Nat.le_of_lt hy), Nat.ne_of_lt hy, Nat.not_lt.mpr (Nat.le_of_lt hx),
    Nat.ne_of_lt hx, ↓reduceIte, Bool.false_eq_true, Exact.mul, Exact.scale, Exact.add, h.exact]
  let a : Int := if s then -↑(value f.n x) else ↑(value f.n x)
  have factor : -(↑(C * 2^f.q) : Int) * ↑(value f.n y) + a * ↑(2^f.q : Nat) =
      (a - ↑(C * value f.n y)) * ↑(2^f.q : Nat) := by
    rw [Int.sub_mul, Int.sub_eq_add_neg, Int.add_comm, Int.neg_mul,
      ← Int.natCast_mul, ← Int.natCast_mul, Nat.mul_right_comm C]
  rw [factor]
  generalize (negative _ _ && negative _ _) = sign
  change gt f (write f .nearest nan ((Exact.finite (a - ↑(C * value f.n y)) sign).scale f.q)) y = _
  rw [written f _ _ _ hy]
  cases s
  · simp only [a, Bool.false_eq_true, ↓reduceIte, Int.toNat_sub, true_and, test_round f _ _ hy]
  · have zero : round f 1 0 = 0 := by
      simpa [value] using round_exact f (by decide : 0 < 1) (Nat.zero_le f.inf)
    rw [Int.toNat_of_nonpos (show a - ↑(C * value f.n y) ≤ 0 by simp only [a, ↓reduceIte]; omega)]
    simp [zero]

theorem test_valid (h : Coefficient f C m) (hn : f.inf < nan % f.sign) (s : Bool)
    (hx : x < f.sign) (hy : y < f.inf) :
    test f m nan (f.pack s x) y =
      decide (x ≤ f.inf ∧ s = false ∧ (x = f.inf ∨ (C+1)*value f.n y < value f.n x)) := by
  rcases Nat.lt_trichotomy x f.inf with lt|eq|gt
  · simp [test_finite h s lt hy, Nat.le_of_lt lt, Nat.ne_of_lt lt]
  · subst x
    change AsIf.Division.gt _ (fma f _ _ _ (read f (f.pack false y)) _) _ = _
    rw [fma, read_pack true (Nat.lt_trans h.finite f.room), read_pack false (Nat.lt_trans hy f.room),
      read_pack s f.room]
    simp only [Nat.not_lt.mpr (Nat.le_of_lt h.finite), Nat.ne_of_lt h.finite,
      Nat.not_lt.mpr (Nat.le_of_lt hy), Nat.ne_of_lt hy, ↓reduceIte,
      Exact.mul, Exact.scale, Exact.add, write, Nat.lt_irrefl]
    rw [gt_pack f _ (Nat.le_refl _) (Nat.le_of_lt hy)]
    simp [hy]
  · have bad : fma f .nearest nan (read f (f.pack true m)) (read f y)
        (read f (f.pack s x)) = nan := by
      rw [fma, read_pack s hx, ite_eq_left gt]
      cases (read f (f.pack true m)).mul (read f y) <;> rfl
    simp [test, bad, AsIf.Division.gt, word_nan hn, Nat.not_le.mpr gt]

structure Plan (f : Format) (c k m r d t : Nat) : Prop where
  normal : f.n ≤ c
  finite : c < f.inf
  halfUlp : 2^k * spacing f.n c = 2 * 2^f.q
  coeff : Coefficient f (2*mant f.n c) m
  upFinite : r < f.inf
  downFinite : d < f.inf
  up : value f.n r = 2^k * 2^f.q
  down : value f.n d * 2^k = 2^f.q
  threshold : t ≤ f.inf
  safe : k ≤ shift f.n t
  small : (2*mant f.n c+1)*value f.n t ≤ value f.n f.inf

variable {r d t : Nat}

theorem scaled (h : Plan f c k m r d t) (x y : Nat) :
    above f c x y ↔ (2*mant f.n c+1)*value f.n y < value f.n x * 2^k := by
  have factor : 2*(value f.n x * 2^f.q) = value f.n x * 2^k * spacing f.n c := by
    rw [Nat.mul_assoc (value f.n x), h.halfUlp, Nat.mul_left_comm]
  rw [above, midpoint, factor, ← Nat.mul_assoc, Nat.mul_comm (value f.n y),
    Nat.mul_lt_mul_right (spacing_pos ..)]

theorem down_exact (h : Plan f c k m r d t) (hy : y < f.inf) (large : t ≤ y) (n : Nat) :
    ∃ j, j < f.inf ∧ value f.n j * 2^k = value f.n y ∧ mul f n y d = j := by
  have le : k ≤ shift f.n y :=
    Nat.le_trans h.safe (Nat.sub_le_sub_right (Nat.div_le_div_right large) 1)
  obtain ⟨j, hj⟩ := repr f.nt (shift f.n y - k) (mant_lt f.nt y)
  have eq : value f.n j * 2^k = value f.n y := by
    rw [hj, Nat.mul_assoc, Nat.pow_sub_mul_pow _ le, ← fields]
  have lt : j < f.inf := by
    apply Nat.lt_of_le_of_lt _ hy
    rw [← le_value f.nt, ← eq]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have prod : value f.n y * value f.n d = 2^f.q * value f.n j := by
    rw [← eq, ← h.down]; ac_rfl
  refine ⟨j, lt, eq, ?_⟩
  change mul _ _ (f.pack false y) d = j
  rw [mul_pack false hy h.downFinite, prod,
    round_exact f (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_of_lt lt)]
  rfl

private theorem overflow (f : Format) {j : Nat} (lt : f.inf < j) :
    round f (2^f.q) (2^f.q * value f.n j) = f.inf := by
  have pos : 0 < 2^f.q := Nat.pow_pos (by decide)
  apply Nat.le_antisymm (round_correct f pos _).1
  have lower := round_mono f pos pos (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2^f.q)
    (monotone f.nt (Nat.le_of_lt lt))))
  rwa [round_exact f pos (Nat.le_refl _)] at lower

theorem up_small (h : Plan f c k m r d t) (hy : y < t) (s : Bool) (hx : x < f.inf)
    (n : Nat) (hn : f.inf < nan % f.sign) :
    test f m nan (mul f n (f.pack s x) r) y = decide (s = false ∧ above f c x y) := by
  have lt := Nat.lt_of_lt_of_le hy h.threshold
  have cap := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (increasing f.nt hy)
    (Nat.succ_pos (2*mant f.n c))) h.small
  obtain ⟨j, eq⟩ := shifted f x k
  rw [mul_pack s hx h.upFinite, h.up, ← Nat.mul_assoc, ← eq, Nat.mul_comm (value f.n j)]
  simp only [scaled h, ← eq]
  rcases Nat.lt_trichotomy j f.inf with small|equal|big
  · rw [round_exact f (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_of_lt small),
      test_finite h.coeff s small lt]
  · subst j
    rw [round_exact f (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_refl _),
      test_valid h.coeff hn s f.room lt]
    simp [cap]
  · rw [overflow f big, test_valid h.coeff hn s f.room lt]
    simp [Nat.lt_trans cap (increasing f.nt big)]

def applyPlan (f : Format) (m r d t n₁ n₂ a b : Nat) :=
  if b < t then test f m n₂ (mul f n₁ a r) b
  else test f m n₂ a (mul f n₁ b d)

theorem valid (h : Plan f c k m r d t) {n₁ n₂ : Nat}
    (h₁ : f.inf < n₁ % f.sign) (h₂ : f.inf < n₂ % f.sign)
    (s : Bool) (hx : x < f.sign) (hy : y < f.sign) :
    applyPlan f m r d t n₁ n₂ (f.pack s x) y =
      decide (x ≤ f.inf ∧ y < f.inf ∧ s = false ∧ (x = f.inf ∨ above f c x y)) := by
  have pos : 0 < value f.n r := by
    rw [h.up]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have inv : 0 < value f.n d := Nat.pos_of_ne_zero fun z => by
    have eq := h.down
    rw [z, Nat.zero_mul] at eq
    exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)) eq.symm
  unfold applyPlan
  split
  · rename_i small
    have lt := Nat.lt_of_lt_of_le small h.threshold
    rcases Nat.lt_trichotomy x f.inf with l|e|g
    · simp [up_small h small s l _ h₂, Nat.le_of_lt l, Nat.ne_of_lt l, lt]
    · subst x
      rw [mul_inf s h.upFinite pos, test_valid h.coeff h₂ s f.room lt]
      simp [lt]
    · rw [mul_nan s hx g]
      have bad : fma f .nearest n₂ (read f (f.pack true m)) (read f y) (read f n₁) = n₂ := by
        rw [fma, show read f n₁ = .nan by simp [Fused.read, h₁]]
        cases (read f (f.pack true m)).mul (read f y) <;> rfl
      simp [test, bad, gt, word_nan h₂, Nat.not_le.mpr g]
  rename_i large
  rcases Nat.lt_trichotomy y f.inf with l|e|g
  · obtain ⟨j, bound, eq, val⟩ := down_exact h l (Nat.le_of_not_gt large) n₁
    have cmp : above f c x y ↔ (2*mant f.n c+1)*value f.n j < value f.n x := by
      rw [scaled h, ← eq, ← Nat.mul_assoc, Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 2))]
    rw [val, test_valid h.coeff h₂ s hx bound]
    simp [l, cmp]
  · subst y
    have eq := mul_inf false h.downFinite inv n₁
    have top : word f (f.pack false f.inf) = Ordered.top f := by
      rw [word_pack _ _ (Nat.le_refl _)]
      simp [signed, zero, Ordered.top]; omega
    change test f _ _ _ (mul f _ (f.pack false f.inf) _) = _
    rw [eq, test, gt, top]
    simp [Nat.not_lt.mpr (word_bound f _)]
  · have eq := mul_nan false hy g n₁ d
    change test f _ _ _ (mul f _ (f.pack false y) _) = _
    simp [eq, test, gt, word_nan h₁, Nat.not_lt.mpr (Nat.le_of_lt g)]

def lane (f : Format) (m r d t n₁ n₂ : Nat) (x y : BitVec (w+1)) :=
  applyPlan f m r d t n₁ n₂ (transfer x y).toNat (absolute y).toNat

theorem correct (hs : f.sign = 2^w) (h : Plan f c k m r d t) {n₀ n₁ n₂ : Nat}
    (h₀ : f.inf < n₀ % f.sign) (h₁ : f.inf < n₁ % f.sign) (h₂ : f.inf < n₂ % f.sign)
    (x y : BitVec (w+1)) :
    lane f m r d t n₁ n₂ x y = gt f (divide f n₀ x.toNat y.toNat) c := by
  have cap : 2^(w+1) = 2*f.sign := by rw [Nat.pow_succ', hs]
  obtain ⟨s, a, ha, hx⟩ := Format.words (f := f) (cap ▸ x.isLt)
  obtain ⟨u, b, hb, hy⟩ := Format.words (f := f) (cap ▸ y.isLt)
  have ⟨e, q⟩ := transfer_eq hs x y ha hb hx hy
  rw [lane, e, q, valid h h₁ h₂ _ ha hb, hx, hy, source h.normal h.finite h₀ _ _ ha hb]

/-- Both selects share a predicate and feed one FMA. The two candidate
products may carry unrelated NaN words. The comparison has no fast-math
assumptions; its result is the sole observable. -/
def selects (f : Format) (m r d t n₁ n₂ n₃ : Nat) (x y : BitVec (w+1)) :=
  let a := (transfer x y).toNat
  let b := (absolute y).toNat
  let u := if b < t then mul f n₁ a r else a
  let v := if b < t then b else mul f n₂ b d
  test f m n₃ u v

theorem selects_correct (hs : f.sign = 2^w) (h : Plan f c k m r d t) {n₀ n₁ n₂ n₃ : Nat}
    (h₀ : f.inf < n₀ % f.sign) (h₁ : f.inf < n₁ % f.sign)
    (h₂ : f.inf < n₂ % f.sign) (h₃ : f.inf < n₃ % f.sign) (x y : BitVec (w+1)) :
    selects f m r d t n₁ n₂ n₃ x y = gt f (divide f n₀ x.toNat y.toNat) c := by
  by_cases small : (absolute y).toNat < t
  · simpa only [selects, lane, applyPlan, small, ↓reduceIte] using correct hs h h₀ h₁ h₃ x y
  · simpa only [selects, lane, applyPlan, small, ↓reduceIte] using correct hs h h₀ h₂ h₃ x y

structure Layout (f : Format) (p bias : Nat) : Prop where
  digits : f.n = 2^p
  unit : f.q+1 = bias+p
  last : f.inf = f.n * (2*bias+1)
  room : p+1 < bias

variable {p bias : Nat}

/-- A power of two encoded at a nonzero exponent field. -/
private theorem binade (f : Format) (e : Nat) :
    value f.n (f.n * (e+1)) = f.n * 2^e := by
  rw [Nat.mul_succ]
  exact (encoding f.nt (by have := f.nt; omega) (.inr (Nat.le_refl _))).1

private theorem limit (l : Layout f p bias) (le : k ≤ bias-1) (c : Nat) :
    (2*mant f.n c+1)*value f.n (f.n*(k+1)) ≤ value f.n f.inf := by
  rw [l.last, binade, binade]
  have bound : 2*mant f.n c+1 ≤ 4*f.n := by have := mant_lt f.nt c; omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [l.digits, show 4 = 2^2 by decide, ← Nat.pow_add, ← Nat.pow_add]
  have := l.room
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For every supported exponent and every fraction field, construct
both scales, the even coefficient and a valid split point by arithmetic
on the encodings. `p` is the number of stored fraction bits. -/
theorem make (l : Layout f p bias) (hc : f.n ≤ c) (hf : c < f.inf)
    (delta : k + shift f.n c = f.q+1) (le : k ≤ bias-1)
    {s : Nat} (lo : k ≤ s) (hi : s ≤ bias-1) :
    Plan f c k (f.n*(f.q+1) + mant f.n c)
      (f.n*(bias+k)) (f.n*(bias-k)) (f.n*(s+1)) := by
  have unit := l.unit
  have room := l.room
  have pow (i : Nat) (small : i < 2*bias+1) : f.n*i < f.inf := by
    rw [l.last]; exact Nat.mul_lt_mul_of_pos_left small f.nt
  have v (i : Nat) (pos : 0 < i) : value f.n (f.n*i) = 2^(p+(i-1)) := by
    have eq := binade f (i-1)
    rw [Nat.sub_add_cancel pos] at eq
    rw [eq, l.digits, ← Nat.pow_add]
  constructor
  · exact hc
  · exact hf
  · change 2^k * 2^shift f.n c = _
    rw [← Nat.pow_add, delta, Nat.pow_succ']
  · constructor
    · apply Nat.lt_trans _ (pow (f.q+1+2) (by omega))
      rw [Nat.mul_add f.n _ 2, Nat.mul_comm f.n 2]
      exact Nat.add_lt_add_left (mant_lt f.nt c) _
    · rw [(encoding f.nt (mant_lt f.nt c) (.inr (normal f.nt hc))).1, Nat.pow_succ']
      ac_rfl
  · exact pow _ (by omega)
  · exact pow _ (by omega)
  · rw [v _ (by omega), ← Nat.pow_add, show p + (bias+k-1) = k+f.q by omega]
  · rw [v _ (by omega), ← Nat.pow_add, show p + (bias-k-1) + k = f.q by omega]
  · exact Nat.le_of_lt (pow _ (by omega))
  · rw [shift, Nat.mul_div_cancel_left _ f.nt, Nat.add_sub_cancel]; exact lo
  · exact limit l hi c

theorem single : Layout .binary32 23 127 := by constructor <;> decide
theorem double : Layout .binary64 52 1023 := by constructor <;> decide
theorem half : Layout .binary16 10 15 := by constructor <;> decide
theorem bfloat : Layout .bfloat16 7 127 := by constructor <;> decide

/-- A binary64 boundary for which there is no hardware widening to
binary128. Either split point is valid. -/
theorem point_three :
    Plan .binary64 0x3fd3333333333333 55 0x4343333333333333
      0x4360000000000000 0x3c80000000000000 0x0380000000000000 := by
  constructor <;> first | decide +kernel | constructor <;> decide +kernel

theorem point_three_unit :
    Plan .binary64 0x3fd3333333333333 55 0x4343333333333333
      0x4360000000000000 0x3c80000000000000 0x3ff0000000000000 := by
  constructor <;> first | decide +kernel | constructor <;> decide +kernel

/-- If b is very small, unscaled residual and half-ulp product can
both round to zero when the correct comparison is true. -/
theorem underflow :
    gt .binary32 (divide .binary32 0x7fc00000 1 3) 0x3e99999a = true ∧
    fma .binary32 .nearest 0x7fc00000 (read .binary32 0xbe99999a)
      (read .binary32 3) (read .binary32 1) = 0 ∧
    mul .binary32 0x7fc00000 3 0x32800000 = 0 := by decide +kernel

/-- Conversely, always scaling the numerator can overflow it even for
a quotient of 0.25. The product in the FMA is never rounded on its own. -/
theorem overestimate :
    gt .binary32 (divide .binary32 0x7fc00000 0x7e000000 0x7f000000) 0x3e99999a = false ∧
    test .binary32 0x4b99999a 0x7fc00000
      (mul .binary32 0x7fc00000 0x7e000000 0x4c800000) 0x7f000000 = true := by decide +kernel

end AsIf.Division.Residual
