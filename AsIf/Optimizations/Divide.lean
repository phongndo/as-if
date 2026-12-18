import AsIf.Float.Division

/-!
Eliminate a variable-denominator division in `RN(x/y) > 2^(-k)`.
Move the denominator's sign bit to the numerator with xor and compare
against the denominator's magnitude. Scaling the numerator upward
cannot lose precision. Overflow to infinity is harmless for `>`.
-/

namespace AsIf.Division
open Grid Ordered Fused AsIf.Dyadic

variable {f : Format}

/-- Precision-limited dyadics are grid points even without an upper
exponent bound. This includes the virtual points beyond overflow. -/
theorem repr {n : Nat} (hn : 0 < n) (e : Nat) {m : Nat} (hm : m < 2*n) :
    ∃ j, value n j = m * 2^e := by
  induction e generalizing m with
  | zero => exact ⟨n*0+m, (encoding hn hm (.inl rfl)).1⟩
  | succ e ih =>
    by_cases h : n ≤ m
    · exact ⟨n*(e+1)+m, (encoding hn hm (.inr h)).1⟩
    rw [Nat.pow_succ', ← Nat.mul_assoc]
    exact ih (by omega)

theorem shifted (f : Format) (x k : Nat) :
    ∃ j, value f.n j = value f.n x * 2^k := by
  rw [fields, Nat.mul_assoc, ← Nat.pow_add]
  exact repr f.nt _ (mant_lt f.nt x)

theorem le_value {n : Nat} (hn : 0 < n) {i j : Nat} :
    value n i ≤ value n j ↔ i ≤ j :=
  ⟨fun h => Nat.le_of_not_gt (fun g => Nat.not_lt.mpr h (increasing hn g)), monotone hn⟩

/-- The relative gap to the next greater grid point is strictly
greater than 1/(2*n). This includes subnormals and binade boundaries. -/
theorem gap {n : Nat} (hn : 0 < n) {i j : Nat} (lt : value n i < value n j) :
    value n i * (2*n+1) < value n j * (2*n) := by
  have h : i+1 ≤ j := Nat.lt_of_not_ge fun h => (Nat.not_lt.mpr (monotone hn h)) lt
  have a : value n i < spacing n i * (2*n) := by
    rw [Nat.mul_comm (spacing n i)]
    exact Nat.mul_lt_mul_of_pos_right (mant_lt hn i) (spacing_pos n i)
  have b := Nat.mul_le_mul_right (2*n) (monotone hn h)
  rw [step hn, Nat.add_mul] at b
  rw [Nat.mul_succ]
  omega

structure Power (f : Format) (k c r : Nat) : Prop where
  normal : f.n ≤ c
  finite : c < f.inf
  leading : mant f.n c = f.n
  scale : value f.n c * 2^k = 2^f.q
  reciprocal : value f.n r = 2^k * 2^f.q
  fits : r < f.inf

variable {k c r : Nat}

theorem power_gt (h : Power f k c r) (x y : Nat) :
    above f c x y ↔ value f.n y < value f.n x * 2^k := by
  have v : value f.n c = f.n * spacing f.n c := by rw [fields, h.leading]; rfl
  have eq : 2 * (value f.n x * 2^f.q) =
      value f.n x * 2^k * (2*f.n) * spacing f.n c := by
    rw [← h.scale, v]
    ac_rfl
  rw [above, eq, midpoint, h.leading, ← Nat.mul_assoc, Nat.mul_lt_mul_right (spacing_pos ..)]
  constructor
  · intro lt
    exact Nat.lt_of_mul_lt_mul_right
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) lt)
  · obtain ⟨i, eq⟩ := shifted f x k
    rw [← eq]
    exact gap f.nt

/-- Scaling up can exceed the finite exponent range. A comparison with
any finite magnitude is unaffected by the final nearest rounding. -/
theorem scale_gt (f : Format) (x k : Nat) {y : Nat} (hy : y < f.inf) :
    y < round f (2^f.q) (value f.n x * (2^k * 2^f.q)) ↔
    value f.n y < value f.n x * 2^k := by
  have pos : 0 < 2^f.q := Nat.pow_pos (by decide)
  obtain ⟨i, eq⟩ := shifted f x k
  rw [← Nat.mul_assoc, ← eq, Nat.mul_comm (value f.n i)]
  by_cases hi : i ≤ f.inf
  · rw [round_exact f pos hi, ← Nat.not_le, ← Nat.not_le, le_value f.nt]
  have a := Nat.mul_le_mul_left (2^f.q) (monotone f.nt (show y+1 ≤ i by omega))
  have b := scaled_increasing f pos (show y < y+1 by omega)
  rw [(round_correct f pos _).2 _ hy]
  exact iff_of_true (Or.inl (by omega)) (increasing f.nt (by omega))

def mul (f : Format) (nan x y : Nat) :=
  write f .nearest nan ((read f x).mul (read f y))

private theorem signOf (s : Bool) (n : Nat) :
    negative (if s then -↑n else ↑n) s = s := by
  cases s <;> apply Bool.eq_iff_iff.mpr <;> simp [negative] <;> omega

theorem mul_pack {x z : Nat} (s : Bool) (hx : x < f.inf)
    (hz : z < f.inf) (nan : Nat) :
    mul f nan (f.pack s x) z =
      f.pack s (round f (2^f.q) (value f.n x * value f.n z)) := by
  change mul f nan (f.pack s x) (f.pack false z) = _
  rw [mul, read_pack s (Nat.lt_trans hx f.room), read_pack false (Nat.lt_trans hz f.room)]
  simp only [Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.ne_of_lt hx, Nat.not_lt.mpr (Nat.le_of_lt hz),
    Nat.ne_of_lt hz, ↓reduceIte, Exact.mul, signOf s, signOf false, Bool.xor_false]
  have eq : (if s then -↑(value f.n x) else ↑(value f.n x) : Int) * ↑(value f.n z) =
      (if s then -↑(value f.n x * value f.n z) else ↑(value f.n x * value f.n z)) := by
    cases s <;> simp [Int.neg_mul]
  rw [ite_eq_right Bool.false_ne_true, eq, write, signOf]
  cases s <;> simp only [magnitude, ↓reduceIte, Bool.false_eq_true, Int.natAbs_neg,
    Int.natAbs_natCast]

theorem mul_inf {z : Nat} (s : Bool) (hz : z < f.inf) (hp : 0 < value f.n z) (nan : Nat) :
    mul f nan (f.pack s f.inf) z = f.pack s f.inf := by
  change mul f nan (f.pack s f.inf) (f.pack false z) = _
  rw [mul, read_pack s f.room, read_pack false (Nat.lt_trans hz f.room)]
  have e : negative (value f.n z) false = false := signOf false _
  simp [Exact.mul, write, e, Nat.not_lt.mpr (Nat.le_of_lt hz), Nat.ne_of_lt hz,
    Nat.ne_of_gt hp]

theorem mul_nan {x : Nat} (s : Bool) (hx : x < f.sign) (hn : f.inf < x) (nan z : Nat) :
    mul f nan (f.pack s x) z = nan := by
  rw [mul, read_pack s hx, ite_eq_left hn]
  cases read f z <;> rfl

def scale (f : Format) (k r nan x : Nat) := if k = 0 then x else mul f nan x r

theorem scale_valid (h : Power f k c r) {x y nan : Nat} (s : Bool) (hx : x < f.sign)
    (hy : y < f.sign) (hn : f.inf < nan % f.sign) :
    gt f (scale f k r nan (f.pack s x)) y =
    decide (x ≤ f.inf ∧ y < f.inf ∧ s = false ∧ (x = f.inf ∨ value f.n y < value f.n x * 2^k)) := by
  by_cases big : f.inf < x
  · have nanX : f.inf < f.pack s x % f.sign := (Format.packed s hx).1.symm ▸ big
    unfold scale
    split
    · simp [gt, word_nan nanX, Nat.not_le.mpr big]
    · simp [mul_nan s hx big, gt, word_nan hn, Nat.not_le.mpr big]
  by_cases bigY : f.inf < y
  · have nanY : f.inf < y % f.sign := by rw [Nat.mod_eq_of_lt hy]; exact bigY
    simp [gt, word_nan nanY, Nat.not_lt.mpr (Nat.le_of_lt bigY)]
  have rpos : 0 < value f.n r := by
    rw [h.reciprocal]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  by_cases inf : x = f.inf
  · have eq : scale f k r nan (f.pack s x) = f.pack s x := by
      rw [inf, scale, mul_inf s h.fits rpos, ite_self]
    rw [eq, gt_pack f s (by omega) (by omega)]
    simp [inf, and_comm]
  have lt : x < f.inf := by omega
  by_cases eq : k = 0
  · have cmp : value f.n y < value f.n x ↔ y < x := by
      rw [← Nat.not_le, le_value f.nt, Nat.not_le]
    rw [scale, ite_eq_left eq, gt_pack f s (by omega) (by omega)]
    simp only [eq, Nat.pow_zero, Nat.mul_one, cmp, inf, false_or, Nat.le_of_lt lt, true_and]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun h => ⟨by omega, h⟩, And.right⟩
  rw [scale, ite_eq_right eq, mul_pack s lt h.fits, h.reciprocal,
    gt_pack f s (round_correct f (Nat.pow_pos (by decide)) _).1 (by omega)]
  by_cases small : y < f.inf
  · simp [small, Nat.le_of_lt lt, inf, scale_gt f x k small]
  have := (round_correct f (Nat.pow_pos (n := f.q) (by decide : 0 < 2))
    (value f.n x * (2^k * 2^f.q))).1
  simp [small, Nat.not_lt.mpr (Nat.le_trans this (Nat.le_of_not_gt small))]

def transfer (x y : BitVec (w+1)) :=
  x ^^^ (y &&& BitVec.ofNat (w+1) (2^w))

def absolute (y : BitVec (w+1)) :=
  y &&& BitVec.ofNat (w+1) (2^w - 1)

theorem transfer_eq (hs : f.sign = 2^w) (x y : BitVec (w+1)) {a b : Nat}
    {s t : Bool} (ha : a < f.sign) (hb : b < f.sign)
    (hx : x.toNat = f.pack s a) (hy : y.toNat = f.pack t b) :
    (transfer x y).toNat = f.pack (s ^^ t) a ∧ (absolute y).toNat = b := by
  have ps : 0 < f.sign := Nat.lt_trans f.pos f.room
  have cap : 2^(w+1) = 2*f.sign := by rw [Nat.pow_succ', hs]
  have div (u : Bool) {m : Nat} (hm : m < f.sign) : f.pack u m / f.sign = u.toNat := by
    cases u <;> simp [Format.pack, Nat.add_div_left _ ps, Nat.div_eq_of_lt hm]
  have eq : (transfer x y).toNat = f.pack s a ^^^ (f.pack t b &&& f.sign) := by
    rw [transfer, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ofNat, hx, hy,
      ← hs, cap, Nat.mod_eq_of_lt (by omega)]
  have mag : (transfer x y).toNat % f.sign = a := by
    rw [eq, hs, Nat.xor_mod_two_pow, Nat.and_mod_two_pow, ← hs, (Format.packed s ha).1,
      Nat.mod_self, Nat.and_zero, Nat.xor_zero]
  have top : (transfer x y).toNat / f.sign = (s ^^ t).toNat := by
    rw [eq, hs, Nat.xor_div_two_pow, Nat.and_div_two_pow, ← hs, div s ha, div t hb,
      Nat.div_self ps]
    cases s <;> cases t <;> rfl
  constructor
  · rw [← Nat.div_add_mod (transfer x y).toNat f.sign, mag, top]
    cases s ^^ t <;> simp [Format.pack]
  · rw [absolute, BitVec.toNat_and, BitVec.toNat_ofNat, hy, Nat.mod_eq_of_lt
      (show 2^w-1 < 2^(w+1) by rw [cap, ← hs]; omega),
      Nat.and_two_pow_sub_one_eq_mod, ← hs, (Format.packed t hb).1]

def powerLane (f : Format) (k r nan : Nat) (x y : BitVec (w+1)) :=
  gt f (scale f k r nan (transfer x y).toNat) (absolute y).toNat

theorem power_correct (hs : f.sign = 2^w) (h : Power f k c r)
    {n₁ n₂ : Nat} (h₁ : f.inf < n₁ % f.sign) (h₂ : f.inf < n₂ % f.sign)
    (x y : BitVec (w+1)) :
    powerLane f k r n₂ x y = gt f (divide f n₁ x.toNat y.toNat) c := by
  have cap : 2^(w+1) = 2*f.sign := by rw [Nat.pow_succ', hs]
  obtain ⟨s, a, ha, hx⟩ := Format.words (f := f) (cap ▸ x.isLt)
  obtain ⟨t, b, hb, hy⟩ := Format.words (f := f) (cap ▸ y.isLt)
  have ⟨u, v⟩ := transfer_eq hs x y ha hb hx hy
  rw [powerLane, u, v, scale_valid h _ ha hb h₂, hx, hy, source h.normal h.finite h₁ _ _ ha hb]
  simp only [power_gt h]

end AsIf.Division
