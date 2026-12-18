import AsIf.Float.Fused
import AsIf.Optimizations.RootCompare

/-!
Dynamic thresholds. Compare the exact product of neighbors with the
radicand via one fused residual. `gt = false` tests ordered `<`, `gt =
true` tests ordered `>`. The observed Boolean ignores FP exceptions.
-/

namespace AsIf.RootFMA
open Grid Fused RootCompare
open Format (classify pack classified)

/-- Signed maximum with zero, then a wrapping decrement. Either zero
or any negative threshold produces the all-ones NaN operand. -/
def previous (f : Format) (y : Nat) :=
  if 0 < y ∧ y < f.sign then y-1 else 2*f.sign-1

/-- Wrapping increment then unsigned minimum with the largest finite
code. Saturation handles the last finite threshold and negative inputs. -/
def following (f : Format) (y : Nat) :=
  min (if y+1 = 2*f.sign then 0 else y+1) f.last

def neighbor (f : Format) (gt : Bool) (y : Nat) :=
  if gt then following f y else previous f y

/-- For `>` a product can have the sign of −0. Use `0.0 - x` under
nearest rounding, which is exact and gives +0 for either zero input.
The `<` product, when defined, is positive or +0, so negation suffices. -/
def addend (gt : Bool) (x : Exact) :=
  if gt then (Exact.finite 0 false).add .nearest x.neg else x.neg

def valid (f : Format) (x : Nat) : Bool :=
  match f.classify x with
  | .nonneg _ => true
  | _ => false

def residual (f : Format) (mode : Mode) (nan : Nat) (gt : Bool) (xb yb : Nat) :=
  fma f mode nan (read f (neighbor f gt yb)) (read f yb) (addend gt (read f xb))

def test (f : Format) (mode : Mode) (nan : Nat) (gt : Bool) (xb yb : Nat) : Bool :=
  valid f xb && inspect f mode (residual f mode nan gt xb yb) == some gt

private def nonneg (f : Format) (x : Nat) (z : Bool) : Exact :=
  if x = f.inf then .infinity false else .finite ↑(value f.n x) z

private theorem read_nonneg {f : Format} {xb x : Nat} (hx : f.classify xb = .nonneg x) :
    ∃ z, read f xb = nonneg f x z := by
  simp only [classify] at hx
  split at hx
  · contradiction
  split at hx
  · contradiction
  next h =>
    cases hx
    by_cases hs : f.sign ≤ xb
    · have h0 : xb % f.sign = 0 := by omega
      exact ⟨true, by simp [Fused.read, nonneg, h0, hs, Nat.ne_of_lt f.pos, value]⟩
    · exact ⟨false, by simp [Fused.read, nonneg, hs, show ¬(f.inf < xb % f.sign) by omega]⟩

private theorem read_finite {f : Format} {x : Nat} (h : x < f.inf) :
    read f x = .finite ↑(value f.n x) false := by
  have lt := Nat.lt_trans h f.room
  simp [Fused.read, Nat.mod_eq_of_lt lt, Nat.not_le.mpr lt, Nat.ne_of_lt h,
        Nat.not_lt.mpr (Nat.le_of_lt h)]

private theorem read_positive {f : Format} {yb y : Nat} (hy : f.classify yb = .nonneg y)
    (pos : 0 < y) : yb = y := by
  simp only [classify] at hy
  split at hy
  · contradiction
  split at hy
  · contradiction
  cases hy
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem invalid_prev {f : Format} {y : Nat} (h : ¬(0 < y ∧ y < f.sign)) :
    read f (previous f y) = .nan := by
  have := f.nanSpace
  rw [previous, ite_eq_right h, show 2*f.sign-1 = f.pack true (f.sign-1) by
    simp [pack]; omega, read_pack _ (by omega), ite_eq_left (by omega)]

private theorem pos_value {f : Format} {i : Nat} (hi : 0 < i) :
    0 < value f.n i := by
  simpa [show value f.n 0 = 0 by simp [value]] using increasing f.nt hi

private theorem sub_zero (a : Int) (z : Bool) :
    addend true (.finite a z) = .finite (-a) false := by
  simp [addend, Exact.neg, Exact.add, negative]

/-- Materialize the subtraction as a format-width operation. -/
def operand (f : Format) (nan : Nat) (gt : Bool) (xb : Nat) :=
  if gt then read f (write f .nearest nan ((addend true (read f xb)).scale f.q))
  else (read f xb).neg

theorem operand_exact {f : Format} {xb : Nat} (h : valid f xb = true)
    (nan : Nat) (gt : Bool) (m : Mode) (a b : Exact) :
    fma f m nan a b (operand f nan gt xb) =
      fma f m nan a b (addend gt (read f xb)) := by
  cases gt
  · rfl
  cases hx : f.classify xb with
  | nan | negative => simp [valid, hx] at h
  | nonneg x =>
    have bound := classified hx
    obtain ⟨z, hz⟩ := read_nonneg hx
    simp only [operand, hz, nonneg, fma, ↓reduceIte]
    split
    · have inf : read f (f.pack true f.inf) = .infinity true := by
        rw [read_pack _ f.room]; simp
      simp [addend, Exact.neg, Exact.add, Exact.scale, write, inf]
    · rw [sub_zero, read_negated (by omega), canonical_add]

private theorem sign_diff (mode : Mode) (gt : Bool) (a b : Nat) (za zb : Bool)
    (safe : za = false ∨ gt = true) (q : Nat) :
    sign mode ((Exact.finite ↑a za).add mode ((addend gt (.finite ↑b zb)).scale q)) =
      some (decide (a < b * 2^q)) := by
  have aux (s : Bool) (hs : za = false ∨ s = false) :
      sign mode ((Exact.finite ↑a za).add mode ((Exact.finite (-↑b) s).scale q)) =
        some (decide (a < b * 2^q)) := by
    simp only [sign, Exact.add, Exact.scale, Int.neg_mul, ← Int.natCast_mul,
      Option.some.injEq]
    generalize b * 2^q = c
    apply Bool.eq_iff_iff.mpr
    cases mode <;> simp [negative, show (Mode.downward == Mode.nearest) = false from rfl]
    · rcases hs with rfl | rfl <;> simp <;> omega
    · omega
  cases gt
  · exact aux (!zb) (by simp_all)
  · rw [sub_zero]
    exact aux false (.inr rfl)

private def decideSign (f : Format) (mode : Mode) (gt : Bool) (x : Nat) (z : Bool)
    (p : Exact) :=
  sign mode (p.add mode ((addend gt (nonneg f x z)).scale f.q))

private theorem finite_product (f : Format) (mode : Mode) (gt : Bool)
    (x : Nat) (z : Bool) (a : Nat) (za : Bool) (safe : za = false ∨ gt = true) :
    decideSign f mode gt x z (.finite ↑a za) =
      some (decide (x = f.inf ∨ a < radicand f.n f.q x)) := by
  unfold decideSign nonneg
  split
  next h =>
    cases gt <;> simp [h, addend, Exact.neg, Exact.add, Exact.scale, sign]
  next h =>
    simp only [sign_diff mode gt _ _ _ _ safe, radicand, h, false_or]

private theorem product_lt {f : Format} {x y : Nat} (hx : x ≤ f.inf)
    (pos : 0 < y) (hy : y < f.inf) :
    (x = f.inf ∨ product f.n (y-1) < radicand f.n f.q x) ↔ y ≤ sqrt f x := by
  by_cases h : x = f.inf
  · simp [h, sqrt, Nat.le_of_lt hy]
  have hr := (root_correct f.precision (x := x) (last := f.last) (by
    have := f.endpoint; omega) (q := f.q) (by rw [f.endpoint]; exact f.one)).2
  rw [sqrt, ite_eq_right h, ← (root_iff f.precision).mp hr]
  omega

private theorem product_gt {f : Format} {x y : Nat} (hx : x ≤ f.inf) (hy : y < f.inf) :
    (x = f.inf ∨ value f.n (min (y+1) f.last) * value f.n y < radicand f.n f.q x) ↔
      y < sqrt f x := by
  by_cases h : x = f.inf
  · simp [h, sqrt, hy]
  have := f.endpoint
  have xf : x ≤ f.last := by omega
  have ⟨bound, hr⟩ := root_correct f.precision xf (q := f.q) (by rw [f.endpoint]; exact f.one)
  rw [sqrt, ite_eq_right h, Nat.mul_comm]
  by_cases ys : y = f.last
  · rw [ys, Nat.min_eq_right (by omega)]
    have : radicand f.n f.q x ≤ value f.n f.last * value f.n f.last :=
      Nat.mul_le_mul (monotone f.nt xf) f.oneFinite
    omega
  rw [Nat.min_eq_left (by omega), (root_iff f.precision).mp hr y, product]
  omega

private def prod (f : Format) (gt : Bool) (y : Nat) :=
  (read f (neighbor f gt y)).mul (read f y)

private theorem nan_left (a : Exact) : Exact.nan.mul a = .nan := by cases a <;> rfl
private theorem nan_right (a : Exact) : a.mul .nan = .nan := by cases a <;> rfl

private theorem sign_nan (f : Format) (m : Mode) (gt : Bool) (x : Nat) (z : Bool) :
    decideSign f m gt x z .nan = none := by
  unfold decideSign
  cases (addend gt (nonneg f x z)).scale f.q <;> rfl

private theorem following_small {f : Format} {y : Nat} (h : y ≤ f.inf) :
    following f y = min (y+1) f.last := by
  have := f.nanSpace
  rw [following, ite_eq_right (by omega)]

private theorem finite_gt {f : Format} {yb y x : Nat} (m : Mode) (z : Bool)
    (hx : x ≤ f.inf) (hy : f.classify yb = .nonneg y) (h : y < f.inf) :
    decideSign f m true x z (prod f true yb) = some true ↔ y < sqrt f x := by
  obtain ⟨s, hs⟩ := read_nonneg hy
  rw [nonneg, ite_eq_right (Nat.ne_of_lt h)] at hs
  have hf : following f yb < f.inf := by
    have := f.endpoint
    unfold following
    omega
  have same : value f.n (following f yb) * value f.n y =
      value f.n (min (y+1) f.last) * value f.n y := by
    by_cases pos : 0 < y
    · rw [read_positive hy pos, following_small (Nat.le_of_lt h)]
    · simp [Nat.eq_zero_of_not_pos pos, value]
  change decideSign f m true x z ((read f (following f yb)).mul (read f yb)) = _ ↔ _
  rw [read_finite hf, hs, Exact.mul, ← Int.natCast_mul, same, finite_product _ _ _ _ _ _ _ (.inr rfl)]
  exact Option.some.injEq .. |>.to_iff.trans (decide_eq_true_iff.trans (product_gt hx h))

private theorem finite_lt {f : Format} {yb y x : Nat} (m : Mode) (z : Bool)
    (hx : x ≤ f.inf) (hy : f.classify yb = .nonneg y) (h : y < f.inf) :
    decideSign f m false x z (prod f false yb) = some false ↔ sqrt f x < y := by
  change decideSign f m false x z ((read f (previous f yb)).mul (read f yb)) = _ ↔ _
  by_cases pos : 0 < y
  · have lt := Nat.lt_trans h f.room
    rw [read_positive hy pos, previous, ite_eq_left ⟨pos, lt⟩,
        read_finite (show y-1 < f.inf by omega), read_finite h, Exact.mul, ← Int.natCast_mul]
    have safe (i : Nat) : negative (↑i) false = false := by
      simp [negative, show ¬((i : Int) < 0) by omega]
    rw [safe, safe, Bool.xor_false, finite_product _ _ _ _ _ _ _ (.inl rfl)]
    have eq : value f.n (y-1) * value f.n y = product f.n (y-1) := by
      rw [product, Nat.sub_add_cancel pos]
    rw [eq, Option.some.injEq, decide_eq_false_iff_not, product_lt hx pos h]
    omega
  · have bad : ¬(0 < yb ∧ yb < f.sign) := by
      rintro ⟨a, b⟩
      simp [classify, Nat.mod_eq_of_lt b, Nat.not_le.mpr b] at hy
      split at hy <;> first | contradiction | cases hy; omega
    rw [invalid_prev bad, nan_left, sign_nan]
    simp [Nat.eq_zero_of_not_pos pos]

private theorem infinity_threshold (f : Format) (m : Mode) (gt : Bool) {x : Nat}
    (z : Bool) (hx : x ≤ f.inf) :
    decideSign f m gt x z (prod f gt f.inf) = some gt ↔
      if gt then f.inf < sqrt f x else sqrt f x < f.inf := by
  have nb : neighbor f gt f.inf = f.last := by
    cases gt
    · change previous f f.inf = _
      rw [previous, ite_eq_left ⟨f.pos, f.room⟩]
      rfl
    · change following f f.inf = _
      rw [following_small (Nat.le_refl _), Nat.min_eq_right (by have := f.endpoint; omega)]
  have inf : read f f.inf = .infinity false := by
    simp [Fused.read, Nat.mod_eq_of_lt f.room, Nat.not_le.mpr f.room]
  have ip : prod f gt f.inf = .infinity false := by
    have vp := pos_value (f := f) f.last_pos
    rw [prod, nb, read_finite (by have := f.endpoint; omega), inf, Exact.mul]
    simp [negative, Nat.ne_of_gt vp, show ¬((value f.n f.last : Int) < 0) by omega]
  rw [ip]
  by_cases h : x = f.inf
  · cases gt <;> simp [decideSign, nonneg, h, sqrt, addend, Exact.neg, Exact.scale, Exact.add, sign]
  · have := f.endpoint
    have b := (root_correct f.precision (x := x) (last := f.last) (by omega)
      (q := f.q) (by rw [f.endpoint]; exact f.one)).1
    cases gt <;> simp [decideSign, nonneg, h, sqrt, addend, Exact.neg, Exact.scale, Exact.add, sign]
      <;> omega

private theorem negative_threshold {f : Format} {yb : Nat} (m : Mode) (gt : Bool)
    (x : Nat) (z : Bool) (word : yb < 2*f.sign) (hy : f.classify yb = .negative) :
    decideSign f m gt x z (prod f gt yb) = some gt ↔ gt = true := by
  obtain ⟨s, y, hyb, rfl⟩ := Format.words word
  rw [Format.classify_pack _ hyb] at hy
  split at hy
  · contradiction
  next h =>
    split at hy
    next hs =>
      obtain ⟨rfl, ne⟩ := hs
      have := f.nanSpace
      have := f.endpoint
      cases gt
      · change decideSign f m false x z
          ((read f (previous f (f.pack true y))).mul _) = _ ↔ _
        rw [invalid_prev (by simp [pack]), nan_left, sign_nan]
        simp
      · have nb : neighbor f true (f.pack true y) = f.last := by
          change following f (f.sign + y) = _
          rw [following, ite_eq_right (by omega), Nat.min_eq_right (by omega)]
        have vp := pos_value (f := f) f.last_pos
        rw [prod, nb, read_finite (by omega), read_pack true hyb, ite_eq_right h]
        by_cases inf : y = f.inf
        · rw [ite_eq_left inf, Exact.mul, ite_eq_right (by omega)]
          simp only [negative, show ¬((value f.n f.last : Int) < 0) by omega,
            decide_false, Bool.and_false, Bool.or_self, Bool.xor_false]
          unfold decideSign nonneg
          split <;> simp [addend, Exact.neg, Exact.add, Exact.scale, sign]
        · rw [ite_eq_right inf, ite_eq_left (show true = true from rfl), Exact.mul]
          have vy := pos_value (f := f) (Nat.pos_of_ne_zero ne)
          have neg : (value f.n f.last : Int) * -↑(value f.n y) < 0 :=
            Int.mul_neg_of_pos_of_neg (by omega) (by omega)
          unfold decideSign nonneg
          split
          · simp [addend, Exact.neg, Exact.add, Exact.scale, sign]
          · have sum : (value f.n f.last : Int) * -↑(value f.n y) +
                  -↑(value f.n x) * ↑(2^f.q : Nat) < 0 :=
              Int.add_neg_of_neg_of_nonpos neg
                (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _))
            rw [sub_zero, Exact.scale, Exact.add, sign, negative, decide_eq_true sum]
            simp
    · contradiction

/-- Both dynamic ordered tests agree with nearest-even square root for
all input words. Allow any NaN sign and payload in the fused result. -/
theorem correct {f : Format} (m : Mode) (gt : Bool) {nan xb yb : Nat}
    (hn : f.inf < nan % f.sign) (word : yb < 2*f.sign) :
    test f m nan gt xb yb = decide (source f xb yb = if gt then .gt else .lt) := by
  apply Bool.eq_iff_iff.mpr
  unfold test valid source
  cases hx : f.classify xb with
  | nan | negative => cases gt <;> simp
  | nonneg x =>
    obtain ⟨z, hz⟩ := read_nonneg hx
    have bx := classified hx
    simp only [Bool.true_and, beq_iff_eq, decide_eq_true_eq, residual, fma, hz, inspect_write hn]
    change decideSign f m gt x z (prod f gt yb) = some gt ↔ _
    cases hy : f.classify yb with
    | nan =>
      have n : read f yb = .nan := by
        simp only [classify] at hy
        split at hy
        next h => simp [Fused.read, h]
        split at hy <;> contradiction
      rw [prod, n, nan_right, sign_nan]
      cases gt <;> simp
    | negative =>
      rw [negative_threshold m gt x z word hy]
      cases gt <;> simp
    | nonneg y =>
      suffices ans : decideSign f m gt x z (prod f gt yb) = some gt ↔
          if gt then y < sqrt f x else sqrt f x < y by
        rw [ans]
        rcases Nat.lt_trichotomy (sqrt f x) y with a | a | a
        · cases gt <;> simp [a, Nat.not_lt.mpr (Nat.le_of_lt a)]
        · cases gt <;> simp [a]
        · cases gt <;> simp [a, Nat.not_lt.mpr (Nat.le_of_lt a)]
      rcases Nat.eq_or_lt_of_le (classified hy) with inf | fin
      · rw [read_positive hy (by have := f.pos; omega), inf]
        exact infinity_threshold f m gt z bx
      · cases gt
        · exact finite_lt m z bx hy fin
        · exact finite_gt m z bx hy fin

end AsIf.RootFMA
