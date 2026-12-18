import AsIf.Optimizations.IoUHalf
import AsIf.Optimizations.DivideCheck

/-!
Eliminate a subtraction and division together in a comparison.
For c = 1/2 or 1 and arbitrary signed input words, compare

    RN(x / RN(y - x)) > c

by taking the sign of `fma(1 + 1/c, x, -y)` in the direction specified
by `x > y`. Both comparisons are ordered and strict. For equal nonzero
finite inputs RNE gives the divisor +0. The unnegated branch is required
at equality, including for negative inputs.
-/

namespace AsIf.Division.Difference
open Grid Ordered Fused NMS.IoU

variable {f : Format} {p bias a b k c r m nan : Nat}

def original (f : Format) (c n₀ n₁ x y : Nat) :=
  gt f (divide f n₁ x (sub f n₀ y x)) c

def residual (f : Format) (m n₂ x y : Nat) :=
  fma f .nearest n₂ (read f m) (read f x) (read f y).neg

def select (f : Format) (x y z : Nat) :=
  if gt f x y then gt f 0 z else gt f z 0

def fused (f : Format) (m n₂ x y : Nat) :=
  select f x y (residual f m n₂ x y)

/-- Use W as an upper bound on a nonnegative exact difference. -/
theorem round_le {w z : Nat} (hw : w ≤ f.inf) (le : z ≤ value f.n w) :
    round f 1 z ≤ w := by
  apply Nat.le_trans _ (Nat.le_of_eq (round_exact f (by decide : 0 < 1) hw))
  exact round_mono f (by decide) (by decide) (by simpa)

/-- When the target denominator is x itself, both x and y are
multiples of the spacing at x. The point below x is at least as close. -/
theorem difference_one (le : a ≤ b) (hb : b < f.inf) :
    value f.n (round f 1 (value f.n b - value f.n a)) < value f.n a ↔
      value f.n b < 2 * value f.n a := by
  rw [← Nat.not_le, le_value f.nt, Nat.not_le]
  constructor
  · intro lt
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_le.mpr lt (round_ge (by omega) (by omega))
  intro hi
  have ap : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h, value] at hi
  have dvd : spacing f.n a ∣ value f.n b := by
    rw [AsIf.Dyadic.fields]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right
      (Nat.div_le_div_right le) 1)) _
  obtain ⟨u, hu⟩ := dvd
  rw [Nat.mul_comm] at hu
  have gap : value f.n b + spacing f.n a ≤ 2*value f.n a := by
    have eq : value f.n a = AsIf.Dyadic.mant f.n a * spacing f.n a := rfl
    rw [hu, eq, ← Nat.mul_assoc] at hi
    have lt := Nat.lt_of_mul_lt_mul_right hi
    rw [hu, eq, ← Nat.mul_assoc, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  have prev := step f.nt (a-1)
  rw [Nat.sub_add_cancel ap] at prev
  have space : spacing f.n (a-1) ≤ spacing f.n a := Nat.pow_le_pow_right
    (by decide) (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le a 1)) 1)
  have := round_le (f := f) (w := a-1) (z := value f.n b - value f.n a)
    (by omega) (by omega)
  omega

/-- The small-y half case follows by monotonicity, including subnormals.
Above 2x use the parity-sensitive triple-gap result. -/
theorem cut (layout : Format.Binary f p bias) (ok : k = 0 ∨ k = 1)
    (le : a ≤ b) (hb : b < f.inf) :
    value f.n (round f 1 (value f.n b - value f.n a)) < value f.n a * 2^k ↔
      value f.n b < (2^k+1) * value f.n a := by
  rcases ok with rfl | rfl
  · simpa using difference_one le hb
  rw [Nat.pow_one, Nat.mul_comm (value f.n a)]
  by_cases big : 2*value f.n a ≤ value f.n b
  · exact difference_half layout hb big
  have le' := monotone f.nt le
  have := monotone f.nt (round_le (f := f) (w := a) (z := value f.n b - value f.n a)
    (by omega) (by omega))
  omega

private def num (f : Format) (s : Bool) (a : Nat) : Int :=
  if s then -↑(value f.n a) else ↑(value f.n a)

private def interval (f : Format) (k : Nat) (s t : Bool) (a b : Nat) : Prop :=
  (s = t ∧ a ≤ b ∧ (s = false ∨ a < b)) ∧ value f.n b < (2^k+1)*value f.n a

private theorem fin (s : Bool) (ha : a < f.inf) :
    read f (f.pack s a) = .finite (num f s a) s := by
  rw [read_pack s (Nat.lt_trans ha f.room), ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

private def direction (f : Format) (s t : Bool) (a b : Nat) :=
  negative (num f t b - num f s a) (negative (num f t b) t && negative (-num f s a) (!s))

/-- Exact nonzero cancellation has sign +0 under RNE. In particular,
when both inputs are negative, equality is on the excluded side. -/
private theorem direction_eq (f : Format) (s t : Bool) (ha : 0 < a) (b : Nat) :
    (s ^^ direction f s t a b) = false ↔ s = t ∧ a ≤ b ∧ (s = false ∨ a < b) := by
  have := positive f.nt ha
  have := le_value f.nt (i := a) (j := b)
  have := le_value f.nt (i := b) (j := a)
  cases s <;> cases t <;> simp [direction, num, negative] <;> omega

private theorem original_iff (layout : Format.Binary f p bias) (ok : k = 0 ∨ k = 1)
    (power : Power f k c r) (n₀ : Nat) (hn : f.inf < nan % f.sign)
    (s t : Bool) (ha : a < f.inf) (hb : b < f.inf) :
    original f c n₀ nan (f.pack s a) (f.pack t b) = true ↔ interval f k s t a b := by
  let d := (num f t b - num f s a).natAbs
  have hd := (round_correct f (by decide : 0 < 1) d).1
  rw [original, sub, fin s ha, fin t hb, Exact.neg, Exact.add, ← Int.sub_eq_add_neg,
    Sum.write_scaled, Division.source power.normal power.finite hn s _ (Nat.lt_trans ha f.room)
      (Nat.lt_of_le_of_lt hd f.room), decide_eq_true_eq, power_gt power]
  change (a ≤ f.inf ∧ round f 1 d < f.inf ∧ (s ^^ direction f s t a b) = false ∧
    (a = f.inf ∨ value f.n (round f 1 d) < value f.n a * 2^k)) ↔ _
  simp only [Nat.le_of_lt ha, true_and, Nat.ne_of_lt ha, false_or, interval]
  by_cases zero : a = 0
  · simp [zero, value]
  rw [direction_eq f s t (by omega)]
  by_cases valid : s = t ∧ a ≤ b ∧ (s = false ∨ a < b)
  · obtain ⟨rfl, le, _⟩ := valid
    have mag : d = value f.n b - value f.n a := by
      have := monotone f.nt le
      cases s <;> simp only [d, num, ↓reduceIte, Bool.false_eq_true] <;> omega
    have small := Nat.lt_of_le_of_lt
      (round_le (Nat.le_of_lt hb) (Nat.sub_le (value f.n b) (value f.n a))) hb
    simp only [mag, small, true_and, cut layout ok le hb]
  · simp only [valid, false_and, and_false]

theorem negative_write (f : Format) (v : Int) (z : Bool) (nan : Nat) :
    gt f 0 (write f .nearest nan ((Exact.finite v z).scale f.q)) = decide (v < 0) := by
  have zc : word f 0 = zero f := word_pack f false (Nat.zero_le _)
  have lim := (round_correct f (by decide : 0 < 1) v.natAbs).1
  rw [Sum.write_scaled, gt, word_pack f _ lim, zc]
  have := Format.Binary.to_zero f (by decide : 0 < 1) v.natAbs
  apply Bool.eq_iff_iff.mpr
  simp [negative, signed, zero]
  split <;> omega

private theorem residual_eq (coef : Residual.Coefficient f c m) (s t : Bool)
    (ha : a < f.inf) (hb : b < f.inf) (n₂ : Nat) :
    ∃ z, residual f m n₂ (f.pack s a) (f.pack t b) = write f .nearest n₂
      ((Exact.finite (↑c * num f s a - num f t b) z).scale f.q) := by
  rw [residual, fma, read_pos coef.finite, fin s ha, fin t hb, coef.exact,
      Exact.neg, Exact.scale, Exact.mul, Exact.add]
  have e : ↑(c * 2^f.q : Nat) * num f s a + -num f t b * ↑(2^f.q : Nat) =
      (↑c * num f s a - num f t b) * ↑(2^f.q : Nat) := by
    rw [Int.sub_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.natCast_mul, Int.mul_right_comm]
  rw [e]
  exact ⟨_, rfl⟩

private theorem fused_iff (ok : k = 0 ∨ k = 1)
    (coef : Residual.Coefficient f (2^k+1) m) (s t : Bool)
    (ha : a < f.inf) (hb : b < f.inf) (n₂ : Nat) :
    fused f m n₂ (f.pack s a) (f.pack t b) = true ↔ interval f k s t a b := by
  obtain ⟨z, eq⟩ := residual_eq coef s t ha hb n₂
  rw [fused, eq, select, negative_write, NMS.IoU.sign, gt, word_pack _ _ (Nat.le_of_lt ha),
    word_pack _ _ (Nat.le_of_lt hb)]
  have ab := le_value f.nt (i := a) (j := b)
  have ba := le_value f.nt (i := b) (j := a)
  have az := le_value f.nt (i := a) (j := 0)
  have bz := le_value f.nt (i := b) (j := 0)
  rw [show value f.n 0 = 0 by simp [value]] at az bz
  rcases ok with rfl | rfl <;> cases s <;> cases t <;>
    simp [interval, num, signed, zero] <;> split <;> omega

variable {n₀ n₁ n₂ : Nat}

private theorem nan_left (hx : f.inf < a % f.sign)
    (hn : f.inf < n₁ % f.sign) (hf : f.inf < n₂ % f.sign) (m c n₀ b : Nat) :
    fused f m n₂ a b = original f c n₀ n₁ a b := by
  have na : read f a = .nan := by simp [Fused.read, hx]
  have res : residual f m n₂ a b = n₂ := by
    rw [residual, fma, na]
    cases read f m <;> cases read f b <;> rfl
  rw [fused, res, original]
  have div : divide f n₁ a (sub f n₀ b a) = n₁ := by simp [divide, hx]
  rw [div, select]
  split <;> simp [gt, word_nan hn, word_nan hf]

private theorem nan_right (hy : f.inf < b % f.sign)
    (hs : f.inf < n₀ % f.sign) (hn : f.inf < n₁ % f.sign)
    (hf : f.inf < n₂ % f.sign) (m c a : Nat) :
    fused f m n₂ a b = original f c n₀ n₁ a b := by
  have nb : read f b = .nan := by simp [Fused.read, hy]
  have res : residual f m n₂ a b = n₂ := by
    rw [residual, fma, nb]
    cases (read f m).mul (read f a) <;> rfl
  have sub' : sub f n₀ b a = n₀ := by
    rw [sub, nb]
    cases read f a <;> rfl
  simp [fused, res, original, sub', divide, hs, select, gt, word_nan hn, word_nan hf]

private theorem inf (f : Format) (s : Bool) : read f (f.pack s f.inf) = .infinity s := by
  rw [read_pack s f.room]
  simp

private theorem inf_mul (coef : Residual.Coefficient f (2^k+1) m) (s : Bool) :
    (read f m).mul (.infinity s) = .infinity s := by
  have pos : 0 < (2^k+1) * 2^f.q := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have pos' : 0 < value f.n m := coef.exact.symm ▸ pos
  rw [read_pos coef.finite, Exact.mul, ite_eq_right (by omega)]
  simp [negative, show ¬ (↑(value f.n m) : Int) < 0 by omega]

private theorem vs_inf (s t : Bool) (ha : a < f.inf) :
    gt f (f.pack s f.inf) (f.pack t a) = !s ∧
    gt f (f.pack t a) (f.pack s f.inf) = s := by
  simp only [gt, word_pack _ _ (Nat.le_refl _), word_pack _ _ (Nat.le_of_lt ha)]
  cases s <;> cases t <;> simp [signed, zero] <;> omega

private theorem select_inf (s : Bool) (a b : Nat) (eq : gt f a b = !s) :
    select f a b (f.pack s f.inf) = false := by
  have h := vs_inf true false f.pos
  have g := vs_inf false false f.pos
  change gt f (f.pack true f.inf) 0 = _ ∧ gt f 0 (f.pack true f.inf) = _ at h
  change gt f (f.pack false f.inf) 0 = _ ∧ gt f 0 (f.pack false f.inf) = _ at g
  cases s <;> simp [select, eq, h, g]

private theorem inf_div (s t : Bool) (hn : f.inf < n₁ % f.sign) (c : Nat) :
    gt f (divide f n₁ (f.pack s f.inf) (f.pack t f.inf)) c = false := by
  simp [divide, (Format.packed s f.room).1, (Format.packed t f.room).1, gt, word_nan hn]

private theorem inf_left (coef : Residual.Coefficient f (2^k+1) m)
    (hn : f.inf < n₁ % f.sign) (n₀ n₂ c : Nat) (s t : Bool) (hb : b < f.inf) :
    fused f m n₂ (f.pack s f.inf) (f.pack t b) =
      original f c n₀ n₁ (f.pack s f.inf) (f.pack t b) := by
  rw [fused, residual, fma, original, sub, inf, fin t hb, inf_mul coef]
  change select f _ _ (f.pack s f.inf) =
    gt f (divide f n₁ (f.pack s f.inf) (f.pack (!s) f.inf)) c
  rw [inf_div _ _ hn, select_inf s _ _ (vs_inf s t hb).1]

private theorem inf_right (coef : Residual.Coefficient f (2^k+1) m) (power : Power f k c r)
    (hn : f.inf < n₁ % f.sign) (n₀ n₂ : Nat) (s t : Bool) (ha : a < f.inf) :
    fused f m n₂ (f.pack s a) (f.pack t f.inf) =
      original f c n₀ n₁ (f.pack s a) (f.pack t f.inf) := by
  rw [fused, residual, fma, original, sub, inf, fin s ha, read_pos coef.finite]
  change select f (f.pack s a) (f.pack t f.inf) (f.pack (!t) f.inf) =
    gt f (divide f n₁ (f.pack s a) (f.pack t f.inf)) c
  rw [select_inf (!t) _ _ (by simp [(vs_inf t s ha).2]),
    Division.source power.normal power.finite hn _ _ (Nat.lt_trans ha f.room) f.room]
  simp

private theorem both_inf (coef : Residual.Coefficient f (2^k+1) m) (hs : f.inf < n₀ % f.sign)
    (hn : f.inf < n₁ % f.sign) (hf : f.inf < n₂ % f.sign) (c : Nat) (s t : Bool) :
    fused f m n₂ (f.pack s f.inf) (f.pack t f.inf) =
      original f c n₀ n₁ (f.pack s f.inf) (f.pack t f.inf) := by
  rw [fused, residual, fma, original, sub, inf, inf, inf_mul coef]
  by_cases eq : s = t
  · subst t
    have div : divide f n₁ (f.pack s f.inf) n₀ = n₁ := by simp [divide, hs]
    have out : select f (f.pack s f.inf) (f.pack s f.inf) n₂ = gt f n₁ c := by
      simp [select, gt, word_nan hf, word_nan hn]
    cases s <;> rw [← div] at out <;> exact out
  · have cmp : gt f (f.pack s f.inf) (f.pack t f.inf) = !s := by
      have := f.pos
      rw [gt, word_pack _ _ (Nat.le_refl _), word_pack _ _ (Nat.le_refl _)]
      cases s <;> cases t <;> simp_all [signed, zero] <;> omega
    have out := (select_inf s _ _ cmp).trans (inf_div s t hn c).symm
    cases s <;> cases t <;> first | contradiction | exact out

theorem correct (layout : Format.Binary f p bias) (ok : k = 0 ∨ k = 1)
    (power : Power f k c r) (coef : Residual.Coefficient f (2^k+1) m)
    (hs : f.inf < n₀ % f.sign) (hn : f.inf < n₁ % f.sign)
    (hf : f.inf < n₂ % f.sign) {x y : Nat} (hx : x < 2*f.sign) (hy : y < 2*f.sign) :
    fused f m n₂ x y = original f c n₀ n₁ x y := by
  obtain ⟨s, a, ha, rfl⟩ := Format.words hx
  obtain ⟨t, b, hb, rfl⟩ := Format.words hy
  by_cases ax : f.inf < a
  · apply nan_left _ hn hf
    rwa [(Format.packed s ha).1]
  by_cases by' : f.inf < b
  · apply nan_right _ hs hn hf
    rwa [(Format.packed t hb).1]
  by_cases ax' : a = f.inf
  · subst a
    by_cases ey : b = f.inf
    · subst b
      exact both_inf coef hs hn hf c s t
    exact inf_left coef hn n₀ n₂ c s t (by omega)
  by_cases ey : b = f.inf
  · subst b
    exact inf_right coef power hn n₀ n₂ s t (by omega)
  have lt : a < f.inf := by omega
  have ub : b < f.inf := by omega
  exact Bool.eq_iff_iff.mpr ((fused_iff ok coef s t lt ub n₂).trans
    (original_iff layout ok power n₀ hn s t lt ub).symm)

/-- Floating negation changes only the sign bit. -/
def flip (f : Format) (x : Nat) :=
  f.pack (!(decide (f.sign ≤ x))) (x % f.sign)

theorem flip_pack {a : Nat} (s : Bool) (ha : a < f.sign) :
    flip f (f.pack s a) = f.pack (!s) a := by
  rw [flip, (Format.packed s ha).1, (Format.packed s ha).2]

theorem read_flip (f : Format) (y : Nat) : read f (flip f y) = (read f y).neg := by
  have ok : y % f.sign < f.sign := Nat.mod_lt _ (Nat.lt_trans f.pos f.room)
  rw [flip, read_pack _ ok, Fused.read]
  dsimp only
  split
  · rfl
  split
  · rfl
  cases decide (f.sign ≤ y) <;> simp [Exact.neg]

theorem flip_gt (f : Format) (z : Nat) : gt f (flip f z) 0 = gt f 0 z := by
  have lt := Nat.mod_lt z (Nat.lt_trans f.pos f.room)
  let s := decide (f.sign ≤ z)
  let a := z % f.sign
  have zero' : word f 0 = zero f := word_pack f false (Nat.zero_le _)
  by_cases big : f.inf < z % f.sign
  · have flipped : f.inf < flip f z % f.sign := by
      rw [flip, (Format.packed _ lt).1]
      exact big
    simp [gt, word_nan big, word_nan flipped]
  have bound : a ≤ f.inf := Nat.le_of_not_gt big
  have key : word f z = signed f s a := by
    rw [← word_pack f s bound]
    have cl : f.classify (f.pack s a) = f.classify z := by
      rw [Format.classify_pack s lt]
      simp [Format.classify, s]
    rw [word, word, Format.rank, Format.rank, cl, (Format.packed s lt).1]
  rw [gt, gt, flip, word_pack _ _ bound, key, zero']
  change decide (0 < zero f ∧ zero f < signed f (!s) a) =
    decide (0 < signed f s a ∧ signed f s a < zero f)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  cases s <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- Shape of the LLVM lowering with `fneg` before the FMA and a
conditional `fneg` before the final ordered comparison. -/
def adjusted (f : Format) (m n₂ x y : Nat) :=
  let z := fma f .nearest n₂ (read f m) (read f x) (read f (flip f y))
  if Division.compare f 2 x y then flip f z else z

theorem adjusted_gt (f : Format) (m n₂ x y : Nat) :
    gt f (adjusted f m n₂ x y) 0 = fused f m n₂ x y := by
  simp only [adjusted, Division.compare_gt, read_flip, fused, residual, select]
  split
  · exact flip_gt ..
  · rfl

theorem lower (layout : Format.Binary f p bias) (ok : k = 0 ∨ k = 1)
    (power : Power f k c r) (coef : Residual.Coefficient f (2^k+1) m)
    (hs : f.inf < n₀ % f.sign) (hn : f.inf < n₁ % f.sign)
    (hf : f.inf < n₂ % f.sign) {x y : Nat} (hx : x < 2*f.sign) (hy : y < 2*f.sign) :
    gt f (adjusted f m n₂ x y) 0 = gt f (divide f n₁ x (sub f n₀ y x)) c :=
  (adjusted_gt ..).trans (correct layout ok power coef hs hn hf hx hy)

theorem verified (layout : Format.Binary f p bias) (ok : k = 0 ∨ k = 1)
    (power : Power f k c r) (coef : Residual.Coefficient f (2^k+1) m)
    (hs : f.inf < n₀ % f.sign) (hn : f.inf < n₁ % f.sign)
    (hf : f.inf < n₂ % f.sign) {x y : Nat} (hx : x < 2*f.sign) (hy : y < 2*f.sign)
    (inclusive invert swap : Bool) :
    (if invert then !Division.compare f 2 (adjusted f m n₂ x y) 0
      else Division.compare f 2 (adjusted f m n₂ x y) 0) =
      reference f (predicate inclusive invert swap) swap (divide f n₁ x (sub f n₀ y x))
        (c + inclusive.toNat) :=
  Division.verified power.finite inclusive invert swap
    (lower layout ok power coef hs hn hf hx hy)

section Promoted
open Promote

/-- Normalize the *double* comparison, then test for one of the two
float cutoffs. Both threshold intervals include non-float doubles. -/
theorem promoted (ok : k = 0 ∨ k = 1) (power : Power F k c r)
    (coef : Residual.Coefficient F (2^k+1) m) (hs : F.inf < n₀ % F.sign)
    (hn : F.inf < n₁ % F.sign) (bn : n₁ < 2*F.sign) (hf : F.inf < n₂ % F.sign)
    {n₃ : Nat} (he : G.inf < n₃ % G.sign) (x y : Word) (u : Wide)
    (range : accept u = true) (eq : (floor32 u).toNat = c) (inclusive invert swap : Bool) :
    (if invert then !Division.compare F 2 (adjusted F m n₂ x.toNat y.toNat) 0
      else Division.compare F 2 (adjusted F m n₂ x.toNat y.toNat) 0) =
      reference G (predicate inclusive invert swap) swap
        (Odd.widen single.toExtension n₃ (divide F n₁ x.toNat (sub F n₀ y.toNat x.toNat)))
        (u.toNat + inclusive.toNat) := by
  have lt := Nat.lt_of_lt_of_le ((accepted u).mp range).2 float_double.limit
  apply Division.verified lt
  rw [floor_gt float_double ((accepted u).mp range) he (divide_bound bn ..),
    ← (cut_eq u range).1, eq]
  exact lower Format.Binary.single ok power coef hs hn hf x.isLt y.isLt

end Promoted

/-- Two concrete operations for each of the four interchange formats. -/
def Both (f : Format) (c₁ c₂ m₂ m₃ : Nat) : Prop :=
  ∀ n₀ n₁ n₂, f.inf < n₀ % f.sign → f.inf < n₁ % f.sign → f.inf < n₂ % f.sign →
    ∀ x y, x < 2*f.sign → y < 2*f.sign →
    gt f (adjusted f m₃ n₂ x y) 0 = original f c₁ n₀ n₁ x y ∧
    gt f (adjusted f m₂ n₂ x y) 0 = original f c₂ n₀ n₁ x y

theorem both (layout : Format.Binary f p bias) {c₁ c₂ m₂ m₃ : Nat}
    (half : Power f 1 c₁ m₂) (one : Power f 0 c₂ c₂)
    (two : Residual.Coefficient f 2 m₂) (three : Residual.Coefficient f 3 m₃) :
    Both f c₁ c₂ m₂ m₃ := by
  intro _ _ _ hs hn hf _ _ hx hy
  exact ⟨lower layout (.inr rfl) half three hs hn hf hx hy,
    lower layout (.inl rfl) one two hs hn hf hx hy⟩

theorem binary16 : Both .binary16 0x3800 0x3c00 0x4000 0x4200 :=
  both Format.Binary.half (by constructor <;> decide) (by constructor <;> decide)
    (by constructor <;> decide) (by constructor <;> decide)

theorem bfloat16 : Both .bfloat16 0x3f00 0x3f80 0x4000 0x4040 :=
  both Format.Binary.bfloat (by constructor <;> decide) (by constructor <;> decide)
    (by constructor <;> decide) (by constructor <;> decide)

theorem binary32 : Both .binary32 0x3f000000 0x3f800000 0x40000000 0x40400000 :=
  both Format.Binary.single (by constructor <;> decide) (by constructor <;> decide)
    (by constructor <;> decide) (by constructor <;> decide)

set_option exponentiation.threshold 4096 in
theorem binary64 : Both .binary64 0x3fe0000000000000 0x3ff0000000000000
    0x4000000000000000 0x4008000000000000 :=
  both Format.Binary.double (by constructor <;> decide) (by constructor <;> decide)
    (by constructor <;> decide) (by constructor <;> decide)

section Counterexamples
local notation "F" => Format.binary32
local notation "N" => (0x7fc00000 : Nat)

theorem quarter :
    let x := 0x3f800001
    let y := 0x40a00001
    sub F N y x = 0x40800001 ∧
    original F 0x3e800000 N N x y = false ∧
    fused F 0x40a00000 N x y = true := by decide +kernel

theorem three_quarters :
    let x := 0x3f400002
    let y := 0x3fe00002
    sub F N y x = 0x3f800001 ∧
    original F 0x3f400000 N N x y = false ∧
    3*value Format.binary32.n y < 7*value Format.binary32.n x := by decide +kernel

theorem cancellation :
    original F 0x3f000000 N N 0x3f800000 0x3f800000 = true ∧
    original F 0x3f000000 N N 0xbf800000 0xbf800000 = false ∧
    original F 0x3f000000 N N 0x3f800000 0 = false ∧
    gt F (residual F 0x40400000 N 0x3f800000 0) 0 = true := by decide +kernel

theorem plus :
    let x := 0x3f800000
    let above := 0x3f800001
    let below := 0x3f7fffff
    Sum.add F N x above = 0x40000000 ∧ Sum.add F N x below = 0x40000000 ∧
    divide F N x (Sum.add F N x above) = 0x3f000000 ∧
    divide F N x (Sum.add F N x below) = 0x3f000000 := by decide +kernel

end Counterexamples
end AsIf.Division.Difference
