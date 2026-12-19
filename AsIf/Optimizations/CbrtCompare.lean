import AsIf.Float.Cbrt

/-!
Exact elimination of `cbrt(x)` in IEEE-754 ordered and unordered comparisons
against any constant threshold `c` on any binary interchange `Format`.

Because `cbrt` is odd, monotone, preserves `±0`, `±∞`, and NaN, and admits
zero halfway ties (`Cbrt.no_tie`), every comparison `cbrt(x) <cmp> c` collapses
with zero rounding ambiguity to a single IEEE-754 comparison of `x` against an
exact preimage threshold `cut f k` (computed by bisecting `8 * cubeRadicand f a <
midpoint8 f.n k` over `[0, f.inf]`).

This holds uniformly for positive, zero, negative, subnormal, huge, and
infinite thresholds, including the boundary case `cut f k = f.inf` (where
no finite float reaches `k + 1`, so `cut f k` represents `+∞` or `-∞`).
-/

namespace AsIf.CbrtCompare
open Grid Format Cbrt Ordered

/-- Exact preimage cut `cut f k ∈ [1, f.inf]`:
for every finite nonnegative code `a < f.inf`,
  `a < cut f k  ↔  8 * cubeRadicand f a < midpoint8 f.n k  ↔  mag f a ≤ k`. -/
def cut (f : Format) (k : Nat) : Nat :=
  bisect (fun a => decide (8 * cubeRadicand f a < midpoint8 f.n k)) 0 f.inf

theorem cut_correct (f : Format) (k : Nat) :
    cut f k ≤ f.inf ∧
      ∀ a, a < f.inf → (a < cut f k ↔ 8 * cubeRadicand f a < midpoint8 f.n k) := by
  let p a := decide (8 * cubeRadicand f a < midpoint8 f.n k)
  have init : Initial p := by
    intro i j lt
    simp only [p, decide_eq_true_eq]
    have hval := increasing f.nt lt
    have hrad : cubeRadicand f i < cubeRadicand f j :=
      Nat.mul_lt_mul_of_pos_right hval (Nat.pow_pos (by decide))
    omega
  have ⟨_, b, edge⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨b, fun a ha => (edge a (Nat.zero_le _) ha).trans decide_eq_true_iff⟩

/-- Every cut is strictly positive (`1 ≤ cut f k`), because `0` has `cubeRadicand = 0`
while every `midpoint8 f.n k ≥ 1`. -/
theorem cut_pos (f : Format) (k : Nat) : 0 < cut f k := by
  rw [(cut_correct f k).2 0 f.pos]
  unfold cubeRadicand midpoint8
  have hv0 : value f.n 0 = 0 := by simp [value]
  have hinc : value f.n 0 < value f.n (k + 1) := increasing f.nt (Nat.zero_lt_succ k)
  have hpos : 0 < (value f.n k + value f.n (k + 1)) ^ 3 := Nat.pow_pos (by omega)
  simp [hv0, hpos]

/-- Exact characterization of `mag f a ≤ k` in terms of `cut f k`. -/
theorem mag_le_iff_lt_cut (f : Format) {a k : Nat} (ha : a < f.inf) (hk : k < f.inf) :
    mag f a ≤ k ↔ a < cut f k := by
  have hnot := not_congr (mag_lt_iff f (x := a) hk)
  have hnt := no_tie f a k
  have hcut := (cut_correct f k).2 a ha
  omega

/-- Exact characterization of `mag f a < r` for `0 < r < f.inf`. -/
theorem mag_lt_iff_lt_cut (f : Format) {a r : Nat} (ha : a < f.inf) (hr0 : 0 < r) (hr : r < f.inf) :
    mag f a < r ↔ a < cut f (r - 1) := by
  rw [show mag f a < r ↔ mag f a ≤ r - 1 by omega]
  exact mag_le_iff_lt_cut f ha (by omega)

/-- Exact characterization of `r < mag f a` for `r < f.inf`. -/
theorem lt_mag_iff_cut_le (f : Format) {a r : Nat} (ha : a < f.inf) (hr : r < f.inf) :
    r < mag f a ↔ cut f r ≤ a := by
  have := mag_le_iff_lt_cut f ha hr
  omega

/-- Exact characterization of `r ≤ mag f a` for `0 < r < f.inf`. -/
theorem le_mag_iff_cut_le (f : Format) {a r : Nat} (ha : a < f.inf) (hr0 : 0 < r) (hr : r < f.inf) :
    r ≤ mag f a ↔ cut f (r - 1) ≤ a := by
  have := mag_lt_iff_lt_cut f ha hr0 hr
  omega

/-- Helper relating `Ordered.word f x` directly to sign and magnitude of `x < 2 * f.sign`. -/
private theorem word_decomp (f : Format) {x : Nat} (hx : x < 2 * f.sign) :
    Ordered.word f x =
      let a := x % f.sign
      let neg := decide (f.sign ≤ x)
      if f.inf < a then 0
      else Ordered.signed f neg a := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words hx
  have ⟨hmod, hneg⟩ := Format.packed s hm
  simp only [hmod, hneg]
  by_cases hnan : f.inf < m
  · simp [hnan, Ordered.word_nan (by rw [hmod]; exact hnan)]
  · simp [hnan, Ordered.word_pack f s (Nat.le_of_not_gt hnan)]

/-! ### Exact Comparison Elimination Theorems (`<`, `<=`, `>`, `>=`)

Every theorem below covers ALL IEEE-754 bit patterns `x < 2 * f.sign`, including
`NaN`, `±∞`, `±0`, subnormals, and negative values. -/

/-- `cbrt(x) < +r` (`0 < r < f.inf`) iff `x < +(cut f (r - 1))`. -/
theorem cbrt_lt_pos {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordLt f (cbrt f nan x) (f.pack false r) =
      Ordered.ordLt f x (f.pack false (cut f (r - 1))) := by
  have hcut_le := (cut_correct f (r - 1)).1
  have hcut_pos := cut_pos f (r - 1)
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordLt, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f false (Nat.le_of_lt hr), Ordered.word_pack f false hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := mag_lt_iff_lt_cut f ha hr0 hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) < ±0` iff `x < 0`. -/
theorem cbrt_lt_zero {f : Format} {nan x : Nat} (s : Bool)
    (hn : f.inf < nan % f.sign) (hx : x < 2 * f.sign) :
    Ordered.ordLt f (cbrt f nan x) (f.pack s 0) =
      Ordered.ordLt f x (f.pack false 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordLt, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f s (Nat.zero_le _), Ordered.word_pack f false (Nat.zero_le _)]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> have := f.pos <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      by_cases ha0 : a = 0
      · subst ha0
        rw [mag_zero]
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero]
      · have hpos := mag_pos f (Nat.pos_of_ne_zero ha0)
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) < -r` (`0 < r < f.inf`) iff `x ≤ -(cut f r)`. -/
theorem cbrt_lt_neg {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordLt f (cbrt f nan x) (f.pack true r) =
      Ordered.ordLe f x (f.pack true (cut f r)) := by
  have hcut_le := (cut_correct f r).1
  have hcut_pos := cut_pos f r
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordLt, Ordered.ordLe, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f true (Nat.le_of_lt hr), Ordered.word_pack f true hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan, Ordered.signed, Ordered.zero]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := lt_mag_iff_cut_le f ha hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) ≤ +r` (`0 < r < f.inf`) iff `x < +(cut f r)`. -/
theorem cbrt_le_pos {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordLe f (cbrt f nan x) (f.pack false r) =
      Ordered.ordLt f x (f.pack false (cut f r)) := by
  have hcut_le := (cut_correct f r).1
  have hcut_pos := cut_pos f r
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordLe, Ordered.ordLt, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f false (Nat.le_of_lt hr), Ordered.word_pack f false hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := mag_le_iff_lt_cut f ha hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) ≤ ±0` iff `x ≤ 0`. -/
theorem cbrt_le_zero {f : Format} {nan x : Nat} (s : Bool)
    (hn : f.inf < nan % f.sign) (hx : x < 2 * f.sign) :
    Ordered.ordLe f (cbrt f nan x) (f.pack s 0) =
      Ordered.ordLe f x (f.pack false 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordLe, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f s (Nat.zero_le _), Ordered.word_pack f false (Nat.zero_le _)]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> have := f.pos <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      by_cases ha0 : a = 0
      · subst ha0
        rw [mag_zero]
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero]
      · have hpos := mag_pos f (Nat.pos_of_ne_zero ha0)
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) ≤ -r` (`0 < r < f.inf`) iff `x ≤ -(cut f (r - 1))`. -/
theorem cbrt_le_neg {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordLe f (cbrt f nan x) (f.pack true r) =
      Ordered.ordLe f x (f.pack true (cut f (r - 1))) := by
  have hcut_le := (cut_correct f (r - 1)).1
  have hcut_pos := cut_pos f (r - 1)
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordLe, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f true (Nat.le_of_lt hr), Ordered.word_pack f true hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan, Ordered.signed, Ordered.zero]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := le_mag_iff_cut_le f ha hr0 hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) > +r` (`0 < r < f.inf`) iff `x ≥ +(cut f r)`. -/
theorem cbrt_gt_pos {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordGt f (cbrt f nan x) (f.pack false r) =
      Ordered.ordGe f x (f.pack false (cut f r)) := by
  have hcut_le := (cut_correct f r).1
  have hcut_pos := cut_pos f r
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordGt, Ordered.ordGe, Ordered.ordLt, Ordered.ordLe, decide_eq_true_eq,
    word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f false (Nat.le_of_lt hr), Ordered.word_pack f false hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan, Ordered.signed, Ordered.zero]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := lt_mag_iff_cut_le f ha hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) > ±0` iff `x > 0`. -/
theorem cbrt_gt_zero {f : Format} {nan x : Nat} (s : Bool)
    (hn : f.inf < nan % f.sign) (hx : x < 2 * f.sign) :
    Ordered.ordGt f (cbrt f nan x) (f.pack s 0) =
      Ordered.ordGt f x (f.pack false 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordGt, Ordered.ordLt, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f s (Nat.zero_le _), Ordered.word_pack f false (Nat.zero_le _)]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> have := f.pos <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      by_cases ha0 : a = 0
      · subst ha0
        rw [mag_zero]
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero]
      · have hpos := mag_pos f (Nat.pos_of_ne_zero ha0)
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) > -r` (`0 < r < f.inf`) iff `x > -(cut f (r - 1))`. -/
theorem cbrt_gt_neg {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordGt f (cbrt f nan x) (f.pack true r) =
      Ordered.ordGt f x (f.pack true (cut f (r - 1))) := by
  have hcut_le := (cut_correct f (r - 1)).1
  have hcut_pos := cut_pos f (r - 1)
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordGt, Ordered.ordLt, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f true (Nat.le_of_lt hr), Ordered.word_pack f true hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := mag_lt_iff_lt_cut f ha hr0 hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) ≥ +r` (`0 < r < f.inf`) iff `x ≥ +(cut f (r - 1))`. -/
theorem cbrt_ge_pos {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordGe f (cbrt f nan x) (f.pack false r) =
      Ordered.ordGe f x (f.pack false (cut f (r - 1))) := by
  have hcut_le := (cut_correct f (r - 1)).1
  have hcut_pos := cut_pos f (r - 1)
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordGe, Ordered.ordLe, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f false (Nat.le_of_lt hr), Ordered.word_pack f false hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan, Ordered.signed, Ordered.zero]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := le_mag_iff_cut_le f ha hr0 hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) ≥ ±0` iff `x ≥ 0`. -/
theorem cbrt_ge_zero {f : Format} {nan x : Nat} (s : Bool)
    (hn : f.inf < nan % f.sign) (hx : x < 2 * f.sign) :
    Ordered.ordGe f (cbrt f nan x) (f.pack s 0) =
      Ordered.ordGe f x (f.pack false 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordGe, Ordered.ordLe, decide_eq_true_eq, word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f s (Nat.zero_le _), Ordered.word_pack f false (Nat.zero_le _)]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · cases s <;> simp [hnan, Ordered.signed, Ordered.zero]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> have := f.pos <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      by_cases ha0 : a = 0
      · subst ha0
        rw [mag_zero]
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero]
      · have hpos := mag_pos f (Nat.pos_of_ne_zero ha0)
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x) ≥ -r` (`0 < r < f.inf`) iff `x > -(cut f r)`. -/
theorem cbrt_ge_neg {f : Format} {nan r x : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (hx : x < 2 * f.sign) :
    Ordered.ordGe f (cbrt f nan x) (f.pack true r) =
      Ordered.ordGt f x (f.pack true (cut f r)) := by
  have hcut_le := (cut_correct f r).1
  have hcut_pos := cut_pos f r
  apply Bool.eq_iff_iff.mpr
  simp only [Ordered.ordGe, Ordered.ordGt, Ordered.ordLe, Ordered.ordLt, decide_eq_true_eq,
    word_cbrt hn, word_decomp f hx,
    Ordered.word_pack f true (Nat.le_of_lt hr), Ordered.word_pack f true hcut_le]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan, Ordered.signed, Ordered.zero]; omega
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      have hiff := mag_le_iff_lt_cut f ha hr
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- Infinite thresholds preserve order directly because `cbrt(x) = ±∞ ↔ x = ±∞`
and `cbrt` never overflows on finite inputs (`mag_lt_inf`). -/
theorem cbrt_ord_inf {f : Format} {nan x : Nat} (s : Bool)
    (hn : f.inf < nan % f.sign) (hx : x < 2 * f.sign) :
    Ordered.ordLt f (cbrt f nan x) (f.pack s f.inf) = Ordered.ordLt f x (f.pack s f.inf) ∧
    Ordered.ordLe f (cbrt f nan x) (f.pack s f.inf) = Ordered.ordLe f x (f.pack s f.inf) ∧
    Ordered.ordGt f (cbrt f nan x) (f.pack s f.inf) = Ordered.ordGt f x (f.pack s f.inf) ∧
    Ordered.ordGe f (cbrt f nan x) (f.pack s f.inf) = Ordered.ordGe f x (f.pack s f.inf) := by
  have hpos := f.pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Bool.eq_iff_iff.mpr
    simp only [Ordered.ordGt, Ordered.ordGe, Ordered.ordLt, Ordered.ordLe, decide_eq_true_eq,
      word_cbrt hn, word_decomp f hx, Ordered.word_pack f s (Nat.le_refl _)]
    generalize x % f.sign = a
    generalize decide (f.sign ≤ x) = neg
    by_cases hnan : f.inf < a
    · cases s <;> simp [hnan, Ordered.signed, Ordered.zero]
    · simp only [hnan, ↓reduceIte]
      by_cases hinf : a = f.inf
      · subst hinf; cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero]
      · have ha : a < f.inf := by omega
        simp only [hinf, ↓reduceIte]
        have hmag := mag_lt_inf f ha
        cases neg <;> cases s <;> simp [Ordered.signed, Ordered.zero] <;> omega

/-- `cbrt(x)` is NaN iff `x` is NaN, so every unordered comparison (`!ordered`)
is the exact negation of its complementary ordered comparison. -/
theorem cbrt_is_nan_iff {f : Format} {nan x : Nat}
    (hn : f.inf < nan % f.sign) (hx : x < 2 * f.sign) :
    Ordered.word f (cbrt f nan x) = 0 ↔ Ordered.word f x = 0 := by
  simp only [word_cbrt hn, word_decomp f hx]
  generalize x % f.sign = a
  generalize decide (f.sign ≤ x) = neg
  by_cases hnan : f.inf < a
  · simp [hnan]
  · simp only [hnan, ↓reduceIte]
    by_cases hinf : a = f.inf
    · subst hinf
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega
    · have ha : a < f.inf := by omega
      simp only [hinf, ↓reduceIte]
      have hmag := mag_lt_inf f ha
      cases neg <;> simp [Ordered.signed, Ordered.zero] <;> omega

end AsIf.CbrtCompare
