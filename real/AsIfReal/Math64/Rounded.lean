import AsIfReal.Math64.Nearest

/-!
One binary64 rounding as a statement about real numbers. `Rounded64 v y` says that the word `y` is
the nearest-even rounding of `v`, for every real `v`: a large `v` gives an infinity, and `v = 0` a
zero of either sign. The rest of this file turns that into bounds for the error.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {f : Format} {v w : ℝ} {i j m k : ℕ} {y z c : BitVec 64}

/-! Any format, for a nonnegative number. -/

/-- The distance from the code `i` to the next one. -/
noncomputable def gap (f : Format) (i : ℕ) : ℝ := (spacing f.n i : ℝ) / 2^f.q

theorem gap_pos (i : ℕ) : 0 < gap f i := by
  have : (0:ℝ) < spacing f.n i := by exact_mod_cast spacing_pos f.n i
  unfold gap; positivity

theorem point_succ (i : ℕ) : point f (i+1) = point f i + gap f i := by
  unfold point gap
  rw [step f.nt]
  push_cast
  ring

theorem gap_mono (h : i ≤ j) : gap f i ≤ gap f j := by
  have : (spacing f.n i : ℝ) ≤ spacing f.n j := by exact_mod_cast EFT.spacing_mono h
  unfold gap
  gcongr

/-- The gap after a normal code is at most `1/n` of its value, and `1/2^q` otherwise. -/
theorem gap_le (i : ℕ) : f.n * gap f i ≤ point f i ∨ (gap f i = 1/2^f.q ∧ point f (i+1) ≤ f.n/2^f.q) := by
  unfold gap point
  by_cases h : i / f.n = 0
  · right
    have s : spacing f.n i = 1 := by simp [spacing, h]
    have v : value f.n (i+1) ≤ f.n := by
      rw [step f.nt, s, value, ite_eq_left h, s]
      have := Nat.mod_lt i f.nt
      omega
    have v : (value f.n (i+1) : ℝ) ≤ f.n := by exact_mod_cast v
    exact ⟨by rw [s]; simp, by gcongr⟩
  · left
    have v : f.n * spacing f.n i ≤ value f.n i := by
      rw [value, ite_eq_right h]
      exact Nat.mul_le_mul_right _ (by omega)
    have v : (f.n:ℝ) * spacing f.n i ≤ value f.n i := by exact_mod_cast v
    rw [← mul_div_assoc]
    gcongr

/-- A code below `2n·2^k` units has a gap of at most `2^k` units. -/
theorem gap_le_pow (h : point f i < 2 * f.n * 2^k / 2^f.q) : gap f i ≤ 2^k / 2^f.q := by
  unfold gap point at *
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h
  have h : value f.n i < 2 * f.n * 2^k := by exact_mod_cast h
  have e : i/f.n - 1 ≤ k := by
    by_contra n
    have z : i/f.n ≠ 0 := by omega
    have p : 2^(k+1) ≤ spacing f.n i := Nat.pow_le_pow_right (by decide) (by omega)
    have l : f.n * 2^(k+1) ≤ value f.n i := by
      rw [value, ite_eq_right z]
      exact Nat.mul_le_mul (by omega) p
    rw [pow_succ'] at l
    have : f.n * (2*2^k) = 2 * f.n * 2^k := by ring
    omega
  have s : (spacing f.n i : ℝ) ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide) e
  gcongr

theorem Nearest.zero (h : Nearest f 0 m) : m = 0 := by
  by_contra n
  have := (h.2 0 (by have := h.1; omega)).mp (by omega)
  have p := cut_pos (f := f) 0
  rcases this with c | ⟨c, -⟩ <;> linarith

/-- The codes on both sides of `v`, and the error in terms of their distance. -/
theorem Nearest.sides (h : Nearest f v m) (fm : m < f.inf) (hv : 0 < v) :
    ∃ i, i ≤ m ∧ m ≤ i+1 ∧ point f i < v ∧ v ≤ point f (i+1) ∧ |point f m - v| ≤ gap f i / 2 := by
  have up : v ≤ cut f m := by
    have c := mt (h.2 m fm).mpr (Nat.lt_irrefl _)
    by_contra n
    exact c (.inl (not_le.mp n))
  by_cases c : point f m < v
  · rw [cut_eq, point_succ] at up
    have p := gap_pos (f := f) m
    exact ⟨m, le_rfl, by omega, c, by rw [point_succ]; linarith, by
      rw [abs_le]; constructor <;> linarith⟩
  · have c := not_lt.mp c
    have m0 : m ≠ 0 := by
      rintro rfl
      rw [point_zero] at c
      linarith
    obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
    have lo : cut f i ≤ v := by
      rcases (h.2 i (by omega)).mp (by omega) with c | c
      exacts [c.le, c.1.le]
    have p := gap_pos (f := f) i
    rw [cut_eq, point_succ] at lo
    exact ⟨i, by omega, le_rfl, by linarith, c, by
      rw [point_succ] at c ⊢; rw [abs_le]; constructor <;> linarith⟩

/-- **The error of one rounding.** It is at most `v/(2n)`, or half a unit for a subnormal `v`. -/
theorem Nearest.error (h : Nearest f v m) (fm : m < f.inf) (hv : 0 ≤ v) :
    |point f m - v| ≤ v / (2*f.n) ∨ (v ≤ f.n/2^f.q ∧ |point f m - v| ≤ 1/2^(f.q+1)) := by
  rcases hv.lt_or_eq with hv | rfl
  · obtain ⟨i, -, -, lo, hi, e⟩ := h.sides fm hv
    have n : (0:ℝ) < f.n := by exact_mod_cast f.nt
    rcases gap_le (f := f) i with g | ⟨g, t⟩
    · left
      refine e.trans ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · right
      refine ⟨hi.trans t, e.trans (le_of_eq ?_)⟩
      rw [g, pow_succ, div_div]
  · left
    rw [h.zero, point_zero]
    simp

/-- The error as a part of the result. -/
theorem Nearest.error_result (h : Nearest f v m) (fm : m < f.inf) (hv : 0 ≤ v) :
    |point f m - v| ≤ point f m / (2*f.n) ∨ |point f m - v| ≤ 1/2^(f.q+1) := by
  rcases hv.lt_or_eq with hv | rfl
  · obtain ⟨i, im, -, -, -, e⟩ := h.sides fm hv
    have n : (0:ℝ) < f.n := by exact_mod_cast f.nt
    have g' := gap_mono (f := f) im
    rcases gap_le (f := f) m with g | ⟨g, -⟩
    · left
      refine e.trans ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    · right
      refine e.trans ?_
      rw [pow_succ, ← div_div, ← g]
      linarith
  · left
    rw [h.zero, point_zero]
    simp

/-- A number of at most `2n·2^k` units has an error of at most half of `2^k` units. -/
theorem Nearest.error_pow (h : Nearest f v m) (fm : m < f.inf) (hv : 0 ≤ v)
    (le : v ≤ 2 * f.n * 2^k / 2^f.q) : |point f m - v| ≤ 2^k / 2^(f.q+1) := by
  rcases hv.lt_or_eq with hv | rfl
  · obtain ⟨i, -, -, lo, -, e⟩ := h.sides fm hv
    have := gap_le_pow (lo.trans_le le)
    rw [pow_succ, ← div_div]
    linarith
  · rw [h.zero, point_zero, sub_zero, abs_zero]
    positivity

/-- A number of the format is its own rounding. -/
theorem nearest_point (hm : m ≤ f.inf) : Nearest f (point f m) m := by
  have h := nearest_round f (show 0 < 1 by decide) (value f.n m)
  rw [show value f.n m = 1 * value f.n m by omega, round_exact f (by decide) hm] at h
  simpa [point] using h

/-- The result is finite when `v` is below the midpoint after the largest finite number. -/
theorem Nearest.finite_iff (h : Nearest f v m) (odd : f.last % 2 = 1) : m < f.inf ↔ v < cut f f.last := by
  have e := f.endpoint
  have s := h.2 f.last (by omega)
  have t := h.1
  constructor
  · intro lt
    by_contra n
    have : ¬ f.last < m := by omega
    rw [s] at this
    rcases (not_lt.mp n).lt_or_eq with c | c
    · exact this (.inl c)
    · exact this (.inr ⟨c, odd⟩)
  · intro lt
    by_contra n
    rcases s.mp (by omega) with c | c <;> linarith [c]

/-! Binary64, for a number of either sign. -/

/-- Half of the least subnormal number. -/
noncomputable def tiny : ℝ := 1/2^1075

theorem tiny_pos : 0 < tiny := by unfold tiny; positivity

theorem tiny_le {k : ℕ} (h : k ≤ 1075) : tiny ≤ 1/2^k := by
  unfold tiny
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- **`y` is the rounding of `v`.** A zero `v` gives a zero of either sign. -/
structure Rounded64 (v : ℝ) (y : BitVec 64) : Prop where
  near : Nearest .binary64 |v| (y.toNat % 2^63)
  pos : 0 < v → y.toNat < 2^63
  neg : v < 0 → 2^63 ≤ y.toNat

theorem finite_code : finite y ↔ y.toNat % 2^63 < Format.binary64.inf := Iff.rfl

/-- The magnitude and the sign of a word. -/
theorem real64_code (y : BitVec 64) : |real64 y| = point .binary64 (y.toNat % 2^63) ∧
    (y.toNat < 2^63 → 0 ≤ real64 y) ∧ (2^63 ≤ y.toNat → real64 y ≤ 0) := by
  have p := point_nonneg (f := .binary64) (y.toNat % 2^63)
  have e : real64 y = if 2^63 ≤ y.toNat then -point .binary64 (y.toNat % 2^63)
      else point .binary64 (y.toNat % 2^63) := by
    unfold real64 point Float64.val EFT.signedVal
    rw [show Format.binary64.sign = 2^63 from rfl, show Format.binary64.q = 1074 from rfl]
    dsimp only
    split_ifs
    · rw [Int.cast_neg, Int.cast_natCast, neg_div]
    · rw [Int.cast_natCast]
  rw [e]
  split_ifs with h
  · exact ⟨by rw [abs_neg, abs_of_nonneg p], fun c => by omega, fun _ => by linarith⟩
  · exact ⟨abs_of_nonneg p, fun _ => p, fun c => by omega⟩

theorem Rounded64.rounds (h : Rounded64 v y) (ne : v ≠ 0) : Rounds64 v y := by
  have b := y.isLt
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine .inr ⟨lt, h.neg lt, ?_⟩
    have n := h.near
    rw [abs_of_neg lt] at n
    have s := h.neg lt
    have e : y.toNat % 2^63 = y.toNat - 2^63 := by omega
    rwa [e] at n
  · refine .inl ⟨gt, ?_⟩
    have n := h.near
    rwa [abs_of_pos gt, Nat.mod_eq_of_lt (h.pos gt)] at n

theorem Rounds.rounded (h : Rounds64 v y) : Rounded64 v y := by
  have b := y.isLt
  rcases h with ⟨p, n⟩ | ⟨p, s, n⟩
  · have l : y.toNat < 2^63 := lt_of_le_of_lt n.1 Format.binary64.room
    exact ⟨by rwa [abs_of_pos p, Nat.mod_eq_of_lt l], fun _ => l, fun c => by linarith⟩
  · have s : 2^63 ≤ y.toNat := s
    refine ⟨?_, fun c => by linarith, fun _ => s⟩
    rw [abs_of_neg p]
    have e : y.toNat % 2^63 = y.toNat - 2^63 := by omega
    rwa [e]

theorem Rounded64.neg_word (h : Rounded64 v y) : Rounded64 (-v) (Float64.neg y) := by
  have b := y.isLt
  have b' := (Float64.neg y).isLt
  have e : (Float64.neg y).toNat = y.toNat ^^^ 2^63 := by
    unfold Float64.neg; rw [BitVec.toNat_xor]; rfl
  have m : (Float64.neg y).toNat % 2^63 = y.toNat % 2^63 := by
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : i < 63
    · simp [hi, show 63 ≠ i by omega]
    · simp [hi]
  have flip : (Float64.neg y).toNat ≠ y.toNat := by
    rw [e]
    intro c
    have := congrArg (·.testBit 63) c
    simp only [Nat.testBit_xor, Nat.testBit_two_pow_self] at this
    cases y.toNat.testBit 63 <;> simp at this
  have s : 2^63 ≤ (Float64.neg y).toNat ↔ y.toNat < 2^63 := by omega
  refine ⟨by rw [m, abs_neg]; exact h.near, fun p => ?_, fun p => ?_⟩
  · have := h.neg (by linarith); omega
  · exact s.mpr (h.pos (by linarith))

/-- The error is the error of the magnitude. -/
theorem Rounded64.gap_eq (h : Rounded64 v y) :
    |real64 y - v| = |point .binary64 (y.toNat % 2^63) - (|v|)| := by
  obtain ⟨m, p, n⟩ := real64_code y
  rcases lt_trichotomy v 0 with lt | rfl | gt
  · have := n (h.neg lt)
    rw [← m, abs_of_nonpos this, abs_of_neg lt, ← abs_neg]
    congr 1; ring
  · rw [sub_zero, m, abs_zero, sub_zero, abs_of_nonneg (point_nonneg _)]
  · have := p (h.pos gt)
    rw [← m, abs_of_nonneg this, abs_of_pos gt]

private theorem two_n : (2:ℝ) * Format.binary64.n = 2^53 := by
  rw [show Format.binary64.n = 2^52 from rfl]; norm_num

private theorem least_normal : (Format.binary64.n : ℝ) / 2^Format.binary64.q = 1/2^1022 := by
  rw [show Format.binary64.n = 2^52 from rfl, show Format.binary64.q = 52 + 1022 from rfl, pow_add,
    Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div, div_self (by positivity)]

private theorem half_unit : (1:ℝ) / 2^(Format.binary64.q+1) = tiny := rfl

/-- **The error of a finite result**: at most `|v|/2^53`, or `2^-1075` for a subnormal `v`. -/
theorem Rounded64.error_cases (h : Rounded64 v y) (fy : finite y) :
    |real64 y - v| ≤ |v|/2^53 ∨ (|v| ≤ 1/2^1022 ∧ |real64 y - v| ≤ tiny) := by
  have e := h.near.error fy (abs_nonneg v)
  rwa [two_n, least_normal, half_unit, ← h.gap_eq] at e

theorem Rounded64.error (h : Rounded64 v y) (fy : finite y) :
    |real64 y - v| ≤ |v|/2^53 + tiny := by
  have t := tiny_pos
  have p : 0 ≤ |v|/2^53 := by positivity
  rcases h.error_cases fy with e | ⟨-, e⟩ <;> linarith

/-- No underflow. -/
theorem Rounded64.error_normal (h : Rounded64 v y) (fy : finite y) (n : 1/2^1022 ≤ |v|) :
    |real64 y - v| ≤ |v|/2^53 := by
  rcases h.error_cases fy with e | ⟨l, e⟩
  · exact e
  · have : |v| = 1/2^1022 := le_antisymm l n
    rw [this]
    refine e.trans (le_of_eq ?_)
    unfold tiny
    rw [div_div, ← pow_add]

/-- The error as a part of the result. -/
theorem Rounded64.error_result (h : Rounded64 v y) (fy : finite y) :
    |real64 y - v| ≤ |real64 y|/2^53 + tiny := by
  have t := tiny_pos
  have e := h.near.error_result fy (abs_nonneg v)
  rw [two_n, half_unit, ← h.gap_eq, ← (real64_code y).1] at e
  have p : 0 ≤ |real64 y|/2^53 := by positivity
  rcases e with e | e <;> linarith

/-- For `|v| ≤ 2^e` the error is at most `2^(e-54)`: half the distance of the words below `2^e`. -/
theorem Rounded64.error_pow (h : Rounded64 v y) (fy : finite y) {e : ℤ} (he : -1021 ≤ e)
    (le : |v| ≤ 2^e) : |real64 y - v| ≤ 2^(e-54) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e = k - 1021 := ⟨(e+1021).toNat, by omega⟩
  have two : (2:ℝ) ≠ 0 := by norm_num
  rw [h.gap_eq]
  have a := h.near.error_pow (k := k) fy (abs_nonneg v) (le.trans (le_of_eq ?_))
  · refine a.trans (le_of_eq ?_)
    rw [show Format.binary64.q = 1074 from rfl, hk, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two]
    congr 1; push_cast; ring
  · rw [two_n, show Format.binary64.q = 1074 from rfl, hk, ← zpow_natCast, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add₀ two, ← zpow_sub₀ two]
    congr 1; push_cast; ring

/-- A multiple of the least subnormal number that is closer than half of it is the number. -/
private theorem int_exact {n : ℤ} (e : v = n/2^1074) (g : |real64 y - v| ≤ tiny) :
    real64 y - v = 0 := by
  have p : (0:ℝ) < 2^1074 := by positivity
  have : real64 y - v = ((Float64.val y - n : ℤ) : ℝ)/2^1074 := by
    rw [e, real64]; push_cast; ring
  have t : tiny*2^1074 = 1/2 := by
    rw [tiny, show 1075 = 1 + 1074 from rfl, pow_add, ← div_div, div_mul_cancel₀ _ p.ne', pow_one]
  rw [this, abs_div, abs_of_pos p, div_le_iff₀ p, t] at g
  have z : |Float64.val y - n| < 1 := by
    have : ((|Float64.val y - n| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith
    exact_mod_cast this
  rw [this, Int.abs_lt_one_iff.mp z]
  simp

/-- A sum or difference of words never underflows: a multiple of the least subnormal number has
only a relative error. -/
theorem Rounded64.error_int (h : Rounded64 v y) (fy : finite y) {n : ℤ} (e : v = n/2^1074) :
    |real64 y - v| ≤ |v|/2^53 := by
  rcases h.error_cases fy with g | ⟨-, g⟩
  · exact g
  · rw [int_exact e g, abs_zero]; positivity

/-- The same as a part of the result: the error of a sum is at most half a unit in its last place. -/
theorem Rounded64.error_int_result (h : Rounded64 v y) (fy : finite y) {n : ℤ}
    (e : v = n/2^1074) : |real64 y - v| ≤ |real64 y|/2^53 := by
  have g := h.near.error_result fy (abs_nonneg v)
  rw [two_n, half_unit, ← h.gap_eq, ← (real64_code y).1] at g
  rcases g with g | g
  · exact g
  · rw [int_exact e g, abs_zero]; positivity

/-! Range. -/

private theorem last_odd : Format.binary64.last % 2 = 1 := by decide

theorem last_cut : cut .binary64 Format.binary64.last = 2^1024 - 2^970 := by
  have e : value Format.binary64.n Format.binary64.last +
      value Format.binary64.n (Format.binary64.last+1) = (2^1024-2^970) * 2^1075 := by decide +kernel
  have l : 2^970 ≤ 2^1024 := Nat.pow_le_pow_right (by decide) (by decide)
  unfold cut
  rw [e, show Format.binary64.q + 1 = 1075 from rfl, Nat.cast_mul, Nat.cast_sub l]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- **Overflow.** The result is finite exactly for `|v| < 2^1024 - 2^970`. -/
theorem Rounded64.finite_iff (h : Rounded64 v y) : finite y ↔ |v| < 2^1024 - 2^970 := by
  rw [← last_cut]
  exact h.near.finite_iff last_odd

theorem Rounded64.finite (h : Rounded64 v y) (r : |v| ≤ 2^1023) : finite y := by
  refine h.finite_iff.mpr (r.trans_lt ?_)
  have e : (2:ℝ)^1024 = 2*2^1023 := pow_succ' 2 1023
  have l : (2:ℝ)^970 < 2^1023 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  linarith

/-! Order and exact results. -/

theorem point_le_iff : point f i ≤ point f j ↔ i ≤ j :=
  ⟨fun h => by by_contra n; exact absurd (point_lt (f := f) (not_le.mp n)) (not_lt.mpr h), point_le⟩

/-- Rounding is monotone. -/
theorem Rounded64.mono (h : Rounded64 v y) (g : Rounded64 w z) (le : v ≤ w) : real64 y ≤ real64 z := by
  obtain ⟨my, py, ny⟩ := real64_code y
  obtain ⟨mz, pz, nz⟩ := real64_code z
  have zero {u : ℝ} {x : BitVec 64} (h : Rounded64 u x) (e : u = 0) : real64 x = 0 := by
    have := h.near
    rw [e, abs_zero] at this
    have m := (real64_code x).1
    rwa [this.zero, point_zero, abs_eq_zero] at m
  rcases lt_trichotomy v 0 with a | a | a <;> rcases lt_trichotomy w 0 with b | b | b
  · have := g.near.mono h.near (by rw [abs_of_neg a, abs_of_neg b]; linarith)
    have := point_le (f := .binary64) this
    rw [← my, ← mz, abs_of_nonpos (ny (h.neg a)), abs_of_nonpos (nz (g.neg b))] at this
    linarith
  · rw [zero g b]; exact ny (h.neg a)
  · exact (ny (h.neg a)).trans (pz (g.pos b))
  · linarith
  · rw [zero h a, zero g b]
  · rw [zero h a]; exact pz (g.pos b)
  · linarith
  · linarith
  · have := h.near.mono g.near (by rw [abs_of_pos a, abs_of_pos b]; exact le)
    have := point_le (f := .binary64) this
    rwa [← my, ← mz, abs_of_nonneg (py (h.pos a)), abs_of_nonneg (pz (g.pos b))] at this

/-- A finite word is its own rounding. -/
theorem rounded_self (fc : Float64.finite c) : Rounded64 (real64 c) c := by
  obtain ⟨m, p, n⟩ := real64_code c
  refine ⟨by rw [m]; exact nearest_point (le_of_lt fc), fun h => ?_, fun h => ?_⟩
  · by_contra c'
    have := n (not_lt.mp c'); linarith
  · by_contra c'
    have := p (not_le.mp c'); linarith

theorem finite_zero : Float64.finite 0#64 := by unfold Float64.finite; decide

theorem real64_zero : real64 0#64 = 0 := by
  rw [real64_pos (by decide)]
  exact point_zero

/-- **An exact result.** -/
theorem Rounded64.exact (h : Rounded64 v y) (fc : Float64.finite c) (e : v = real64 c) :
    Float64.finite y ∧ real64 y = v := by
  have r := rounded_self fc
  subst e
  have m := h.near.unique r.near
  exact ⟨by rw [finite_code, m]; exact fc, le_antisymm (h.mono r le_rfl) (r.mono h le_rfl)⟩

/-- A word that is a bound for `v` is a bound for the result. -/
theorem Rounded64.le_word (h : Rounded64 v y) (fc : Float64.finite c) (le : v ≤ real64 c) :
    real64 y ≤ real64 c := h.mono (rounded_self fc) le

theorem Rounded64.word_le (h : Rounded64 v y) (fc : Float64.finite c) (le : real64 c ≤ v) :
    real64 c ≤ real64 y := (rounded_self fc).mono h le

/-- The result of a rounding is at least as close to `v` as any other finite word. -/
theorem Rounded64.best (h : Rounded64 v y) (fy : Float64.finite y) (fc : Float64.finite c) :
    |real64 y - v| ≤ |real64 c - v| := by
  have m := (real64_code c).1
  have a := h.near.closest fy (i := c.toNat % 2^63) fc
  rw [h.gap_eq, abs_sub_comm]
  refine a.trans ?_
  rw [← m, abs_sub_comm]
  exact abs_abs_sub_abs_le _ _

/-! Representable numbers. -/

/-- A finite word is an integer of 53 bits times a power of two. -/
theorem mantissa (fc : Float64.finite c) : ∃ m e : ℤ, real64 c = m*2^e ∧ |m| < 2^53 ∧ -1074 ≤ e ∧
    e ≤ 971 ∧ (e = -1074 ∨ 2^52 ≤ |m|) := by
  obtain ⟨m, k, h, lt, le, ge⟩ : ∃ m k : ℕ, (Float64.val c).natAbs = m*2^k ∧ m < 2^53 ∧ k ≤ 2045 ∧
      (k = 0 ∨ 2^52 ≤ m) := by
    have v : (Float64.val c).natAbs = value (2^52) (c.toNat % 2^63) := by
      unfold Float64.val EFT.signedVal
      rw [show Format.binary64.sign = 2^63 from rfl, show Format.binary64.n = 2^52 from rfl]
      dsimp only
      split <;> omega
    have b : c.toNat % 2^63 < 2047*2^52 := fc
    rw [v]
    generalize c.toNat % 2^63 = i at *
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩ <;> have := Nat.mod_lt i (show 0 < 2^52 by decide)
    · split <;> omega
    · omega
    · by_cases z : i/2^52 = 0
      · left; omega
      · right; rw [ite_eq_right z]; omega
  have scale : ((2:ℝ)^k)/2^1074 = 2^((k:ℤ)-1074) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_cast
  have key (s : ℤ) (hs : s = 1 ∨ s = -1) (e : Float64.val c = s*(m*2^k : ℕ)) :
      ∃ m e : ℤ, real64 c = m*2^e ∧ |m| < 2^53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧ (e = -1074 ∨ 2^52 ≤ |m|) := by
    refine ⟨s*m, k-1074, ?_, ?_, by omega, by omega, ?_⟩
    · rw [real64, e, ← scale]; push_cast; ring
    · rcases hs with rfl | rfl <;> rw [Int.abs_eq_natAbs] <;> omega
    · rcases ge with rfl | ge
      · left; simp
      · right
        rcases hs with rfl | rfl <;> rw [Int.abs_eq_natAbs] <;> omega
  rcases le_total 0 (Float64.val c) with p | n
  · exact key 1 (.inl rfl) (by rw [← h]; omega)
  · exact key (-1) (.inr rfl) (by rw [← h]; omega)

/-- **What a word can hold.** An integer of at most 53 bits times a power of two, in range. -/
theorem exists_word {m e : ℤ} (hm : |m| ≤ 2^53) (he : -1074 ≤ e) (r : |(m:ℝ)*2^e| ≤ 2^1023) :
    ∃ c, Float64.finite c ∧ real64 c = m*2^e := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k - 1074 := ⟨(e+1074).toNat, by omega⟩
  have two : (2:ℝ) ≠ 0 := by norm_num
  have scale : (2:ℝ)^((k:ℤ)-1074) = 2^k/2^1074 := by
    rw [zpow_sub₀ two, zpow_natCast]; norm_cast
  have p : (0:ℝ) < 2^1074 := by positivity
  have fit : EFT.Fits .binary64 (m*2^k) := by
    have room : m.natAbs*2^k ≤ 2^2097 := by
      have a : ((m.natAbs*2^k : ℕ) : ℝ) = |(m:ℝ)*2^((k:ℤ)-1074)| * 2^1074 := by
        rw [scale, abs_mul, abs_of_pos (show (0:ℝ) < 2^k/2^1074 by positivity), mul_assoc,
          div_mul_cancel₀ _ p.ne', Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
        push_cast; rfl
      have b : ((m.natAbs*2^k : ℕ) : ℝ) ≤ ((2^2097 : ℕ) : ℝ) := by
        rw [a, Nat.cast_pow, Nat.cast_ofNat, show 2097 = 1023+1074 from rfl, pow_add 2 1023 1074]
        exact mul_le_mul_of_nonneg_right r p.le
      exact_mod_cast b
    have top : 2^2097 ≤ value Format.binary64.n (Format.binary64.inf-1) := by decide +kernel
    have abs : (m*2^k).natAbs = m.natAbs*2^k := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    have hm : m.natAbs ≤ 2^53 := by rw [Int.abs_eq_natAbs] at hm; omega
    unfold EFT.Fits
    rw [abs]
    rcases Nat.lt_or_eq_of_le hm with lt | eq
    · exact EFT.exists_code_of_mant _ (by exact lt) (room.trans top)
    · have e : m.natAbs*2^k = 2^52*2^(k+1) := by rw [eq, ← pow_add, ← pow_add]; congr 1; omega
      rw [e] at room ⊢
      exact EFT.exists_code_of_mant _ (by decide) (room.trans top)
  obtain ⟨fin, v⟩ := (Float64.store_result (m*2^k) false).exact fit
  refine ⟨_, fin, ?_⟩
  rw [real64, v, scale]
  push_cast
  ring

/-- A rounding is exact when the number fits. -/
theorem Rounded64.exact_of (h : Rounded64 v y) {m e : ℤ} (eq : v = m*2^e) (hm : |m| ≤ 2^53)
    (he : -1074 ≤ e) (r : |v| ≤ 2^1023) : Float64.finite y ∧ real64 y = v := by
  obtain ⟨c, fc, ec⟩ := exists_word hm he (by rwa [← eq])
  exact h.exact fc (by rw [eq, ec])

/-- The powers of two. -/
theorem exists_pow {e : ℤ} (lo : -1074 ≤ e) (hi : e ≤ 1023) :
    ∃ c, Float64.finite c ∧ real64 c = 2^e := by
  obtain ⟨c, fc, h⟩ := exists_word (m := 1) (e := e) (by norm_num) lo (by
    rw [Int.cast_one, one_mul, abs_of_pos (by positivity), ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hi)
  exact ⟨c, fc, by rw [h]; simp⟩

/-- A power of two that bounds `v` bounds the result. -/
theorem Rounded64.le_pow (h : Rounded64 v y) {e : ℤ} (lo : -1074 ≤ e) (hi : e ≤ 1023)
    (le : |v| ≤ 2^e) : |real64 y| ≤ 2^e := by
  obtain ⟨c, fc, ec⟩ := exists_pow lo hi
  have n := rounded_self (Float64.finite_neg fc)
  have ec' : real64 (Float64.neg c) = -2^e := by
    rw [← ec, real64, real64, Float64.neg_val]; push_cast; ring
  rw [abs_le] at le ⊢
  exact ⟨by rw [← ec']; exact n.mono h (by rw [ec']; exact le.1),
    by rw [← ec]; exact h.le_word fc (by rw [ec]; exact le.2)⟩

end AsIfReal.Math64
