import AsIf.Optimizations.ExactReduce
import AsIf.Float.Division
import AsIf.Float.Nearest

/-!
Remainder of two finite floating-point words by one division, one
truncation, one fused multiply-add and one conditional addition. No
operation after the division rounds.
-/

namespace AsIf.Optimizations.Remainder
open Grid Format AsIf.Dyadic

/-- The rounded quotient of two words. -/
abbrev quot (f : Format) (a c : Nat) : Nat :=
  round f (value f.n c) (value f.n a * 2 ^ f.q)

section core
variable {f : Format} {a c : Nat}

private theorem qpos (f : Format) : 0 < 2 ^ f.q := Nat.pow_pos (by decide)

private theorem le_of_value {i j : Nat} (h : value f.n i ≤ value f.n j) : i ≤ j :=
  Nat.le_of_not_gt fun g => Nat.not_lt_of_le h (increasing f.nt g)

private theorem value_mono {i j : Nat} (h : i ≤ j) : value f.n i ≤ value f.n j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (increasing f.nt h)

/-- Rounding does not pass a grid point from above. -/
private theorem quot_ge (hc : 0 < value f.n c) (ht : quot f a c < f.inf) {i : Nat}
    (h : value f.n c * value f.n i ≤ value f.n a * 2 ^ f.q) : i ≤ quot f a c := by
  refine Nat.le_of_not_gt fun g => ?_
  have cut := (not_congr ((round_correct f hc (value f.n a * 2 ^ f.q)).2 _ ht)).mp
    (Nat.lt_irrefl _)
  have h1 := Nat.mul_lt_mul_of_pos_left (increasing f.nt g) hc
  have h2 := Nat.mul_le_mul_left (value f.n c) (value_mono (f := f) (Nat.succ_le_of_lt g))
  simp only [Above, Nat.succ_eq_add_one, quot] at *
  omega

/-- Nor from below. -/
private theorem quot_le (hc : 0 < value f.n c) (ht : quot f a c < f.inf) {i : Nat}
    (h : value f.n a * 2 ^ f.q ≤ value f.n c * value f.n i) : quot f a c ≤ i := by
  refine Nat.le_of_not_gt fun g => ?_
  have cut := ((round_correct f hc (value f.n a * 2 ^ f.q)).2 i (Nat.lt_trans g ht)).mp g
  have h1 := Nat.mul_lt_mul_of_pos_left (increasing f.nt (Nat.lt_succ_self i)) hc
  simp only [Above, Nat.succ_eq_add_one] at *
  omega

/-- The truncated quotient leaves a residual no larger than the divisor,
for every rounded quotient below `2^(p+1)`. -/
theorem near (hc : 0 < value f.n c) (c0 : 0 < c) (ht : quot f a c < f.inf)
    (hb : value f.n (quot f a c) < 4 * f.n * 2 ^ f.q) :
    value f.n (quot f a c) / 2 ^ f.q * value f.n c ≤ value f.n a + value f.n c ∧
    value f.n a < value f.n (quot f a c) / 2 ^ f.q * value f.n c + value f.n c := by
  have Q := qpos f
  by_cases small : value f.n (quot f a c) < 2 * f.n * 2 ^ f.q
  · -- The integers up to 2^p are grid points.
    generalize hm : value f.n a / value f.n c = m
    have lo : m * value f.n c ≤ value f.n a := hm ▸ Nat.div_mul_le_self _ _
    have hi : value f.n a < (m + 1) * value f.n c := by
      have := Nat.lt_mul_div_succ (value f.n a) hc
      rw [hm, Nat.mul_comm] at this; exact this
    have m2 : m < 2 * f.n := by
      refine Nat.lt_of_not_le fun g => ?_
      obtain ⟨w, hw⟩ := ExactReduce.grid f.nt f.q (2 * f.n) (Nat.le_refl _)
      have : w ≤ quot f a c := quot_ge hc ht (by
        rw [hw, ← Nat.mul_assoc, Nat.mul_comm (value f.n c)]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ g) lo))
      have := value_mono (f := f) this
      omega
    obtain ⟨u, hu⟩ := ExactReduce.grid f.nt f.q m (by omega)
    obtain ⟨v, hv⟩ := ExactReduce.grid f.nt f.q (m + 1) (by omega)
    have h1 : m ≤ value f.n (quot f a c) / 2 ^ f.q := by
      rw [Nat.le_div_iff_mul_le Q, ← hu]
      exact value_mono (quot_ge hc ht (by
        rw [hu, ← Nat.mul_assoc, Nat.mul_comm (value f.n c)]
        exact Nat.mul_le_mul_right _ lo))
    have h2 : value f.n (quot f a c) / 2 ^ f.q ≤ m + 1 := by
      have : value f.n (quot f a c) ≤ (m + 1) * 2 ^ f.q := by
        rw [← hv]
        exact value_mono (quot_le hc ht (by
          rw [hv, ← Nat.mul_assoc, Nat.mul_comm (value f.n c)]
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt hi)))
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact this)
    have h3 := Nat.mul_le_mul_right (value f.n c) h1
    have h4 := Nat.mul_le_mul_right (value f.n c) h2
    rw [Nat.add_mul, Nat.one_mul] at hi h4
    omega
  · -- Above 2^p the quotient is even and at most one away.
    have big := Nat.le_of_not_lt small
    generalize ht' : quot f a c = t at *
    have e0 (k : Nat) (lo : f.n ≤ k) (hi : k < 2 * f.n) :
        value f.n (f.n * (f.q + 1) + k) = k * 2 ^ (f.q + 1) :=
      (Dyadic.encoding f.nt hi (Or.inr lo)).1
    have top : value f.n (f.n * (f.q + 1) + 2 * f.n) = 4 * f.n * 2 ^ f.q := by
      have := (Dyadic.encoding (e := f.q + 2) (m := f.n) f.nt (by have := f.nt; omega)
        (Or.inr (Nat.le_refl _))).1
      rw [show f.n * (f.q + 1) + 2 * f.n = f.n * (f.q + 2) + f.n by
        rw [Nat.mul_add, Nat.mul_add]; omega, this, Nat.pow_add, show 2 ^ 2 = 4 from rfl]
      ac_rfl
    have l1 : f.n * (f.q + 1) + f.n ≤ t := le_of_value (by
      rw [e0 f.n (Nat.le_refl _) (by have := f.nt; omega), Nat.pow_succ]
      have : f.n * (2 ^ f.q * 2) = 2 * f.n * 2 ^ f.q := by
        rw [Nat.mul_comm (2 ^ f.q), ← Nat.mul_assoc, Nat.mul_comm f.n]
      omega)
    have l2 : t < f.n * (f.q + 1) + 2 * f.n := by
      refine Nat.lt_of_not_le fun g => ?_
      have := value_mono (f := f) g
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right _ _) l1)
    have ev := e0 k (by omega) (by omega)
    have sp : value f.n (f.n * (f.q + 1) + k + 1) = (k + 1) * 2 ^ (f.q + 1) := by
      by_cases last : k + 1 < 2 * f.n
      · exact e0 (k + 1) (by omega) last
      · rw [Nat.add_assoc, show k + 1 = 2 * f.n by omega, top, Nat.pow_succ]
        rw [Nat.mul_comm (2 ^ f.q), ← Nat.mul_assoc]; congr 1; omega
    have qk : value f.n (f.n * (f.q + 1) + k) / 2 ^ f.q = 2 * k := by
      rw [ev, Nat.pow_succ, Nat.mul_comm (2 ^ f.q), ← Nat.mul_assoc,
        Nat.mul_div_cancel _ Q, Nat.mul_comm]
    have cut := (round_correct f hc (value f.n a * 2 ^ f.q)).2
    have up := (not_congr (cut _ ht)).mp (by
      rw [show round f (value f.n c) (value f.n a * 2 ^ f.q) = _ from ht']
      exact Nat.lt_irrefl _)
    have tie := Division.no_tie f (c := f.n * (f.q + 1) + k) (y := c)
      (Nat.le_trans (Nat.le_add_left _ _) l1) c0 a
    rw [Nat.mul_add] at tie
    have up' : value f.n c * (value f.n (f.n * (f.q + 1) + k) +
        value f.n (f.n * (f.q + 1) + k + 1)) > 2 * (value f.n a * 2 ^ f.q) := by
      simp only [Above] at up
      rw [Nat.mul_add]
      omega
    have t0 : 0 < f.n * (f.q + 1) + k := by have := f.nt; omega
    have dn := (cut (f.n * (f.q + 1) + k - 1) (by omega)).mp (by
      rw [show round f (value f.n c) (value f.n a * 2 ^ f.q) = _ from ht']; omega)
    rw [Nat.sub_add_cancel t0] at dn
    have prev : value f.n (f.n * (f.q + 1) + k) ≤
        value f.n (f.n * (f.q + 1) + k - 1) + 2 * 2 ^ f.q := by
      have s := step f.nt (f.n * (f.q + 1) + k - 1)
      rw [Nat.sub_add_cancel t0] at s
      have : spacing f.n (f.n * (f.q + 1) + k - 1) ≤ 2 ^ (f.q + 1) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have : (f.n * (f.q + 1) + k - 1) / f.n < f.q + 1 + 2 :=
          (Nat.div_lt_iff_lt_mul f.nt).mpr (by
            rw [Nat.mul_comm (f.q + 1 + 2), Nat.mul_add f.n (f.q + 1) 2]; omega)
        omega
      rw [Nat.pow_succ] at this
      omega
    rw [qk]
    have pw : 2 ^ (f.q + 1) = 2 * 2 ^ f.q := by rw [Nat.pow_succ, Nat.mul_comm]
    generalize 2 ^ f.q = q at *
    generalize value f.n c = C at *
    generalize value f.n a = A at *
    constructor
    · -- C (V(t-1) + V t) ≤ 2 A q, with V(t-1) ≥ 2 k q - 2 q
      have dn' : C * value f.n (f.n * (f.q + 1) + k - 1) +
          C * value f.n (f.n * (f.q + 1) + k) ≤ 2 * (A * q) := by
        simp only [Above] at dn; omega
      have p' := Nat.mul_le_mul_left C prev
      rw [ev, pw] at dn' p'
      have : (2 * k * C) * q ≤ (A + C) * q := by
        have e1 : C * (k * (2 * q)) = (2 * k * C) * q := by ac_rfl
        have e2 : C * (2 * q) = 2 * (C * q) := by ac_rfl
        rw [Nat.mul_add, e1, e2] at p'
        rw [e1] at dn'
        rw [Nat.add_mul]
        omega
      exact Nat.le_of_mul_le_mul_right this Q
    · rw [ev, sp, pw] at up'
      have : A * q < (2 * k * C + C) * q := by
        have e1 : C * (k * (2 * q) + (k + 1) * (2 * q)) =
            2 * ((2 * k * C + C) * q) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          have : C * (k * (2 * q)) = 2 * k * C * q := by ac_rfl
          have : C * (2 * q) = 2 * (C * q) := by ac_rfl
          omega
        omega
      exact Nat.lt_of_mul_lt_mul_right this

/-- A multiple of the spacing of `c` that is no larger than `c` is a grid
point. -/
private theorem below {M : Nat} (dvd : spacing f.n c ∣ M) (h : M ≤ value f.n c) :
    ∃ w, w ≤ c ∧ value f.n w = M := by
  obtain ⟨k, rfl⟩ := dvd
  have hk : k ≤ 2 * f.n := by
    have m := Division.mant_lt f.nt c
    rw [Dyadic.fields, Nat.mul_comm] at h
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_of_mul_le_mul_right h (spacing_pos f.n c)) m)
  obtain ⟨w, hw⟩ := ExactReduce.grid f.nt (shift f.n c) k hk
  have hw' : value f.n w = spacing f.n c * k := by rw [hw, Nat.mul_comm]; rfl
  exact ⟨w, le_of_value (hw' ▸ h), hw'⟩

private theorem spacing_dvd {i j : Nat} (h : i ≤ j) : spacing f.n i ∣ value f.n j := by
  rw [Dyadic.fields]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2
    (Nat.sub_le_sub_right (Nat.div_le_div_right h) 1)) _

/-- The residual and the corrected residual are both grid points, and the
second is the remainder. -/
theorem residual (hc : 0 < value f.n c) (c0 : 0 < c) (ht : quot f a c < f.inf)
    (hb : value f.n (quot f a c) < 4 * f.n * 2 ^ f.q) :
    let q := value f.n (quot f a c) / 2 ^ f.q
    (q * value f.n c ≤ value f.n a ∧
      ∃ w, w ≤ c ∧ value f.n w = value f.n a - q * value f.n c ∧
        value f.n w = value f.n a % value f.n c) ∨
    (value f.n a < q * value f.n c ∧
      ∃ v, v ≤ c ∧ value f.n v = q * value f.n c - value f.n a ∧
        ∃ w, w ≤ c ∧ value f.n w + value f.n v = value f.n c ∧
          value f.n w = value f.n a % value f.n c) := by
  intro q
  obtain ⟨h1, h2⟩ := near hc c0 ht hb
  change q * _ ≤ _ at h1
  change _ < q * _ + _ at h2
  have dc : spacing f.n c ∣ value f.n c := spacing_dvd (Nat.le_refl _)
  have md : value f.n a % value f.n c =
      if q * value f.n c ≤ value f.n a then value f.n a - q * value f.n c
      else value f.n a + value f.n c - q * value f.n c := by
    split
    · next h =>
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
      rw [hr, Nat.add_sub_cancel_left, Nat.mul_add_mod_of_lt (by omega)]
    · next h =>
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
      have : (value f.n a + value f.n c) % value f.n c = r := by
        rw [hr, Nat.mul_add_mod_of_lt (by omega)]
      rw [Nat.add_mod_right] at this
      omega
  by_cases s : q * value f.n c ≤ value f.n a
  · left
    rw [ite_eq_left s] at md
    refine ⟨s, ?_⟩
    by_cases ac : c ≤ a
    · obtain ⟨w, lw, hw⟩ := below (f := f) (c := c)
        (Nat.dvd_sub (spacing_dvd ac) (Nat.dvd_mul_left_of_dvd dc q)) (by omega)
      exact ⟨w, lw, hw, by rw [hw, md]⟩
    · have lt := increasing f.nt (Nat.lt_of_not_le ac)
      have q0 : q * value f.n c = 0 := by
        rcases Nat.eq_zero_or_pos q with z | z
        · rw [z, Nat.zero_mul]
        · have := Nat.mul_le_mul_right (value f.n c) z
          omega
      exact ⟨a, by omega, by omega, by omega⟩
  · right
    have s' := Nat.lt_of_not_le s
    rw [ite_eq_right s] at md
    refine ⟨s', ?_⟩
    by_cases ac : c ≤ a
    · obtain ⟨v, lv, hv⟩ := below (f := f) (c := c)
        (Nat.dvd_sub (Nat.dvd_mul_left_of_dvd dc q) (spacing_dvd ac))
        (show q * value f.n c - value f.n a ≤ _ by omega)
      obtain ⟨w, lw, hw⟩ := below (f := f) (c := c)
        (Nat.dvd_sub (Nat.dvd_add (spacing_dvd ac) dc) (Nat.dvd_mul_left_of_dvd dc q))
        (show value f.n a + value f.n c - q * value f.n c ≤ _ by omega)
      exact ⟨v, lv, hv, w, lw, by omega, by omega⟩
    · -- The quotient rounded up to one, so the divisor is at most twice `a`.
      have lt := increasing f.nt (Nat.lt_of_not_le ac)
      have q1 : q = 1 := by
        rcases Nat.lt_or_ge q 2 with l | g
        · rcases Nat.eq_zero_or_pos q with z | z
          · rw [z, Nat.zero_mul] at s'; omega
          · omega
        · have := Nat.mul_le_mul_right (value f.n c) g
          omega
      obtain ⟨u, hu⟩ := ExactReduce.grid f.nt f.q 1 (by have := f.nt; omega)
      rw [Nat.one_mul] at hu
      have Q := qpos f
      have ut : u ≤ quot f a c := le_of_value (by
        have := Nat.div_mul_le_self (value f.n (quot f a c)) (2 ^ f.q)
        change q * _ ≤ _ at this
        rw [q1, Nat.one_mul] at this
        rw [hu]; exact this)
      have u0 : 0 < u := Nat.pos_of_ne_zero fun z => by
        rw [z] at hu; simp [value] at hu; omega
      have cut := ((round_correct f hc (value f.n a * 2 ^ f.q)).2 (u - 1)
        (by omega)).mp (by simp only [quot] at ut; omega)
      rw [Nat.sub_add_cancel u0, hu] at cut
      have half : value f.n c ≤ 2 * value f.n a := by
        have : value f.n c * 2 ^ f.q ≤ 2 * value f.n a * 2 ^ f.q := by
          simp only [Above] at cut
          rw [Nat.mul_assoc]
          omega
        exact Nat.le_of_mul_le_mul_right this Q
      have da : spacing f.n a ∣ value f.n a := spacing_dvd (Nat.le_refl _)
      obtain ⟨v, lv, hv⟩ := below (f := f) (c := a)
        (Nat.dvd_sub (spacing_dvd (by omega : a ≤ c)) da)
        (show value f.n c - value f.n a ≤ _ by omega)
      rw [q1, Nat.one_mul] at md ⊢
      exact ⟨v, by omega, hv, a, by omega, by omega, by omega⟩

/-- Reducing by a scaled divisor first does not change the remainder, so
larger quotients take several steps. Scaling a word up by a power of two is
exact while it stays finite. -/
theorem scaled (A C k : Nat) : A % (C * 2 ^ k) % C = A % C :=
  Nat.mod_mul_right_mod A C (2 ^ k)

end core

section words
open Fused IEEE754
variable {f : Format} {a c : Nat}

/-- One step on nonnegative words `a` and `c`, as the kernel computes it. -/
def step (f : Format) (nan a c : Nat) : Nat :=
  let q := roundToIntegral f .rz nan (fdiv f .rn nan a c)
  let r := IEEE754.fma f .rn nan (f.pack true q) c a
  if f.sign < r ∧ r < f.sign + f.inf then fadd f .rn nan r c else r

private theorem nonneg (m q : Nat) : negative (↑m * ↑(2 ^ q : Nat)) false = false := by
  simp only [negative, Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
  exact Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

private theorem div_eq (nan : Nat) (ha : a < f.inf) (hc : c < f.inf) (c0 : 0 < c) :
    fdiv f .rn nan a c = quot f a c := by
  have cx := Nat.lt_trans hc f.room
  by_cases a0 : a = 0
  · subst a0
    have r0 : quot f 0 c = 0 := by
      have := round_exact f (d := value f.n c) (i := 0) (Division.positive f.nt c0) (Nat.zero_le _)
      simpa [quot, value] using this
    rw [r0]
    have := f.pos
    have := f.room
    simp [fdiv, Nat.mod_eq_of_lt cx, Nat.not_le.mpr cx, Nat.not_lt.mpr (Nat.le_of_lt hc),
      Nat.ne_of_lt hc, Nat.ne_of_gt c0, Format.pack, Nat.ne_of_lt f.pos]
  · exact fdiv_nonneg_rn f nan ha hc (Nat.pos_of_ne_zero a0) c0

/-- Truncation of a finite word is exact. -/
private theorem trunc (nan : Nat) {t : Nat} (ht : t < f.inf) :
    ∃ u, u < f.inf ∧ roundToIntegral f .rz nan t = u ∧
      value f.n u = value f.n t / 2 ^ f.q * 2 ^ f.q := by
  have Q := qpos f
  have tx := Nat.lt_trans ht f.room
  have grid : ∃ u, value f.n u = value f.n t / 2 ^ f.q * 2 ^ f.q := by
    by_cases small : value f.n t < 2 * f.n * 2 ^ f.q
    · exact ExactReduce.grid f.nt f.q _ (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul Q).mpr small))
    · refine ⟨t, (Nat.div_mul_cancel ?_).symm⟩
      have e := Dyadic.encoding (e := f.q + 1) (m := f.n) f.nt (by have := f.nt; omega)
        (Or.inr (Nat.le_refl _))
      have le : f.n * (f.q + 1) + f.n ≤ t := le_of_value (by
        rw [e.1, Nat.pow_succ, Nat.mul_comm (2 ^ f.q), ← Nat.mul_assoc, Nat.mul_comm f.n]
        omega)
      have := spacing_dvd (f := f) le
      rw [e.2] at this
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) this
  obtain ⟨u, hu⟩ := grid
  have ut : u ≤ t := le_of_value (hu ▸ Nat.div_mul_le_self _ _)
  refine ⟨u, by omega, ?_, hu⟩
  have ri : roundIntMag .rz false (2 ^ f.q) (value f.n t) = value f.n t / 2 ^ f.q := by
    unfold roundIntMag; simp
  have rd : round f 1 (value f.n t / 2 ^ f.q * 2 ^ f.q) = u := by
    have := round_exact f (d := 1) (i := u) (by decide) (by omega)
    rwa [Nat.one_mul, hu] at this
  unfold roundToIntegral
  simp only [Nat.mod_eq_of_lt tx, Nat.not_lt.mpr (Nat.le_of_lt ht), Nat.ne_of_lt ht,
    Nat.not_le.mpr tx, decide_false, false_or, ↓reduceIte, ri]
  by_cases t0 : t = 0
  · rw [ite_eq_left t0]; omega
  · rw [ite_eq_right t0]
    by_cases z : value f.n t / 2 ^ f.q = 0
    · rw [ite_eq_left z]
      rw [z, Nat.zero_mul] at hu
      have : u = 0 := Nat.eq_zero_of_not_pos fun g => by
        have := Division.positive f.nt g; omega
      simp [Format.pack, this]
    · rw [ite_eq_right z]
      simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, roundMag, rd]

private theorem read_word {i : Nat} (s : Bool) (hi : i < f.inf) :
    read f (f.pack s i) = .finite (if s then -↑(value f.n i) else ↑(value f.n i)) s := by
  rw [read_pack s (Nat.lt_trans hi f.room)]
  simp only [Nat.not_lt.mpr (Nat.le_of_lt hi), Nat.ne_of_lt hi, ↓reduceIte]

private theorem written (nan : Nat) {i : Nat} (hi : i < f.inf) (s : Bool) (h : s → 0 < i) :
    writeMode f .rn nan
      (.finite ((if s then -↑(value f.n i) else ↑(value f.n i)) * ↑(2 ^ f.q : Nat)) false) =
      f.pack s i := by
  have Q := qpos f
  have ex : round f (2 ^ f.q) (value f.n i * 2 ^ f.q) = i := by
    rw [Nat.mul_comm]; exact round_exact f Q (Nat.le_of_lt hi)
  cases s with
  | false =>
    have n0 := nonneg (value f.n i) f.q
    simp only [Bool.false_eq_true, ↓reduceIte, writeMode, n0, roundMag]
    rw [← Int.natCast_mul, Int.natAbs_natCast, ex]
  | true =>
    have p := Nat.mul_pos (Division.positive f.nt (h rfl)) Q
    have n1 : negative (-↑(value f.n i) * ↑(2 ^ f.q : Nat)) false = true := by
      rw [Int.neg_mul, ← Int.natCast_mul]
      simp only [negative, Bool.and_false, Bool.or_false, decide_eq_true_eq]
      omega
    simp only [↓reduceIte, writeMode, n1, roundMag]
    rw [Int.neg_mul, ← Int.natCast_mul, Int.natAbs_neg, Int.natAbs_natCast, ex]

/-- The step returns the remainder of the two values, whenever the rounded
quotient is below `2^(p+1)`. The first operand may be zero. -/
theorem step_correct (nan : Nat) (ha : a < f.inf) (hc : c < f.inf) (c0 : 0 < c)
    (ht : fdiv f .rn nan a c < f.inf)
    (hb : value f.n (fdiv f .rn nan a c) < 4 * f.n * 2 ^ f.q) :
    step f nan a c < f.inf ∧
      value f.n (step f nan a c) = value f.n a % value f.n c := by
  have cv := Division.positive f.nt c0
  have de := div_eq (f := f) nan ha hc c0
  obtain ⟨u, ui, ue, uv⟩ := trunc nan ht
  rw [de] at ht hb uv
  have res := residual cv c0 ht hb
  have ra : read f a = .finite ↑(value f.n a) false := read_word (f := f) false ha
  have rc : read f c = .finite ↑(value f.n c) false := read_word (f := f) false hc
  have ru := read_word (f := f) true ui
  have nz := nonneg (value f.n a) f.q
  have fm : IEEE754.fma f .rn nan (f.pack true u) c a = writeMode f .rn nan (.finite
      ((↑(value f.n a) - ↑(value f.n (quot f a c) / 2 ^ f.q * value f.n c)) *
        ↑(2 ^ f.q : Nat)) false) := by
    simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, ru, rc, ra, Exact.mul, Exact.scale,
      addExact, reduceCtorEq, nz, Bool.and_false]
    congr 2
    rw [uv]
    push_cast
    rw [Int.sub_mul, Int.neg_mul]
    have : (↑(value f.n (quot f a c)) / 2 ^ f.q * 2 ^ f.q * ↑(value f.n c) : Int) =
      ↑(value f.n (quot f a c)) / 2 ^ f.q * ↑(value f.n c) * 2 ^ f.q := by ac_rfl
    omega
  have st : step f nan a c =
      let r := IEEE754.fma f .rn nan (f.pack true u) c a
      if f.sign < r ∧ r < f.sign + f.inf then fadd f .rn nan r c else r := by
    simp only [step, ue]
  rw [st, fm]
  rcases res with ⟨le, w, wc, wv, wm⟩ | ⟨lt, v, vc, vv, w, wc, wv, wm⟩
  · have wi : w < f.inf := by omega
    have := written (f := f) nan wi false (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, Format.pack] at this
    rw [show (↑(value f.n a) - ↑(value f.n (quot f a c) / 2 ^ f.q * value f.n c) : Int) =
      ↑(value f.n w) by omega, this]
    have := f.room
    rw [ite_eq_right (by omega)]
    exact ⟨wi, wm⟩
  · have vi : v < f.inf := by omega
    have v0 : 0 < v := Nat.pos_of_ne_zero fun z => by
      rw [z, show value f.n 0 = 0 by simp [value]] at vv; omega
    have out := written (f := f) nan vi true (fun _ => v0)
    simp only [↓reduceIte] at out
    rw [show (↑(value f.n a) - ↑(value f.n (quot f a c) / 2 ^ f.q * value f.n c) : Int) =
      -↑(value f.n v) by omega, out]
    have pk : f.pack true v = f.sign + v := by simp [Format.pack]
    simp only [pk]
    rw [ite_eq_left (by omega), ← pk]
    have wi : w < f.inf := by omega
    have fin := written (f := f) nan wi false (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, Format.pack] at fin
    have : fadd f .rn nan (f.pack true v) c = w := by
      rw [fadd, read_word (f := f) true vi, rc]
      have nc : negative ↑(value f.n c) false = false := by
        simp only [negative, Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
        exact Int.not_lt.mpr (Int.natCast_nonneg _)
      simp only [addExact, Exact.scale, ↓reduceIte, reduceCtorEq, nc, Bool.and_false]
      rw [show (-↑(value f.n v) + ↑(value f.n c) : Int) = ↑(value f.n w) by omega, fin]
    rw [this]
    exact ⟨wi, wm⟩

end words

section whole
open Fused IEEE754
variable {f : Format}

/-- If `a <= 2^p c`, the rounded quotient is finite and at most `2^p`. -/
theorem admitted (hf : ExactReduce.Fits f) (nan : Nat) {a c : Nat} (ha : a < f.inf)
    (hc : c < f.inf) (c0 : 0 < c) (h : value f.n a ≤ 2 * f.n * value f.n c) :
    fdiv f .rn nan a c < f.inf ∧
      value f.n (fdiv f .rn nan a c) ≤ 2 * f.n * 2 ^ f.q := by
  have cv := Division.positive f.nt c0
  rw [div_eq nan ha hc c0]
  obtain ⟨w, hw⟩ := ExactReduce.grid f.nt f.q (2 * f.n) (Nat.le_refl _)
  have wl : w ≤ f.last := le_of_value (by rw [hw]; exact hf)
  have wi : w < f.inf := Nat.lt_of_le_of_lt wl (Nat.sub_lt f.pos (by decide))
  have le : quot f a c ≤ w := by
    refine Nat.le_of_not_gt fun g => ?_
    have cut := ((round_correct f cv (value f.n a * 2 ^ f.q)).2 w wi).mp g
    have h1 := Nat.mul_lt_mul_of_pos_left (increasing f.nt (Nat.lt_succ_self w)) cv
    have h2 := Nat.mul_le_mul_right (2 ^ f.q) h
    have h3 : value f.n c * value f.n w = 2 * f.n * value f.n c * 2 ^ f.q := by
      rw [hw]; ac_rfl
    simp only [Above, Nat.succ_eq_add_one] at *
    omega
  exact ⟨by omega, hw ▸ value_mono le⟩

/-- Steps with the divisors `ss`, in order. -/
def run (f : Format) (nan : Nat) : Nat → List Nat → Nat
  | a, [] => a
  | a, s :: ss => run f nan (step f nan a s) ss

/-- Each divisor is finite, a power of two times `c`, and has a small enough
quotient when it is used. -/
def Admits (f : Format) (nan c : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, s :: ss => (s < f.inf ∧ 0 < s ∧ (∃ k, value f.n s = value f.n c * 2 ^ k) ∧
      value f.n a ≤ 2 * f.n * value f.n s) ∧ Admits f nan c (step f nan a s) ss

/-- Any admitted sequence of steps keeps the remainder by `c`. -/
theorem run_correct (hf : ExactReduce.Fits f) (nan : Nat) {c : Nat} (ss : List Nat) :
    ∀ a, a < f.inf → Admits f nan c a ss →
      run f nan a ss < f.inf ∧
        value f.n (run f nan a ss) % value f.n c = value f.n a % value f.n c := by
  induction ss with
  | nil => exact fun a ha _ => ⟨ha, rfl⟩
  | cons s ss ih =>
    rintro a ha ⟨⟨si, s0, ⟨k, hk⟩, small⟩, rest⟩
    have ⟨qi, qb⟩ := admitted hf nan ha si s0 small
    have pos : 0 < f.n * 2 ^ f.q := Nat.mul_pos f.nt (qpos f)
    have ⟨ri, rv⟩ := step_correct nan ha si s0 qi (by
      have e1 : 2 * f.n * 2 ^ f.q = 2 * (f.n * 2 ^ f.q) := Nat.mul_assoc ..
      have e2 : 4 * f.n * 2 ^ f.q = 4 * (f.n * 2 ^ f.q) := Nat.mul_assoc ..
      omega)
    have ⟨fi, fv⟩ := ih _ ri rest
    refine ⟨fi, ?_⟩
    change value f.n (run f nan (step f nan a s) ss) % _ = _
    rw [fv, rv, hk, scaled]

/-- C `fmod`. The remainder is written with one rounding, which is exact by
`encoded` below. -/
def fmod (f : Format) (nan x y : Nat) : Nat :=
  let a := x % f.sign
  let b := y % f.sign
  if f.inf ≤ a ∨ f.inf < b ∨ b = 0 then nan
  else if b = f.inf then x
  else f.pack (decide (f.sign ≤ x)) (round f 1 (value f.n a % value f.n b))

theorem encoded {w M : Nat} (hw : w < f.inf) (h : value f.n w = M) : round f 1 M = w := by
  have := round_exact f (d := 1) (i := w) (by decide) (Nat.le_of_lt hw)
  rwa [Nat.one_mul, h] at this

/-- The common path: one step on the magnitudes and the sign of `x`. -/
theorem fast_correct (nan : Nat) {x y : Nat} (ha : x % f.sign < f.inf)
    (hb : y % f.sign < f.inf) (b0 : 0 < y % f.sign)
    (ht : fdiv f .rn nan (x % f.sign) (y % f.sign) < f.inf)
    (hq : value f.n (fdiv f .rn nan (x % f.sign) (y % f.sign)) < 4 * f.n * 2 ^ f.q) :
    f.pack (decide (f.sign ≤ x)) (step f nan (x % f.sign) (y % f.sign)) = fmod f nan x y := by
  have ⟨wi, wv⟩ := step_correct nan ha hb b0 ht hq
  simp only [fmod]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), encoded wi wv]

/-- The other path: reduce by scaled divisors, then by `y` itself. -/
theorem slow_correct (hf : ExactReduce.Fits f) (nan : Nat) {x y : Nat}
    (ha : x % f.sign < f.inf) (hb : y % f.sign < f.inf) (b0 : 0 < y % f.sign) (ss : List Nat)
    (h : Admits f nan (y % f.sign) (x % f.sign) ss)
    (last : value f.n (run f nan (x % f.sign) ss) ≤ 2 * f.n * value f.n (y % f.sign)) :
    f.pack (decide (f.sign ≤ x))
      (step f nan (run f nan (x % f.sign) ss) (y % f.sign)) = fmod f nan x y := by
  have ⟨ri, rv⟩ := run_correct hf nan ss _ ha h
  have ⟨qi, qb⟩ := admitted hf nan ri hb b0 last
  have pos : 0 < f.n * 2 ^ f.q := Nat.mul_pos f.nt (qpos f)
  have ⟨wi, wv⟩ := step_correct nan ri hb b0 qi (by
    have e1 : 2 * f.n * 2 ^ f.q = 2 * (f.n * 2 ^ f.q) := Nat.mul_assoc ..
    have e2 : 4 * f.n * 2 ^ f.q = 4 * (f.n * 2 ^ f.q) := Nat.mul_assoc ..
    omega)
  simp only [fmod]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), encoded wi (wv.trans rv)]

/-- The truncated quotient passes the kernel's test exactly when the rounded
one does. -/
theorem test (t : Nat) :
    value f.n t / 2 ^ f.q * 2 ^ f.q < 4 * f.n * 2 ^ f.q ↔ value f.n t < 4 * f.n * 2 ^ f.q := by
  rw [Nat.mul_lt_mul_right (qpos f), Nat.div_lt_iff_lt_mul (qpos f)]

end whole

/-- The next quotient above `2^(p+1)` already fails. In binary16, words 4609
and 3 have the rounded quotient 4100, and the step does not return their
remainder. -/
theorem sharp : value 1024 (IEEE754.fdiv binary16 .rn 0 4609 3) = 4100 * 2 ^ 24 ∧
    value 1024 (step binary16 0 4609 3) ≠ value 1024 4609 % value 1024 3 := by
  decide +kernel

end AsIf.Optimizations.Remainder
