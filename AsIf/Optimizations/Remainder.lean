import AsIf.Optimizations.DivideWide
import AsIf.Optimizations.ExactReduce
import AsIf.Float.Division
import AsIf.Float.Nearest

/-!
Remainder of two finite floating-point words by one division, one
truncation, one residual and one conditional addition. The residual takes a
fused multiply-add, or two products and two subtractions with a divisor split
in halves. No operation after the division rounds.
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

/-- A quotient that rounds to one or more has a divisor of at most twice the
dividend. -/
private theorem halved (hc : 0 < value f.n c) (ht : quot f a c < f.inf)
    (q1 : 1 ≤ value f.n (quot f a c) / 2 ^ f.q) : value f.n c ≤ 2 * value f.n a := by
  have Q := qpos f
  obtain ⟨u, hu⟩ := ExactReduce.grid f.nt f.q 1 (by have := f.nt; omega)
  rw [Nat.one_mul] at hu
  have ut : u ≤ quot f a c := le_of_value (f := f) (by
    have h1 := Nat.div_mul_le_self (value f.n (quot f a c)) (2 ^ f.q)
    have h2 := Nat.mul_le_mul_right (2 ^ f.q) q1
    omega)
  have u0 : 0 < u := Nat.pos_of_ne_zero fun z => by
    rw [z] at hu; simp [value] at hu; omega
  have cut := ((round_correct f hc (value f.n a * 2 ^ f.q)).2 (u - 1)
    (by omega)).mp (by simp only [quot] at ut; omega)
  rw [Nat.sub_add_cancel u0, hu] at cut
  have : value f.n c * 2 ^ f.q ≤ 2 * value f.n a * 2 ^ f.q := by
    simp only [Above] at cut
    rw [Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right this Q

/-- One is a normal number. -/
def Unit (f : Format) : Prop := f.n < 2 ^ f.q

/-- The integer part of a rounded quotient times the divisor cannot overflow. -/
theorem bounded (one : Unit f) (ha : a < f.inf) (hc : 0 < value f.n c)
    (ht : quot f a c < f.inf) {q u : Nat} (hu : value f.n u = q * 2 ^ f.q)
    (hq : q * 2 ^ f.q ≤ value f.n (quot f a c)) :
    q * value f.n c < value f.n f.inf := by
  have Q := qpos f
  have n0 := f.nt
  rcases Nat.eq_zero_or_pos q with z | q1
  · rw [z, Nat.zero_mul]; exact Division.positive f.nt f.pos
  refine Nat.lt_of_not_le fun big => ?_
  have uQ : 2 ^ f.q ≤ value f.n u := by
    rw [hu]; exact Nat.le_mul_of_pos_left _ q1
  have vn : value f.n f.n = f.n := by simp [value, spacing, Nat.div_self f.nt]
  have un : f.n < u := Nat.lt_of_not_le fun g => by
    have := value_mono (f := f) g
    unfold Unit at one
    omega
  have ut : u ≤ quot f a c := le_of_value (hu ▸ hq)
  have cut := ((round_correct f hc (value f.n a * 2 ^ f.q)).2 (u - 1)
    (by omega)).mp (by simp only [quot] at ut; omega)
  have gap := step f.nt (u - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at cut gap
  have sp := spacing_pos f.n (u - 1)
  -- One unit is at most the n-th part of a normal number.
  have fine : f.n * spacing f.n (u - 1) ≤ value f.n (u - 1) := by
    rw [Dyadic.fields]
    refine Nat.mul_le_mul_right _ ?_
    have : (u - 1) / f.n ≠ 0 := by
      have := (Nat.le_div_iff_mul_le f.nt (x := 1) (y := u - 1)).mpr (by omega)
      omega
    simp only [Dyadic.mant, this, ↓reduceIte]
    omega
  -- The dividend is at least one unit below the overflow threshold.
  have top : 2 * f.n * value f.n a + value f.n f.inf ≤ 2 * f.n * value f.n f.inf := by
    have s := step f.nt (f.inf - 1)
    have p := f.pos
    rw [Nat.sub_add_cancel (by omega : 1 ≤ f.inf)] at s
    have le := value_mono (f := f) (show a ≤ f.inf - 1 by omega)
    have m := Nat.mul_le_mul_right (spacing f.n (f.inf - 1))
      (Nat.succ_le_of_lt (Division.mant_lt f.nt (f.inf - 1)))
    rw [Nat.succ_mul, show Dyadic.mant f.n (f.inf - 1) * spacing f.n (f.inf - 1) =
      value f.n (f.inf - 1) from (Dyadic.fields _ _).symm] at m
    have g := Nat.mul_le_mul_left (2 * f.n)
      (show value f.n a + spacing f.n (f.inf - 1) ≤ value f.n f.inf by omega)
    rw [Nat.mul_add] at g
    omega
  have low : value f.n c * value f.n (u - 1) + value f.n c * value f.n u ≤
      2 * (value f.n a * 2 ^ f.q) := by simp only [Above] at cut; omega
  obtain ⟨k, hk⟩ : ∃ k, 2 * f.n = k + 1 := ⟨2 * f.n - 1, by omega⟩
  have cs := Nat.mul_pos hc sp
  rw [hu] at gap low
  generalize value f.n (u - 1) = v at *
  generalize spacing f.n (u - 1) = s at *
  generalize value f.n f.inf = V at *
  generalize value f.n c = C at *
  generalize value f.n a = A at *
  generalize 2 ^ f.q = Q' at *
  have e1 : C * v + C * s = C * (q * Q') := by rw [← Nat.mul_add, ← gap]
  have e2 : f.n * (C * s) ≤ C * v := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left C fine
  have e3 : 2 * f.n * (A * Q') ≤ k * (C * (q * Q')) := by
    have h1 : 2 * f.n * A ≤ k * V := by rw [hk] at top ⊢; simp only [Nat.add_mul, Nat.one_mul] at *; omega
    have h2 := Nat.mul_le_mul_right Q' (Nat.le_trans h1 (Nat.mul_le_mul_left k big))
    rw [← Nat.mul_assoc]
    refine Nat.le_trans h2 (Nat.le_of_eq ?_)
    ac_rfl
  have e4 : 2 * f.n * (C * (q * Q')) ≤ f.n * (C * s) + 2 * f.n * (A * Q') := by
    have h := Nat.mul_le_mul_left f.n low
    rw [Nat.mul_add] at h
    have h' := congrArg (f.n * ·) e1
    simp only [Nat.mul_add] at h'
    have e5 : 2 * f.n * (C * (q * Q')) = 2 * (f.n * (C * (q * Q'))) := Nat.mul_assoc ..
    have e6 : f.n * (2 * (A * Q')) = 2 * f.n * (A * Q') := by ac_rfl
    omega
  rw [hk, Nat.add_mul, Nat.one_mul] at e4
  rw [hk] at e3
  omega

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
      have half := halved (f := f) hc ht (by change 1 ≤ q; omega)
      have da : spacing f.n a ∣ value f.n a := spacing_dvd (Nat.le_refl _)
      obtain ⟨v, lv, hv⟩ := below (f := f) (c := a)
        (Nat.dvd_sub (spacing_dvd (by omega : a ≤ c)) da)
        (show value f.n c - value f.n a ≤ _ by omega)
      rw [q1, Nat.one_mul] at md ⊢
      exact ⟨v, by omega, hv, a, by omega, by omega, by omega⟩

/-- The divisor with its low bits cleared, for `H = 2^h`. -/
abbrev top (H c : Nat) : Nat := c / H * H

/-- Clearing low bits keeps the exponent, and clears them in the value. -/
theorem top_value {n H : Nat} (hn : 0 < n) (hH : 0 < H) (dvd : H ∣ n) (c : Nat) :
    ∃ m, value n (top H c) = m * H * spacing n c ∧ m * H < 2 * n ∧
      value n c = value n (top H c) + c % H * spacing n c := by
  obtain ⟨t, rfl⟩ := dvd
  have tp : 0 < t := Nat.pos_of_mul_pos_left hn
  have split : c = c / H * H + c % H := by
    have := Nat.div_add_mod c H; rw [Nat.mul_comm] at this; omega
  have low := Nat.mod_lt c hH
  have dv : top H c / (H * t) = c / (H * t) := by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hH]
  have md : c % (H * t) = c / H % t * H + c % H := by
    rw [Nat.mod_mul]; rw [Nat.mul_comm]; omega
  have mt : top H c % (H * t) = c / H % t * H := by
    rw [Nat.mod_mul, Nat.mul_mod_left, Nat.mul_div_cancel _ hH, Nat.mul_comm]; omega
  have lt : c / H % t < t := Nat.mod_lt _ tp
  have lt' : c / H % t * H + H ≤ H * t := by
    have := Nat.mul_le_mul_right H (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul, Nat.mul_comm t] at this; exact this
  have sp : spacing (H * t) (top H c) = spacing (H * t) c := by simp only [spacing, dv]
  have fv := Dyadic.fields (H * t) (top H c)
  have fc := Dyadic.fields (H * t) c
  have st : 2 ^ shift (H * t) (top H c) = spacing (H * t) c := sp
  have sc : 2 ^ shift (H * t) c = spacing (H * t) c := rfl
  rw [st] at fv
  rw [sc] at fc
  by_cases z : c / (H * t) = 0
  · refine ⟨c / H % t, ?_, by omega, ?_⟩
    · rw [fv]; simp only [mant, dv, z, ↓reduceIte, mt, Nat.zero_add]
    · rw [fv, fc]; simp only [mant, dv, z, ↓reduceIte, mt, md, Nat.zero_add, Nat.add_mul]
  · have e : H * t + c / H % t * H = (t + c / H % t) * H := by rw [Nat.add_mul, Nat.mul_comm H]
    refine ⟨t + c / H % t, ?_, by omega, ?_⟩
    · rw [fv]; simp only [mant, dv, z, ↓reduceIte, mt, e]
    · rw [fv, fc]; simp only [mant, dv, z, ↓reduceIte, mt, md, ← Nat.add_mul, Nat.add_assoc]

/-- Both products are grid points. -/
theorem products {H q : Nat} (hH : 0 < H) (dvd : H ∣ f.n) (h2 : ∃ h, H = 2 ^ h)
    (hHH : H * H ≤ 2 * f.n) (hq : q < H) :
    (∃ w, value f.n w = q * value f.n (top H c)) ∧
      ∃ w, value f.n w = q * (value f.n c - value f.n (top H c)) := by
  obtain ⟨m, tv, tm, cv⟩ := top_value f.nt hH dvd c
  constructor
  · obtain ⟨h, rfl⟩ := h2
    have le : q * m ≤ 2 * f.n := by
      have := Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_refl m)
      rw [Nat.mul_comm (2 ^ h)] at this
      omega
    obtain ⟨w, hw⟩ := ExactReduce.grid f.nt (h + shift f.n c) (q * m) le
    refine ⟨w, ?_⟩
    rw [hw, tv, Nat.pow_add, show spacing f.n c = 2 ^ shift f.n c from rfl]
    ac_rfl
  · have low := Nat.mod_lt c hH
    have le : q * (c % H) ≤ 2 * f.n :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt low)) hHH
    obtain ⟨w, hw⟩ := ExactReduce.grid f.nt (shift f.n c) (q * (c % H)) le
    refine ⟨w, ?_⟩
    rw [hw, cv, Nat.add_sub_cancel_left, show spacing f.n c = 2 ^ shift f.n c from rfl]
    ac_rfl


/-- The first difference is a grid point, of either sign. -/
theorem difference (hc : 0 < value f.n c) (c0 : 0 < c) (ht : quot f a c < f.inf)
    {H : Nat} (dvd : H ∣ f.n) (h2 : 2 ∣ H) (hH : 0 < H) (hHH : H * H ≤ 2 * f.n)
    (hq : value f.n (quot f a c) / 2 ^ f.q < H) :
    let q := value f.n (quot f a c) / 2 ^ f.q
    (q * value f.n (top H c) ≤ value f.n a ∧
      ∃ w, value f.n w = value f.n a - q * value f.n (top H c)) ∨
    (value f.n a < q * value f.n (top H c) ∧
      ∃ w, value f.n w = q * value f.n (top H c) - value f.n a) := by
  intro q
  have Q := qpos f
  have hb : value f.n (quot f a c) < 4 * f.n * 2 ^ f.q :=
    (Nat.div_lt_iff_lt_mul Q).mp (Nat.lt_of_lt_of_le hq (by
      have := Nat.le_of_dvd f.nt dvd; omega))
  obtain ⟨n1, n2⟩ := near hc c0 ht hb
  change q * _ ≤ _ at n1
  change _ < q * _ + _ at n2
  change q < H at hq
  obtain ⟨m, tv, tm, cv⟩ := top_value f.nt hH dvd c
  have sp := spacing_pos f.n c
  have low := Nat.mod_lt c hH
  have dT : spacing f.n c ∣ value f.n (top H c) := ⟨m * H, by rw [tv, Nat.mul_comm]⟩
  have tle : value f.n (top H c) ≤ value f.n c := by omega
  have qt : q * value f.n (top H c) ≤ q * value f.n c := Nat.mul_le_mul_left q tle
  by_cases ac : c ≤ a
  · have da : spacing f.n c ∣ value f.n a := spacing_dvd ac
    by_cases s : q * value f.n (top H c) ≤ value f.n a
    · refine Or.inl ⟨s, ?_⟩
      obtain ⟨d, hd⟩ := Nat.dvd_sub da (Nat.dvd_mul_left_of_dvd dT q)
      -- The difference is below twice the largest significand.
      have cm : value f.n c < 2 * f.n * spacing f.n c := by
        rw [Dyadic.fields]
        exact Nat.mul_lt_mul_of_pos_right (Division.mant_lt f.nt c) sp
      have ql : q * (c % H) ≤ 2 * f.n :=
        Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt low)) hHH
      have qls := Nat.mul_le_mul_right (spacing f.n c) ql
      have qc : q * value f.n c =
          q * value f.n (top H c) + q * (c % H) * spacing f.n c := by
        rw [cv, Nat.mul_add, Nat.mul_assoc]
      have d4 : spacing f.n c * d < spacing f.n c * (4 * f.n) := by
        rw [← hd, show spacing f.n c * (4 * f.n) =
          2 * f.n * spacing f.n c + 2 * f.n * spacing f.n c by
            rw [← Nat.add_mul, Nat.mul_comm]; congr 1; omega]
        omega
      have d4 := Nat.lt_of_mul_lt_mul_left d4
      by_cases sm : d ≤ 2 * f.n
      · obtain ⟨w, hw⟩ := ExactReduce.grid f.nt (shift f.n c) d sm
        exact ⟨w, by rw [hw, hd, Nat.mul_comm]; rfl⟩
      · -- Then the dividend has a coarser grid, and so has the difference.
        have big : 2 * f.n * spacing f.n c < value f.n a := by
          have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_le sm) sp
          rw [Nat.mul_comm d, ← hd] at this
          omega
        have am : value f.n a < 2 * f.n * spacing f.n a := by
          rw [Dyadic.fields]
          exact Nat.mul_lt_mul_of_pos_right (Division.mant_lt f.nt a) (spacing_pos f.n a)
        have ss : spacing f.n c < spacing f.n a :=
          Nat.lt_of_mul_lt_mul_left (Nat.lt_trans big am)
        have se : shift f.n c + 1 ≤ shift f.n a :=
          (Nat.pow_lt_pow_iff_right (by decide)).mp ss
        have d2a : 2 ^ (shift f.n c + 1) ∣ value f.n a := by
          rw [Dyadic.fields]
          exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 se) _
        have d2t : 2 ^ (shift f.n c + 1) ∣ value f.n (top H c) := by
          rw [tv, Nat.pow_succ, Nat.mul_comm (2 ^ _)]
          exact Nat.mul_dvd_mul (Nat.dvd_mul_left_of_dvd h2 m) (Nat.dvd_refl _)
        obtain ⟨e, he⟩ := Nat.dvd_sub d2a (Nat.dvd_mul_left_of_dvd d2t q)
        have e2 : e ≤ 2 * f.n := by
          have : spacing f.n c * d = spacing f.n c * (2 * e) := by
            rw [← hd, he, Nat.pow_succ, Nat.mul_assoc]; rfl
          have := Nat.eq_of_mul_eq_mul_left sp this
          omega
        obtain ⟨w, hw⟩ := ExactReduce.grid f.nt (shift f.n c + 1) e e2
        exact ⟨w, by rw [hw, he, Nat.mul_comm]⟩
    · refine Or.inr ⟨by omega, ?_⟩
      obtain ⟨w, -, hw⟩ := below (f := f) (c := c)
        (Nat.dvd_sub (Nat.dvd_mul_left_of_dvd dT q) da)
        (show q * value f.n (top H c) - value f.n a ≤ _ by omega)
      exact ⟨w, hw⟩
  · have lt := increasing f.nt (Nat.lt_of_not_le ac)
    rcases Nat.eq_zero_or_pos q with z | z
    · exact Or.inl ⟨by simp [z], a, by simp [z]⟩
    · have q1 : q = 1 := by
        rcases Nat.lt_or_ge q 2 with l | g
        · omega
        · have := Nat.mul_le_mul_right (value f.n c) g
          omega
      have h := halved (f := f) hc ht z
      have da : spacing f.n a ∣ value f.n a := spacing_dvd (Nat.le_refl _)
      have dt : spacing f.n a ∣ value f.n (top H c) :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2
          (Nat.sub_le_sub_right (Nat.div_le_div_right (by omega : a ≤ c)) 1)) dT
      rw [q1, Nat.one_mul]
      by_cases s : value f.n (top H c) ≤ value f.n a
      · obtain ⟨w, -, hw⟩ := below (f := f) (c := a) (Nat.dvd_sub da dt)
          (Nat.sub_le _ _)
        exact Or.inl ⟨s, w, hw⟩
      · obtain ⟨w, -, hw⟩ := below (f := f) (c := a) (Nat.dvd_sub dt da)
          (show value f.n (top H c) - value f.n a ≤ _ by omega)
        exact Or.inr ⟨by omega, w, hw⟩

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

/-- IEEE subtraction of a nonnegative word: the sum with its negative. -/
def sub (f : Format) (nan x y : Nat) : Nat := fadd f .rn nan x (f.pack true y)

/-- The step without a fused operation, on nonnegative words, as the kernel
computes it. The divisor is split at `H = 2^h`. -/
def splitStep (f : Format) (nan H a c : Nat) : Nat :=
  let q := roundToIntegral f .rz nan (fdiv f .rn nan a c)
  let l := sub f nan c (top H c)
  let r := sub f nan (sub f nan a (fmul f .rn nan q (top H c))) (fmul f .rn nan q l)
  fadd f .rn nan r (if f.sign < r ∧ r < f.sign + f.inf then c else 0)

private theorem v0 : value f.n 0 = 0 := by simp [value]

/-- Writing the exact value of a finite word, scaled as the operations scale it. -/
private theorem put (nan : Nat) {i : Nat} (hi : i < f.inf) {v : Int}
    (hv : v = ↑(value f.n i)) :
    writeMode f .rn nan (.finite (v * ↑(2 ^ f.q : Nat)) false) = i := by
  have ex : round f (2 ^ f.q) (value f.n i * 2 ^ f.q) = i := by
    rw [Nat.mul_comm]; exact round_exact f (qpos f) (Nat.le_of_lt hi)
  subst hv
  have n0 : negative (↑(value f.n i) * ↑(2 ^ f.q : Nat)) false = false := by
    simp only [negative, Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
    exact Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  simp only [writeMode, n0, roundMag, Format.pack, Bool.false_eq_true, ↓reduceIte]
  rw [← Int.natCast_mul, Int.natAbs_natCast, ex]

private theorem putNeg (nan : Nat) {i : Nat} (hi : i < f.inf) (i0 : 0 < i) (z : Bool)
    {v : Int} (hv : v = -↑(value f.n i)) :
    writeMode f .rn nan (.finite (v * ↑(2 ^ f.q : Nat)) z) = f.pack true i := by
  have ex : round f (2 ^ f.q) (value f.n i * 2 ^ f.q) = i := by
    rw [Nat.mul_comm]; exact round_exact f (qpos f) (Nat.le_of_lt hi)
  subst hv
  have p := Nat.mul_pos (Division.positive f.nt i0) (qpos f)
  have n1 : negative (-↑(value f.n i) * ↑(2 ^ f.q : Nat)) z = true := by
    rw [Int.neg_mul, ← Int.natCast_mul]
    simp only [negative, Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp only [writeMode, n1, roundMag]
  rw [Int.neg_mul, ← Int.natCast_mul, Int.natAbs_neg, Int.natAbs_natCast, ex]

private theorem nonneg_word (v : Nat) : negative (↑v) false = false := by
  simp only [negative, Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
  exact Int.not_lt.mpr (Int.natCast_nonneg _)

private theorem pos_of_value {i : Nat} (h : 0 < value f.n i) : 0 < i :=
  Nat.pos_of_ne_zero fun z => by rw [z, v0] at h; omega

/-- A difference that is a grid point is exact, and zero is positive. -/
private theorem sub_pos (nan : Nat) {x y w : Nat} (hx : x < f.inf) (hy : y < f.inf)
    (hw : w < f.inf) (h : value f.n w + value f.n y = value f.n x) : sub f nan x y = w := by
  have rx : read f x = .finite ↑(value f.n x) false := read_word (f := f) false hx
  simp only [sub, fadd, rx, read_word true hy, addExact, Exact.scale, ↓reduceIte, reduceCtorEq,
    nonneg_word, Bool.false_and]
  exact put nan hw (by omega)

private theorem sub_neg (nan : Nat) {x y w : Nat} (hx : x < f.inf) (hy : y < f.inf)
    (hw : w < f.inf) (w0 : 0 < value f.n w)
    (h : value f.n x + value f.n w = value f.n y) : sub f nan x y = f.pack true w := by
  have rx : read f x = .finite ↑(value f.n x) false := read_word (f := f) false hx
  simp only [sub, fadd, rx, read_word true hy, addExact, Exact.scale, ↓reduceIte, reduceCtorEq,
    nonneg_word, Bool.false_and]
  exact putNeg nan hw (pos_of_value w0) _ (by omega)

/-- A negative word less a nonnegative one. -/
private theorem neg_sub (nan : Nat) {x y w : Nat} (hx : x < f.inf) (hy : y < f.inf)
    (hw : w < f.inf) (w0 : 0 < value f.n w)
    (h : value f.n x + value f.n y = value f.n w) :
    sub f nan (f.pack true x) y = f.pack true w := by
  simp only [sub, fadd, read_word true hx, read_word true hy, addExact, Exact.scale,
    ↓reduceIte, reduceCtorEq]
  exact putNeg nan hw (pos_of_value w0) _ (by omega)

private theorem mul_exact (nan : Nat) {u x w k : Nat} (hu : u < f.inf) (hx : x < f.inf)
    (hw : w < f.inf) (uv : value f.n u = k * 2 ^ f.q)
    (h : value f.n w = k * value f.n x) : fmul f .rn nan u x = w := by
  have ru : read f u = .finite ↑(value f.n u) false := read_word (f := f) false hu
  have rx : read f x = .finite ↑(value f.n x) false := read_word (f := f) false hx
  simp only [fmul, ru, rx, Exact.mul, nonneg_word, Bool.xor_false]
  rw [show (↑(value f.n u) * ↑(value f.n x) : Int) = ↑(value f.n w) * ↑(2 ^ f.q : Nat) by
    rw [uv, h]; push_cast; ac_rfl]
  exact put nan hw rfl

private theorem add_pos (nan : Nat) {x y w : Nat} (hx : x < f.inf) (hy : y < f.inf)
    (hw : w < f.inf) (h : value f.n x + value f.n y = value f.n w) :
    fadd f .rn nan x y = w := by
  have rx : read f x = .finite ↑(value f.n x) false := read_word (f := f) false hx
  have ry : read f y = .finite ↑(value f.n y) false := read_word (f := f) false hy
  simp only [fadd, rx, ry, addExact, Exact.scale, ↓reduceIte, reduceCtorEq, nonneg_word, Bool.false_and]
  exact put nan hw (by omega)

private theorem add_neg (nan : Nat) {x y w : Nat} (hx : x < f.inf) (hy : y < f.inf)
    (hw : w < f.inf) (h : value f.n w + value f.n x = value f.n y) :
    fadd f .rn nan (f.pack true x) y = w := by
  have ry : read f y = .finite ↑(value f.n y) false := read_word (f := f) false hy
  simp only [fadd, read_word true hx, ry, addExact, Exact.scale, ↓reduceIte, reduceCtorEq,
    nonneg_word, Bool.and_false]
  exact put nan hw (by omega)

/-- `H = 2^h` clears at most half of the significand. -/
def Halves (f : Format) (H : Nat) : Prop :=
  (∃ h, 0 < h ∧ H = 2 ^ h) ∧ H ∣ f.n ∧ H * H ≤ 2 * f.n

theorem halves16 : Halves binary16 (2 ^ 5) := ⟨⟨5, by decide, rfl⟩, by decide, by decide⟩
theorem halves64 : Halves binary64 (2 ^ 26) := ⟨⟨26, by decide, rfl⟩, by decide, by decide⟩
theorem unit16 : Unit binary16 := by unfold Unit; decide
set_option exponentiation.threshold 2048 in
theorem unit64 : Unit binary64 := by unfold Unit; decide +kernel

/-- Where the kernel adds the divisor. -/
def fix (f : Format) (nan r c : Nat) : Nat :=
  fadd f .rn nan r (if f.sign < r ∧ r < f.sign + f.inf then c else 0)

/-- The corrected residual is the remainder. -/
private theorem fixed (nan : Nat) {q r : Nat} (hc : c < f.inf)
    (res : (q * value f.n c ≤ value f.n a ∧
      ∃ w, w ≤ c ∧ value f.n w = value f.n a - q * value f.n c ∧
        value f.n w = value f.n a % value f.n c) ∨
      (value f.n a < q * value f.n c ∧
        ∃ v, v ≤ c ∧ value f.n v = q * value f.n c - value f.n a ∧
          ∃ w, w ≤ c ∧ value f.n w + value f.n v = value f.n c ∧
            value f.n w = value f.n a % value f.n c))
    (pos : ∀ w, w < f.inf → value f.n w + q * value f.n c = value f.n a → r = w)
    (neg : ∀ v, v < f.inf → 0 < value f.n v →
      value f.n a + value f.n v = q * value f.n c → r = f.pack true v) :
    fix f nan r c < f.inf ∧ value f.n (fix f nan r c) = value f.n a % value f.n c := by
  have fs := f.room
  rcases res with ⟨le, w, wc, wv, wm⟩ | ⟨lt, v, vc, vv, w, wc, wv, wm⟩
  · rw [pos w (by omega) (by omega), fix, ite_eq_right (by omega),
      add_pos nan (by omega) f.pos (w := w) (by omega) (by rw [v0]; omega)]
    exact ⟨by omega, wm⟩
  · have vp : 0 < value f.n v := by omega
    have := pos_of_value vp
    have pk : f.pack true v = f.sign + v := by simp [Format.pack]
    rw [neg v (by omega) vp (by omega), fix, ite_eq_left (by rw [pk]; omega),
      add_neg nan (by omega) hc (w := w) (by omega) wv]
    exact ⟨by omega, wm⟩

private theorem finite {i : Nat} (g : value f.n i < value f.n f.inf) : i < f.inf :=
  Nat.lt_of_not_le fun k => by
    rcases Nat.eq_or_lt_of_le k with e | e
    · rw [e] at g; omega
    · have := increasing f.nt e; omega

/-- The split step returns the remainder for every rounded quotient below `H`. -/
theorem split_correct (nan : Nat) {H : Nat} (half : Halves f H) (one : Unit f)
    (ha : a < f.inf) (hc : c < f.inf) (c0 : 0 < c) (ht : fdiv f .rn nan a c < f.inf)
    (hq : value f.n (fdiv f .rn nan a c) < H * 2 ^ f.q) :
    splitStep f nan H a c < f.inf ∧
      value f.n (splitStep f nan H a c) = value f.n a % value f.n c := by
  have Q := qpos f
  have cv := Division.positive f.nt c0
  obtain ⟨⟨h, h0, rfl⟩, dvd, hHH⟩ := half
  have Hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have h2 : 2 ∣ 2 ^ h := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h0
    exact ⟨2 ^ (0 + k), by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have Hn : 2 ^ h ≤ f.n := Nat.le_of_dvd f.nt dvd
  have de := div_eq (f := f) nan ha hc c0
  obtain ⟨u, ui, ue, uv⟩ := trunc nan ht
  rw [de] at ht hq uv
  have fits := bounded one ha cv ht uv (Nat.div_mul_le_self _ _)
  generalize hqq : value f.n (quot f a c) / 2 ^ f.q = q at uv fits
  have qH : q < 2 ^ h := hqq ▸ (Nat.div_lt_iff_lt_mul Q).mpr hq
  have hb : value f.n (quot f a c) < 4 * f.n * 2 ^ f.q :=
    Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_right _ (by omega))
  have res := residual cv c0 ht hb
  have dif := difference cv c0 ht dvd h2 Hp hHH (hqq ▸ qH)
  simp only [hqq] at res dif
  obtain ⟨⟨p, hp⟩, ⟨s, hs⟩⟩ := products (f := f) (c := c) Hp dvd ⟨h, rfl⟩ hHH qH
  obtain ⟨m, tv, -, cs⟩ := top_value f.nt Hp dvd c
  have tl : top (2 ^ h) c ≤ c := Nat.div_mul_le_self _ _
  have ti : top (2 ^ h) c < f.inf := Nat.lt_of_le_of_lt tl hc
  have tc : value f.n (top (2 ^ h) c) ≤ value f.n c := by omega
  -- The low part of the divisor.
  obtain ⟨l, li, lv⟩ : ∃ l, l < f.inf ∧
      value f.n l + value f.n (top (2 ^ h) c) = value f.n c := by
    obtain ⟨l, ll, lv⟩ := below (f := f) (c := c)
      (Nat.dvd_sub (spacing_dvd (Nat.le_refl _)) ⟨m * 2 ^ h, by rw [tv, Nat.mul_comm]⟩)
      (Nat.sub_le (value f.n c) (value f.n (top (2 ^ h) c)))
    exact ⟨l, by omega, by omega⟩
  have qc : q * value f.n c = q * value f.n (top (2 ^ h) c) + q * value f.n l := by
    rw [← Nat.mul_add]; congr 1; omega
  have hs : value f.n s = q * value f.n l := by rw [hs]; congr 1; omega
  have av := increasing f.nt ha
  have pi : p < f.inf := finite (by omega)
  have si : s < f.inf := finite (by omega)
  have st : splitStep f nan (2 ^ h) a c = fix f nan (sub f nan (sub f nan a p) s) c := by
    simp only [splitStep, fix, ue, sub_pos nan hc ti li lv, mul_exact nan ui ti pi uv hp,
      mul_exact nan ui li si uv hs]
  rw [st]
  refine fixed nan hc res (fun w wi wv => ?_) (fun v vi vp vv => ?_)
  · rcases dif with ⟨le, d, dv⟩ | ⟨lt, d, dv⟩
    · have di : d < f.inf := finite (by omega)
      rw [sub_pos nan ha pi di (by omega), sub_pos nan (w := w) di si wi (by omega)]
    · omega
  · rcases dif with ⟨le, d, dv⟩ | ⟨lt, d, dv⟩
    · have di : d < f.inf := finite (by omega)
      rw [sub_pos nan ha pi di (by omega), sub_neg nan di si vi vp (by omega)]
    · have di : d < f.inf := finite (by omega)
      rw [sub_neg nan ha pi di (by omega) (by omega), neg_sub nan di si vi vp (by omega)]

/-- The significand of `c` leaves room for a factor up to `H`. -/
def Short (f : Format) (H c : Nat) : Prop :=
  ∃ k e, value f.n c = k * 2 ^ e ∧ k * H ≤ 2 * f.n

/-- The step for a short divisor: its product with the quotient is exact. -/
def shortStep (f : Format) (nan a c : Nat) : Nat :=
  fix f nan (sub f nan a
    (fmul f .rn nan (roundToIntegral f .rz nan (fdiv f .rn nan a c)) c)) c

/-- The short step returns the remainder for every rounded quotient below `H`. -/
theorem short_correct (nan : Nat) {H : Nat} (small : H ≤ 4 * f.n) (one : Unit f)
    (short : Short f H c) (ha : a < f.inf) (hc : c < f.inf) (c0 : 0 < c)
    (ht : fdiv f .rn nan a c < f.inf)
    (hq : value f.n (fdiv f .rn nan a c) < H * 2 ^ f.q) :
    shortStep f nan a c < f.inf ∧
      value f.n (shortStep f nan a c) = value f.n a % value f.n c := by
  have cv := Division.positive f.nt c0
  have de := div_eq (f := f) nan ha hc c0
  obtain ⟨u, ui, ue, uv⟩ := trunc nan ht
  rw [de] at ht hq uv
  have fits := bounded one ha cv ht uv (Nat.div_mul_le_self _ _)
  have qH := (Nat.div_lt_iff_lt_mul (qpos f)).mpr hq
  have res := residual cv c0 ht (Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_right _ small))
  dsimp only at res
  generalize value f.n (quot f a c) / 2 ^ f.q = q at *
  obtain ⟨k, e, ce, room⟩ := short
  obtain ⟨p, hp⟩ := ExactReduce.grid f.nt e (q * k) (Nat.le_trans
    (Nat.mul_le_mul_right k (Nat.le_of_lt qH)) (by rwa [Nat.mul_comm]))
  have hp : value f.n p = q * value f.n c := by rw [hp, ce, Nat.mul_assoc]
  have pi : p < f.inf := finite (by omega)
  rw [shortStep, ue, mul_exact nan ui hc pi uv hp]
  exact fixed nan hc res (fun w wi wv => sub_pos nan ha pi wi (by omega))
    fun v vi vp vv => sub_neg nan ha pi vi vp (by omega)

/-- Scaling by a power of two is exact unless it overflows. -/
theorem scaled_up (nan : Nat) {k u : Nat} (hc : c < f.inf) (hu : u < f.inf)
    (uv : value f.n u = 2 ^ k * 2 ^ f.q) (h : fmul f .rn nan u c < f.inf) :
    value f.n (fmul f .rn nan u c) = value f.n c * 2 ^ k := by
  obtain ⟨w, hw⟩ := ExactReduce.grid f.nt (Dyadic.shift f.n c + k) (Dyadic.mant f.n c)
    (Nat.le_of_lt (Division.mant_lt f.nt c))
  have hw : value f.n w = 2 ^ k * value f.n c := by
    rw [hw, Dyadic.fields, Nat.pow_add]; ac_rfl
  by_cases wi : w < f.inf
  · rw [mul_exact nan hu hc wi uv hw, hw, Nat.mul_comm]
  · -- The exact product is at least the overflow threshold.
    exfalso
    have ru : read f u = .finite ↑(value f.n u) false := read_word (f := f) false hu
    have rc : read f c = .finite ↑(value f.n c) false := read_word (f := f) false hc
    have e : (↑(value f.n u) * ↑(value f.n c) : Int) = ↑(value f.n w * 2 ^ f.q) := by
      rw [uv, hw]; push_cast; ac_rfl
    simp only [fmul, ru, rc, Exact.mul, nonneg_word, Bool.xor_false, writeMode, e, roundMag,
      Int.natAbs_natCast, Format.pack, Bool.false_eq_true, ↓reduceIte] at h
    have p := f.pos
    have over := ((round_correct f (qpos f) (value f.n w * 2 ^ f.q)).2 (f.inf - 1)
      (by omega)).mpr (Or.inl (by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ f.inf)]
        have h1 := increasing f.nt (show f.inf - 1 < f.inf by omega)
        have h2 := value_mono (f := f) (Nat.le_of_not_lt wi)
        have h3 := Nat.mul_lt_mul_of_pos_left h1 (qpos f)
        have h4 := Nat.mul_le_mul_left (2 ^ f.q) h2
        rw [Nat.mul_comm (value f.n w)]
        omega))
    omega

end words

section whole
open Fused IEEE754
variable {f : Format}

/-- The kernel's test: the rounded quotient is below `L`. -/
def Below (f : Format) (nan L a c : Nat) : Prop :=
  fdiv f .rn nan a c < f.inf ∧ value f.n (fdiv f .rn nan a c) < L * 2 ^ f.q

/-- `st` returns the remainder by a divisor in `S` when the quotient is below `L`. -/
def Reduces (f : Format) (nan L : Nat) (S : Nat → Prop) (st : Nat → Nat → Nat) : Prop :=
  ∀ a c, a < f.inf → c < f.inf → 0 < c → S c → Below f nan L a c →
    st a c < f.inf ∧ value f.n (st a c) = value f.n a % value f.n c

theorem fused (nan : Nat) : Reduces f nan (4 * f.n) (fun _ => True) (step f nan) :=
  fun _ _ ha hc c0 _ h => step_correct nan ha hc c0 h.1 h.2

theorem split (nan : Nat) {H : Nat} (half : Halves f H) (one : Unit f) :
    Reduces f nan H (fun _ => True) (splitStep f nan H) :=
  fun _ _ ha hc c0 _ h => split_correct nan half one ha hc c0 h.1 h.2

theorem short (nan : Nat) {H : Nat} (small : H ≤ 4 * f.n) (one : Unit f) :
    Reduces f nan H (Short f H) (shortStep f nan) :=
  fun _ _ ha hc c0 s h => short_correct nan small one s ha hc c0 h.1 h.2

/-- A step by `c 2^k` and one by `c`. -/
theorem twice {st : Nat → Nat → Nat} {S : Nat → Prop} {nan L : Nat}
    (good : Reduces f nan L S st) {a c s k : Nat} (ha : a < f.inf) (hc : c < f.inf)
    (hs : s < f.inf) (c0 : 0 < c) (sv : value f.n s = value f.n c * 2 ^ k)
    (Sc : S c) (Ss : S s) (h1 : Below f nan L a s) (h2 : Below f nan L (st a s) c) :
    st (st a s) c < f.inf ∧ value f.n (st (st a s) c) = value f.n a % value f.n c := by
  have s0 : 0 < s := Nat.pos_of_ne_zero fun z => by
    have := Nat.mul_pos (Division.positive f.nt c0) (Nat.pow_pos (n := k) (show 0 < 2 by decide))
    rw [← sv, z] at this
    simp [value] at this
  have ⟨ri, rv⟩ := good a s ha hs s0 Ss h1
  have ⟨wi, wv⟩ := good _ c ri hc c0 Sc h2
  exact ⟨wi, by rw [wv, rv, sv, scaled]⟩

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

/-- The remainder of the magnitudes, with the sign of `x`, is C's `fmod`. -/
theorem signed (nan : Nat) {x y w : Nat} (ha : x % f.sign < f.inf) (hb : y % f.sign < f.inf)
    (b0 : 0 < y % f.sign)
    (h : w < f.inf ∧ value f.n w = value f.n (x % f.sign) % value f.n (y % f.sign)) :
    f.pack (decide (f.sign ≤ x)) w = fmod f nan x y := by
  simp only [fmod]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), encoded h.1 h.2]

/-- One step on the magnitudes and the sign of `x`. -/
theorem fast_correct {st : Nat → Nat → Nat} {S : Nat → Prop} {nan L : Nat}
    (good : Reduces f nan L S st) {x y : Nat} (ha : x % f.sign < f.inf)
    (hb : y % f.sign < f.inf) (b0 : 0 < y % f.sign) (Sb : S (y % f.sign))
    (h : Below f nan L (x % f.sign) (y % f.sign)) :
    f.pack (decide (f.sign ≤ x)) (st (x % f.sign) (y % f.sign)) = fmod f nan x y :=
  signed nan ha hb b0 (good _ _ ha hb b0 Sb h)

/-- Two steps. -/
theorem slow_correct {st : Nat → Nat → Nat} {S : Nat → Prop} {nan L : Nat}
    (good : Reduces f nan L S st) {x y s k : Nat} (ha : x % f.sign < f.inf)
    (hb : y % f.sign < f.inf) (hs : s < f.inf) (b0 : 0 < y % f.sign)
    (sv : value f.n s = value f.n (y % f.sign) * 2 ^ k) (Sb : S (y % f.sign)) (Ss : S s)
    (h1 : Below f nan L (x % f.sign) s)
    (h2 : Below f nan L (st (x % f.sign) s) (y % f.sign)) :
    f.pack (decide (f.sign ≤ x)) (st (st (x % f.sign) s) (y % f.sign)) = fmod f nan x y :=
  signed nan ha hb b0 (twice good ha hb hs b0 sv Sb Ss h1 h2)

/-! ## Computing in a wider format -/

variable {g : Format}

/-- A widened word is short in the wider format. -/
theorem wide_short (h : Division.Widening f g) {H a A : Nat} (room : f.n * H ≤ g.n)
    (hA : value g.n A = 2 ^ h.gap * value f.n a) : Short g H A := by
  refine ⟨Dyadic.mant f.n a, h.gap + Dyadic.shift f.n a, ?_, ?_⟩
  · rw [hA, Dyadic.fields, Nat.pow_add]; ac_rfl
  · have := Nat.mul_le_mul_right H (Nat.le_of_lt (Division.mant_lt f.nt a))
    rw [Nat.mul_assoc] at this
    omega

/-- A remainder of widened words narrows to the remainder. -/
theorem narrowed (h : Division.Widening f g) (nan : Nat) {a c A C w : Nat} (ha : a < f.inf)
    (hc : c < f.inf) (c0 : 0 < c) (hA : value g.n A = 2 ^ h.gap * value f.n a)
    (hC : value g.n C = 2 ^ h.gap * value f.n c) (hw : w < g.inf)
    (wv : value g.n w = value g.n A % value g.n C) :
    Odd.shrink h.toExtension nan w < f.inf ∧
      value f.n (Odd.shrink h.toExtension nan w) = value f.n a % value f.n c := by
  -- The remainder is a word of the narrow format.
  obtain ⟨r, ri, rv⟩ : ∃ r, r < f.inf ∧ value f.n r = value f.n a % value f.n c := by
    by_cases le : c ≤ a
    · obtain ⟨r, rc, rv⟩ := below (f := f) (c := c)
        ((Nat.dvd_mod_iff (spacing_dvd (Nat.le_refl _))).mpr (spacing_dvd le)) (Nat.le_of_lt
          (Nat.mod_lt (value f.n a) (Division.positive f.nt c0)))
      exact ⟨r, by omega, rv⟩
    · exact ⟨a, ha, (Nat.mod_eq_of_lt (increasing f.nt (Nat.lt_of_not_le le))).symm⟩
  have e : value g.n w = 2 ^ h.gap * value f.n r := by
    rw [wv, hA, hC, Nat.mul_mod_mul_left, rv]
  have ws := Nat.lt_trans hw g.room
  have : Odd.shrink h.toExtension nan w = r := by
    have s0 : ¬ g.sign ≤ w := Nat.not_le.mpr ws
    simp only [Odd.shrink, Nat.mod_eq_of_lt ws, Nat.not_lt.mpr (Nat.le_of_lt hw),
      Nat.ne_of_lt hw, s0, decide_false, ↓reduceIte, Format.pack, Bool.false_eq_true]
    rw [e]
    exact round_exact f (Nat.pow_pos (by decide)) (Nat.le_of_lt ri)
  exact ⟨this ▸ ri, this ▸ rv⟩

/-- One step in the wider format on widened magnitudes. -/
theorem fast_wide (h : Division.Widening f g) {nan nanw H x y : Nat} (small : H ≤ 4 * g.n)
    (room : f.n * H ≤ g.n) (one : Unit g) (ha : x % f.sign < f.inf)
    (hb : y % f.sign < f.inf) (b0 : 0 < y % f.sign) :
    let A := Odd.widen h.toExtension nanw (x % f.sign)
    let C := Odd.widen h.toExtension nanw (y % f.sign)
    Below g nanw H A C →
      f.pack (decide (f.sign ≤ x)) (Odd.shrink h.toExtension nan (shortStep g nanw A C)) =
        fmod f nan x y := by
  intro A C below
  obtain ⟨A', Ai, Av, Ae⟩ := Division.wide_pack h ha false nanw
  obtain ⟨C', Ci, Cv, Ce⟩ := Division.wide_pack h hb false nanw
  have hA : A = A' := Ae
  have hC : C = C' := Ce
  rw [hA, hC] at below ⊢
  have C0 : 0 < C' := Nat.pos_of_ne_zero fun z => by
    have := Nat.mul_pos (Nat.pow_pos (n := h.gap) (show 0 < 2 by decide))
      (Division.positive f.nt b0)
    rw [← Cv, z] at this
    simp [value] at this
  have ⟨wi, wv⟩ := short nanw small one A' C' Ai Ci C0 (wide_short h room Cv) below
  exact signed nan ha hb b0 (narrowed h nan ha hb b0 Av Cv wi wv)

/-- Two steps in the wider format. -/
theorem slow_wide (h : Division.Widening f g) {nan nanw H x y s k : Nat}
    (small : H ≤ 4 * g.n) (room : f.n * H ≤ g.n) (one : Unit g) (ha : x % f.sign < f.inf)
    (hb : y % f.sign < f.inf) (b0 : 0 < y % f.sign) (hs : s < g.inf) :
    let A := Odd.widen h.toExtension nanw (x % f.sign)
    let C := Odd.widen h.toExtension nanw (y % f.sign)
    value g.n s = value g.n C * 2 ^ k → Below g nanw H A s →
      Below g nanw H (shortStep g nanw A s) C →
      f.pack (decide (f.sign ≤ x))
        (Odd.shrink h.toExtension nan (shortStep g nanw (shortStep g nanw A s) C)) =
          fmod f nan x y := by
  intro A C sv h1 h2
  obtain ⟨A', Ai, Av, Ae⟩ := Division.wide_pack h ha false nanw
  obtain ⟨C', Ci, Cv, Ce⟩ := Division.wide_pack h hb false nanw
  have hA : A = A' := Ae
  have hC : C = C' := Ce
  rw [hC] at sv
  rw [hA] at h1
  rw [hA, hC] at h2 ⊢
  have C0 : 0 < C' := Nat.pos_of_ne_zero fun z => by
    have := Nat.mul_pos (Nat.pow_pos (n := h.gap) (show 0 < 2 by decide))
      (Division.positive f.nt b0)
    rw [← Cv, z] at this
    simp [value] at this
  have Sc := wide_short h room Cv
  have Ss : Short g H s := by
    obtain ⟨m, e, ce, r⟩ := Sc
    exact ⟨m, e + k, by rw [sv, ce, Nat.pow_add, Nat.mul_assoc], r⟩
  have ⟨wi, wv⟩ := twice (short nanw small one) Ai Ci hs C0 sv Sc Ss h1 h2
  exact signed nan ha hb b0 (narrowed h nan ha hb b0 Av Cv wi wv)

/-- Binary32 in binary64 takes quotients below 2^29. -/
theorem single_room : 2 ^ 29 ≤ 4 * binary64.n ∧ binary32.n * 2 ^ 29 ≤ binary64.n := by decide

end whole

/-- The next quotient above `2^(p+1)` already fails. In binary16, words 4609
and 3 have the rounded quotient 4100, and the step does not return their
remainder. -/
theorem sharp : value 1024 (IEEE754.fdiv binary16 .rn 0 4609 3) = 4100 * 2 ^ 24 ∧
    value 1024 (step binary16 0 4609 3) ≠ value 1024 4609 % value 1024 3 := by
  decide +kernel

/-- A quotient of 33 already breaks the split step in binary16, whose limit is 32. -/
theorem split_sharp : value 1024 (IEEE754.fdiv binary16 .rn 0 7184 2017) = 33 * 2 ^ 24 ∧
    value 1024 (splitStep binary16 0 (2 ^ 5) 7184 2017) ≠
      value 1024 7184 % value 1024 2017 := by
  decide +kernel

end AsIf.Optimizations.Remainder
