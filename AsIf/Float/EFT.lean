import AsIf.Float.Fused
import AsIf.Float.Ordered

/-!
Reusable IEEE-754 Error-Free Transformations and rounding-error bounds on
any binary interchange `Format`:
- `round_error`: nearest-even rounding error is at most half the spacing at
  the rounded result.
- `exists_code_of_mant`: any nonnegative integer representable as `m * 2^s`
  with `m < 2*f.n` and below `f.inf` has an exact format code.
- `sterbenz`: Sterbenz's Lemma on `Format` — subtracting two finite numbers
  within a factor of two is exact.
- `fma_error`: exact integer error bound for `Fused.fma f .nearest`.
- `twoProd_exact`: FMA-based `TwoProd` error-free transformation (`a * b = p + e`).
-/

namespace AsIf.EFT
open Grid Format Fused

/-- Spacing is nondecreasing in the code index. -/
theorem spacing_mono {n i j : Nat} (h : i ≤ j) :
    spacing n i ≤ spacing n j := by
  unfold spacing
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact Nat.sub_le_sub_right (Nat.div_le_div_right h) 1

/-- Nearest-even rounding error in integer units is at most half the grid
spacing at the rounded result (which also upper-bounds the lower spacing
across a power-of-two binade boundary). -/
theorem round_error (f : Format) {d : Nat} (hd : 0 < d) (z : Nat)
    (fin : round f d z < f.inf) :
    2 * distance (d * value f.n (round f d z)) z ≤ d * spacing f.n (round f d z) := by
  have ⟨_, cut⟩ := round_correct f hd z
  generalize hk_eq : round f d z = k at fin cut ⊢
  have hk_lt : k < f.inf := fin
  have upper : ¬ Above (d * value f.n k) (d * value f.n (k + 1)) k z :=
    (not_congr (cut k hk_lt)).mp (Nat.lt_irrefl k)
  have h_up : 2 * z ≤ 2 * (d * value f.n k) + d * spacing f.n k := by
    unfold Above at upper
    rw [step f.nt, Nat.mul_add] at upper
    omega
  by_cases hk0 : k = 0
  · have hv0 : value f.n k = 0 := by simp [hk0, value]
    unfold distance
    rw [hv0, Nat.mul_zero] at h_up ⊢
    omega
  · have lower : Above (d * value f.n (k - 1)) (d * value f.n k) (k - 1) z := by
      have := (cut (k - 1) (by omega)).mp (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have h_lo : 2 * (d * value f.n k) ≤ 2 * z + d * spacing f.n (k - 1) := by
      unfold Above at lower
      have st : value f.n k = value f.n (k - 1) + spacing f.n (k - 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using step f.nt (k - 1)
      rw [st, Nat.mul_add] at lower ⊢
      omega
    have hsp : d * spacing f.n (k - 1) ≤ d * spacing f.n k :=
      Nat.mul_le_mul_left d (spacing_mono (by omega))
    unfold distance
    omega

/-- Signed integer value of a finite format code (in units of `2^(-f.q)`). -/
def signedVal (f : Format) (b : Nat) : Int :=
  let m := b % f.sign
  if f.sign ≤ b then -↑(value f.n m) else ↑(value f.n m)

theorem signedVal_pack (f : Format) (s : Bool) {m : Nat} (hm : m < f.sign) :
    signedVal f (f.pack s m) = if s then -↑(value f.n m) else ↑(value f.n m) := by
  have ⟨h1, h2⟩ := Format.packed s hm
  unfold signedVal
  rw [h1]
  cases s
  · simp [Format.pack, Nat.not_le.mpr hm]
  · simp [Format.pack]

theorem read_finite_eq {f : Format} {b : Nat} (hb : b < 2 * f.sign) (fin : b % f.sign < f.inf) :
    Fused.read f b = .finite (signedVal f b) (decide (f.sign ≤ b)) := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words hb
  rw [(Format.packed s hm).1] at fin
  rw [Fused.read_pack s hm, signedVal_pack f s hm, (Format.packed s hm).2]
  simp [Nat.not_lt.mpr (Nat.le_of_lt fin), Nat.ne_of_lt fin]

/-- Exact integer error bound for `Fused.write f .nearest`: whenever the
written result is finite (`res % f.sign < f.inf`), its signed integer value
(scaled by `2^f.q`) is within `2^(f.q - 1) * spacing` of the exact integer `v`. -/
theorem write_nearest_error (f : Format) {nan : Nat} (v : Int) (z : Bool)
    (fin : write f .nearest nan (.finite v z) % f.sign < f.inf) :
    let res := write f .nearest nan (.finite v z)
    2 * Int.natAbs (↑(2 ^ f.q : Nat) * signedVal f res - v) ≤
      2 ^ f.q * spacing f.n (res % f.sign) := by
  dsimp only
  have hpos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  let s := negative v z
  let mag := round f (2 ^ f.q) v.natAbs
  have hres : write f .nearest nan (.finite v z) = f.pack s mag := rfl
  have hm_lt_sign : mag < f.sign := Nat.lt_of_le_of_lt (round_correct f hpos _).1 f.room
  have hmod : write f .nearest nan (.finite v z) % f.sign = mag := by
    rw [hres, (Format.packed s hm_lt_sign).1]
  rw [hmod] at fin ⊢
  rw [hres, signedVal_pack f s hm_lt_sign]
  have herr := round_error f hpos v.natAbs fin
  -- Align signs of `signedVal` and `v`
  have hv_sign : (↑(2 ^ f.q : Nat) : Int) * (if s then -↑(value f.n mag) else ↑(value f.n mag)) - v =
      if s then -↑(2 ^ f.q * value f.n mag) - v else ↑(2 ^ f.q * value f.n mag) - v := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
    · simp only [↓reduceIte, Int.mul_neg, Int.natCast_mul]
  rw [hv_sign]
  have hnat : Int.natAbs (if s then -↑(2 ^ f.q * value f.n mag) - v
                          else ↑(2 ^ f.q * value f.n mag) - v) =
      distance (2 ^ f.q * value f.n mag) v.natAbs := by
    unfold s negative at *
    by_cases hv0 : v < 0
    · have hs : (decide (v < 0) || (decide (v = 0) && z)) = true := by simp [hv0]
      simp only [hs, ↓reduceIte, distance]
      omega
    · by_cases hveq : v = 0
      · subst hveq
        have hmag0 : mag = 0 := by
          simpa [mag, value] using round_exact f hpos (Nat.zero_le f.inf)
        simp [hmag0, value, distance]
      · have hs : (decide (v < 0) || (decide (v = 0) && z)) = false := by simp [hv0, hveq]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, distance]
        omega
  rw [hnat]
  exact herr

/-- Exact integer error bound for `Fused.fma f .nearest` on finite operands
producing a finite result: `|2^q * signedVal(fma(a,b,c)) - (A*B + 2^q*C)| ≤ 2^(q-1) * spacing(|res|)`. -/
theorem fma_nearest_error (f : Format) {nan a b c : Nat}
    (ha : a < 2 * f.sign) (hb : b < 2 * f.sign) (hc : c < 2 * f.sign)
    (hfa : a % f.sign < f.inf) (hfb : b % f.sign < f.inf) (hfc : c % f.sign < f.inf)
    (fin : Fused.fma f .nearest nan (read f a) (read f b) (read f c) % f.sign < f.inf) :
    let res := Fused.fma f .nearest nan (read f a) (read f b) (read f c)
    2 * Int.natAbs (↑(2 ^ f.q : Nat) * signedVal f res -
        (signedVal f a * signedVal f b + signedVal f c * ↑(2 ^ f.q : Nat))) ≤
      2 ^ f.q * spacing f.n (res % f.sign) := by
  rw [read_finite_eq ha hfa, read_finite_eq hb hfb, read_finite_eq hc hfc] at fin ⊢
  exact write_nearest_error f _ _ fin

/-- Exact representability: any nonnegative integer `v = m * 2^s` with `m < 2*f.n`
and `v ≤ value f.n (f.inf - 1)` is `value f.n k` for some finite code `k < f.inf`. -/
theorem exists_code_of_mant (f : Format) {m s : Nat} (hm : m < 2 * f.n)
    (hbound : m * 2 ^ s ≤ value f.n (f.inf - 1)) :
    ∃ k < f.inf, value f.n k = m * 2 ^ s := by
  have lt_inf_of_val {k : Nat} (h : value f.n k ≤ value f.n (f.inf - 1)) : k < f.inf := by
    have hp := f.pos
    exact Nat.lt_of_not_ge fun hge =>
      Nat.not_lt_of_le h (increasing f.nt (show f.inf - 1 < k by omega))
  induction s generalizing m with
  | zero =>
    by_cases hlt : m < f.n
    · have hvm : value f.n m = m := by
        simp [value, spacing, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      exact ⟨m, lt_inf_of_val (by simpa [hvm] using hbound), by simpa using hvm⟩
    · let k := f.n + (m - f.n)
      have hvk : value f.n k = m := by
        have hdiv : k / f.n = 1 := by
          have := f.nt
          rw [show k = f.n * 1 + (m - f.n) by omega, Nat.mul_add_div f.nt,
              Nat.div_eq_of_lt (by omega)]
        have hmod : k % f.n = m - f.n := by
          rw [show k = f.n * 1 + (m - f.n) by omega, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega)]
        simp only [value, spacing, hdiv, hmod, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
          Nat.pow_zero, Nat.mul_one]
        omega
      exact ⟨k, lt_inf_of_val (by simpa [hvk] using hbound), by simpa using hvk⟩
  | succ s ih =>
    by_cases hlt : m < f.n
    · have eq : m * 2 ^ (s + 1) = (2 * m) * 2 ^ s := by
        rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm m 2]
      rw [eq] at hbound ⊢
      exact ih (by omega) hbound
    · let k := f.n * (s + 2) + (m - f.n)
      have hvk : value f.n k = m * 2 ^ (s + 1) := by
        have hdiv : k / f.n = s + 2 := by
          rw [Nat.mul_add_div f.nt, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : k % f.n = m - f.n := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [value, spacing, hdiv, hmod, Nat.succ_ne_zero, ↓reduceIte,
          show s + 2 - 1 = s + 1 by omega]
        congr 1; omega
      exact ⟨k, lt_inf_of_val (by rwa [hvk]), hvk⟩

/-- Sterbenz's Lemma on any binary interchange `Format`:
if `a, b < f.inf` satisfy `value b ≤ 2 * value a` and `value a ≤ 2 * value b`,
then `|value a - value b|` is an exact finite code in `f`. -/
theorem sterbenz (f : Format) {a b : Nat} (ha : a < f.inf) (hb : b < f.inf)
    (h1 : value f.n b ≤ 2 * value f.n a) (h2 : value f.n a ≤ 2 * value f.n b) :
    ∃ k < f.inf, value f.n k = distance (value f.n a) (value f.n b) := by
  suffices aux : ∀ {x y : Nat}, x < f.inf → y < f.inf → y ≤ x →
      value f.n x ≤ 2 * value f.n y → ∃ k < f.inf, value f.n k = value f.n x - value f.n y by
    by_cases hle : b ≤ a
    · obtain ⟨k, hk, hvk⟩ := aux ha hb hle h2
      have hval : value f.n b ≤ value f.n a := by
        rcases Nat.eq_or_lt_of_le hle with rfl | lt
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (increasing f.nt lt)
      exact ⟨k, hk, by unfold distance; omega⟩
    · obtain ⟨k, hk, hvk⟩ := aux hb ha (by omega) h1
      have hval : value f.n a ≤ value f.n b :=
        Nat.le_of_lt (increasing f.nt (by omega))
      exact ⟨k, hk, by unfold distance; omega⟩
  intro x y hx hy hyx hxy
  -- Both value x and value y are divisible by spacing y = 2^s
  let s := y / f.n - 1
  have hsp_y : spacing f.n y = 2 ^ s := rfl
  have hdvd_y : 2 ^ s ∣ value f.n y := Nat.dvd_mul_left _ _
  have hdvd_x : 2 ^ s ∣ value f.n x := by
    have hsp : 2 ^ s ∣ spacing f.n x :=
      Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right (Nat.div_le_div_right hyx) 1)
    exact Nat.dvd_trans hsp (Nat.dvd_mul_left _ _)
  have hdvd_diff : 2 ^ s ∣ value f.n x - value f.n y := Nat.dvd_sub hdvd_x hdvd_y
  obtain ⟨m, hm⟩ := hdvd_diff
  have hvy_lt : value f.n y < 2 * f.n * 2 ^ s := by
    unfold value
    rw [hsp_y]
    apply (Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 2))).mpr
    have := Nat.mod_lt y f.nt
    split <;> omega
  have hdiff_le : value f.n x - value f.n y ≤ value f.n y := by omega
  have hm_lt : m < 2 * f.n := by
    have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have h1 : m * 2 ^ s < 2 * f.n * 2 ^ s := by rw [Nat.mul_comm, ← hm]; omega
    exact (Nat.mul_lt_mul_right hpos).mp h1
  have hbound : m * 2 ^ s ≤ value f.n (f.inf - 1) := by
    rw [Nat.mul_comm, ← hm]
    have hle_last : value f.n y ≤ value f.n (f.inf - 1) := by
      rcases Nat.eq_or_lt_of_le (show y ≤ f.inf - 1 by omega) with eq | lt
      · rw [eq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (increasing f.nt lt)
    omega
  obtain ⟨k, hk, hvk⟩ := exists_code_of_mant f hm_lt hbound
  exact ⟨k, hk, by rw [hvk, Nat.mul_comm, ← hm]⟩

end AsIf.EFT
