import AsIf.Float.Hypot
import AsIf.Float.EFT

/-!
Exactness theorems for correctly-rounded `hypot(x, y) = RN(√(x² + y²))`
via same-precision residual verification.

Given any finite candidate `h` (such as `RN(√(RN(x² + y²)))`) within one
ULP of `√(x² + y²)`, the exact residual `Δ = (X² + Y²) - H²` determines
whether the true nearest-even result is `h - 1`, `h`, or `h + 1` by
comparing `4 * Δ` against the exact midpoint offsets:
- Upper midpoint `(h + (h+1))² - 4*h² = 4 * h * sp(h) + sp(h)²`
- Lower midpoint `4*h² - ((h-1) + h)² = 4 * h * sp(h-1) - sp(h-1)²`

When `|Δ|` is separated from those midpoint thresholds by more than the
rounding error of the FMA residual computation, the branchless ±1 ULP
update `h + (rem > thr) - (rem < -thr)` is provably bit-exact IEEE-754 RN.
-/

namespace AsIf.HypotExact
open Grid Format Fused Hypot EFT

/-- Exact algebraic identity for the upper squared-midpoint offset above `h`. -/
theorem upper_offset (f : Format) (h : Nat) :
    midpoint4 f.n h = 4 * value f.n h ^ 2 + 4 * value f.n h * spacing f.n h + spacing f.n h ^ 2 := by
  unfold midpoint4
  rw [step f.nt]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have hc : spacing f.n h * value f.n h = value f.n h * spacing f.n h := Nat.mul_comm ..
  omega

/-- Exact algebraic identity for the lower squared-midpoint offset below `h` (`h > 0`). -/
theorem lower_offset (f : Format) {h : Nat} (hh : 0 < h) :
    midpoint4 f.n (h - 1) + 4 * value f.n h * spacing f.n (h - 1) =
      4 * value f.n h ^ 2 + spacing f.n (h - 1) ^ 2 := by
  unfold midpoint4
  rw [Nat.sub_add_cancel hh]
  have st : value f.n h = value f.n (h - 1) + spacing f.n (h - 1) := by
    simpa [Nat.sub_add_cancel hh] using step f.nt (h - 1)
  rw [st]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have hc : spacing f.n (h - 1) * value f.n (h - 1) = value f.n (h - 1) * spacing f.n (h - 1) :=
    Nat.mul_comm ..
  omega

/-- If `4 * S` lies strictly between `midpoint4(h - 1)` and `midpoint4(h)`,
then `mag f S = h` exactly (independent of tie parity). -/
theorem mag_eq_of_strict_bracket (f : Format) {S h : Nat} (hh0 : 0 < h) (hh : h < f.inf)
    (hlo : midpoint4 f.n (h - 1) < 4 * S) (hhi : 4 * S < midpoint4 f.n h) :
    mag f S = h := by
  have ⟨_, ck⟩ := mag_correct f S
  have h1 : h - 1 < mag f S := (ck (h - 1) (by omega)).mpr (Or.inl hlo)
  have h2 : ¬ (h < mag f S) := by
    rw [ck h hh]
    unfold AboveSq
    omega
  omega

/-- If `4 * S` lies strictly between `midpoint4(h)` and `midpoint4(h + 1)`,
then `mag f S = h + 1` exactly. -/
theorem mag_eq_succ_of_strict_bracket (f : Format) {S h : Nat} (hh : h + 1 < f.inf)
    (hlo : midpoint4 f.n h < 4 * S) (hhi : 4 * S < midpoint4 f.n (h + 1)) :
    mag f S = h + 1 :=
  mag_eq_of_strict_bracket f (by omega) hh (by simpa using hlo) hhi

/-- If `4 * S` lies strictly between `midpoint4(h - 2)` and `midpoint4(h - 1)`,
then `mag f S = h - 1` exactly. -/
theorem mag_eq_pred_of_strict_bracket (f : Format) {S h : Nat} (hh2 : 2 ≤ h) (hh : h < f.inf)
    (hlo : midpoint4 f.n (h - 2) < 4 * S) (hhi : 4 * S < midpoint4 f.n (h - 1)) :
    mag f S = h - 1 := by
  have := mag_eq_of_strict_bracket f (h := h - 1) (by omega) (by omega)
    (by simpa [show h - 1 - 1 = h - 2 by omega] using hlo) hhi
  exact this

/-- Branchless ±1 ULP adjustment soundness:
Suppose `h` is a normal non-power-of-two candidate (`h > f.n`, `h + 1 < f.inf`,
so `spacing(h - 1) = spacing(h) = sp`) bracketing `mag f S` within ±1 ULP
(`midpoint4(h - 2) < 4 * S < midpoint4(h + 1)`), and let `rem : Int` be any
computed approximation to the exact residual `4 * (S - H²)` with error
`|rem - 4*(S - H²)| ≤ err` and `thr = 4 * H * sp`.
Then whenever `| |rem| - thr | > err + sp²`:
- `rem > thr  → mag f S = h + 1`
- `rem < -thr → mag f S = h - 1`
- `-thr < rem < thr → mag f S = h`. -/
theorem residual_selects_exact (f : Format) {S h : Nat} (hh2 : 2 ≤ h) (hh : h + 1 < f.inf)
    (hsp : spacing f.n (h - 1) = spacing f.n h)
    (hbr_lo : midpoint4 f.n (h - 2) < 4 * S) (hbr_hi : 4 * S < midpoint4 f.n (h + 1))
    (rem : Int) (err : Nat)
    (herr : Int.natAbs (rem - (↑(4 * S : Nat) - ↑(4 * value f.n h ^ 2 : Nat))) ≤ err)
    (hclear : err + spacing f.n h ^ 2 <
        Int.natAbs (↑(rem.natAbs) - ↑(4 * value f.n h * spacing f.n h : Nat))) :
    let thr : Int := ↑(4 * value f.n h * spacing f.n h : Nat)
    mag f S = if thr < rem then h + 1 else if rem < -thr then h - 1 else h := by
  dsimp only
  have hup := upper_offset f h
  have hlo := lower_offset f (by omega : 0 < h)
  rw [hsp] at hlo
  by_cases hgt : (↑(4 * value f.n h * spacing f.n h : Nat) : Int) < rem
  · simp only [hgt, ↓reduceIte]
    have hbig : midpoint4 f.n h < 4 * S := by omega
    exact mag_eq_succ_of_strict_bracket f hh hbig hbr_hi
  · simp only [hgt, ↓reduceIte]
    by_cases hlt : rem < -(↑(4 * value f.n h * spacing f.n h : Nat) : Int)
    · simp only [hlt, ↓reduceIte]
      have hsmall : 4 * S < midpoint4 f.n (h - 1) := by omega
      exact mag_eq_pred_of_strict_bracket f hh2 (by omega) hbr_lo hsmall
    · simp only [hlt, ↓reduceIte]
      have hmid_lo : midpoint4 f.n (h - 1) < 4 * S := by omega
      have hmid_hi : 4 * S < midpoint4 f.n h := by omega
      exact mag_eq_of_strict_bracket f (by omega) (by omega) hmid_lo hmid_hi

/-- Sterbenz precondition for `hypot`: when `0 < ay ≤ ax` and `h` approximates
`√(ax² + ay²)` with `ax² ≤ h² ≤ 2 * ax²`, Sterbenz's Lemma applies directly to
`ax²` and `h²`, making `ax2 - h2` exact in floating point! -/
theorem hypot_sterbenz_exact (f : Format) {ax2 h2 : Nat}
    (ha : ax2 < f.inf) (hh : h2 < f.inf)
    (hle : value f.n ax2 ≤ value f.n h2) (h2x : value f.n h2 ≤ 2 * value f.n ax2) :
    ∃ d < f.inf, value f.n d = value f.n h2 - value f.n ax2 := by
  obtain ⟨d, hd, hv⟩ := EFT.sterbenz f hh ha (by omega) h2x
  exact ⟨d, hd, by unfold distance at hv; omega⟩

/-! ### Widened Binary64 Correctly-Rounded `hypotf` (ISA-Independent) -/

/-- Exact grid-unit exponent shift from binary32 (`q = 149`) to binary64 (`q = 1074`): `925`. -/
def f32ToF64Shift : Nat := Format.binary64.q - Format.binary32.q

private theorem pow2_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem pow2_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem pow2_split {a b c : Nat} (h : a = b + c) : 2 ^ a = 2 ^ b * 2 ^ c := by
  subst h; exact Nat.pow_add 2 b c

/-- Any integer `V = M * 2^E` with `M < 2^53` and `E ≤ 2045` is an exact finite
binary64 grid value (`u < Format.binary64.inf`). -/
theorem exact_binary64 {M E : Nat} (hM : M < 2 ^ 53) (hE : E ≤ 2045) :
    ∃ u < Format.binary64.inf, value Format.binary64.n u = M * 2 ^ E := by
  by_cases h0 : M = 0
  · exact ⟨0, by decide, by simp [h0, value]⟩
  have hpos : 0 < M * 2 ^ E := Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pow_pos (by decide))
  let V := M * 2 ^ E
  let b := Nat.log2 V
  have hb_lo : 2 ^ b ≤ V := Nat.log2_self_le (Nat.ne_of_gt hpos)
  have hb_hi : V < 2 ^ (b + 1) := Nat.lt_log2_self
  have hV_lt : V < 2 ^ (53 + E) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by decide))
  have hb_lt : b < 53 + E := Nat.lt_of_not_ge fun hge =>
    Nat.not_lt_of_le (Nat.le_trans (pow2_le hge) hb_lo) hV_lt
  by_cases hsub : b < 52
  · have hVlt : V < 2 ^ 52 := Nat.lt_of_lt_of_le hb_hi (pow2_le (Nat.succ_le_of_lt hsub))
    refine ⟨V, Nat.lt_trans hVlt (by decide), ?_⟩
    simp [value, spacing, Format.binary64, Nat.div_eq_of_lt hVlt, Nat.mod_eq_of_lt hVlt, V]
  · have hsh_le : b - 52 ≤ E := by omega
    have hdvd : 2 ^ (b - 52) ∣ V :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hsh_le) (Nat.dvd_mul_left _ _)
    let k := V / 2 ^ (b - 52)
    have hk_eq : k * 2 ^ (b - 52) = V := Nat.div_mul_cancel hdvd
    have hpow_pos : 0 < 2 ^ (b - 52) := Nat.pow_pos (by decide)
    have hk_lo : 2 ^ 52 ≤ k := by
      have h52 : 52 + (b - 52) = b := by omega
      have hmul : 2 ^ 52 * 2 ^ (b - 52) = 2 ^ b := by rw [← Nat.pow_add, h52]
      rw [← hmul, ← hk_eq] at hb_lo
      exact Nat.le_of_mul_le_mul_right hb_lo hpow_pos
    have hk_hi : k < 2 ^ 53 := by
      have h53 : 53 + (b - 52) = b + 1 := by omega
      have hmul : 2 ^ 53 * 2 ^ (b - 52) = 2 ^ (b + 1) := by rw [← Nat.pow_add, h53]
      rw [← hmul, ← hk_eq] at hb_hi
      exact Nat.lt_of_mul_lt_mul_right hb_hi
    let e := b - 51
    let m := k - 2 ^ 52
    have hm_lt : m < 2 ^ 52 := Nat.sub_lt_left_of_lt_add hk_lo (by simpa [Nat.pow_succ, Nat.mul_two] using hk_hi)
    have he_lt : e + 1 ≤ 2047 := by omega
    have hu_lt : e * 2 ^ 52 + m < Format.binary64.inf := by
      change e * 2 ^ 52 + m < 2047 * 2 ^ 52
      have h1 : e * 2 ^ 52 + m < (e + 1) * 2 ^ 52 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hm_lt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ he_lt)
    refine ⟨e * 2 ^ 52 + m, hu_lt, ?_⟩
    have hdiv : (e * 2 ^ 52 + m) / 2 ^ 52 = e := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm_lt, Nat.add_zero]
    have hmod : (e * 2 ^ 52 + m) % 2 ^ 52 = m := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
    have he_ne : e ≠ 0 := by omega
    have hkm : 2 ^ 52 + m = k := Nat.add_sub_of_le hk_lo
    have he1 : e - 1 = b - 52 := by omega
    change ((if (e * 2 ^ 52 + m) / 2 ^ 52 = 0 then 0 else 2 ^ 52) + (e * 2 ^ 52 + m) % 2 ^ 52) *
        2 ^ ((e * 2 ^ 52 + m) / 2 ^ 52 - 1) = V
    rw [hdiv, hmod, ite_eq_right he_ne, hkm, he1]
    exact hk_eq

private theorem f32_value_decomp {a : Nat} (ha : a < Format.binary32.inf) :
    ∃ M E, M < 2 ^ 24 ∧ E ≤ 253 ∧ value Format.binary32.n a = M * 2 ^ E := by
  let M := (if a / 2 ^ 23 = 0 then 0 else 2 ^ 23) + a % 2 ^ 23
  let E := a / 2 ^ 23 - 1
  have ha_div : a / 2 ^ 23 < 255 := by
    change a < 255 * 2 ^ 23 at ha
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr ha
  have ha_mod : a % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt a (by decide)
  refine ⟨M, E, ?_, by omega, rfl⟩
  dsimp only [M]; split <;> omega

/-- Every finite binary32 magnitude widens EXACTLY to a finite binary64 magnitude. -/
theorem widen_f32_exact {a : Nat} (ha : a < Format.binary32.inf) :
    ∃ u < Format.binary64.inf,
      round .binary64 1 (value Format.binary32.n a * 2 ^ f32ToF64Shift) = u ∧
      value Format.binary64.n u = value Format.binary32.n a * 2 ^ f32ToF64Shift := by
  obtain ⟨M, E, hM, hE, hv⟩ := f32_value_decomp ha
  have hle : E + f32ToF64Shift ≤ 2045 := by
    have : f32ToF64Shift = 925 := rfl; omega
  obtain ⟨u, hu, hvu⟩ := exact_binary64 (Nat.lt_trans hM (by decide)) hle
  have hveq : value Format.binary32.n a * 2 ^ f32ToF64Shift = M * 2 ^ (E + f32ToF64Shift) := by
    rw [hv, Nat.mul_assoc, ← Nat.pow_add]
  refine ⟨u, hu, ?_, by rw [hvu, hveq]⟩
  rw [hveq, ← hvu]
  simpa using round_exact .binary64 (d := 1) (by decide) (Nat.le_of_lt hu)

/-- The square of any finite binary32 magnitude is EXACT in binary64 (`vmulpd` has 0 rounding error!). -/
theorem widen_f32_sq_exact {a : Nat} (ha : a < Format.binary32.inf) :
    ∃ p < Format.binary64.inf,
      round .binary64 (2 ^ Format.binary64.q) ((value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2) = p ∧
      value Format.binary64.n p * 2 ^ Format.binary64.q = (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 := by
  obtain ⟨M, E, hM, hE, hv⟩ := f32_value_decomp ha
  have hM2 : M ^ 2 < 2 ^ 53 := by
    have : M ^ 2 < (2 ^ 24) ^ 2 := by
      simpa [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt hM hM
    exact Nat.lt_trans this (by decide)
  obtain ⟨p, hp, hvp⟩ := exact_binary64 hM2 (show 2 * E + 776 ≤ 2045 by omega)
  have hexp : (E + f32ToF64Shift) * 2 = (2 * E + 776) + Format.binary64.q := by
    have h1 : f32ToF64Shift = 925 := rfl
    have h2 : Format.binary64.q = 1074 := rfl
    omega
  have hsq : (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 =
      (M ^ 2 * 2 ^ (2 * E + 776)) * 2 ^ Format.binary64.q := by
    rw [hv, Nat.mul_assoc M, ← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, hexp]
  refine ⟨p, hp, ?_, by rw [hvp, hsq]⟩
  rw [hsq, ← hvp, Nat.mul_comm (value Format.binary64.n p)]
  exact round_exact .binary64 (Nat.pow_pos (by decide)) (Nat.le_of_lt hp)

/-- Normal binary64 grid value relates to binary32 grid via an opaque `k`-binade shift (`k = 896`). -/
private theorem f64_shift_value_gen (k : Nat) {r : Nat} (hr : (k + 1) * 2 ^ 52 ≤ r) :
    value Format.binary64.n r = 2 ^ k * value Format.binary64.n (r - k * 2 ^ 52) := by
  have hr_ge : k * 2 ^ 52 ≤ r := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hr
  have hr' : r = (r - k * 2 ^ 52) + k * 2 ^ 52 := (Nat.sub_add_cancel hr_ge).symm
  have hd : r / 2 ^ 52 = (r - k * 2 ^ 52) / 2 ^ 52 + k := by
    conv => lhs; rw [hr', Nat.add_mul_div_right _ _ (by decide)]
  have hm : r % 2 ^ 52 = (r - k * 2 ^ 52) % 2 ^ 52 := by
    conv => lhs; rw [hr', Nat.add_mul_mod_self_right]
  have h2_ge : 2 ^ 52 ≤ r - k * 2 ^ 52 := by
    have hsum : 2 ^ 52 + k * 2 ^ 52 = (k + 1) * 2 ^ 52 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [← hsum] at hr
    exact Nat.le_sub_of_add_le hr
  have h2_pos : 1 ≤ (r - k * 2 ^ 52) / 2 ^ 52 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.one_mul]; exact h2_ge)
  have h2 : (r - k * 2 ^ 52) / 2 ^ 52 ≠ 0 := Nat.ne_of_gt h2_pos
  have h1 : r / 2 ^ 52 ≠ 0 := by rw [hd]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h2_pos (Nat.le_add_right _ _))
  have hexp : (r - k * 2 ^ 52) / 2 ^ 52 + k - 1 = k + ((r - k * 2 ^ 52) / 2 ^ 52 - 1) := by
    rw [Nat.add_comm ((r - k * 2 ^ 52) / 2 ^ 52) k, Nat.add_sub_assoc h2_pos]
  change ((if r / 2 ^ 52 = 0 then 0 else 2 ^ 52) + r % 2 ^ 52) * 2 ^ (r / 2 ^ 52 - 1) =
    2 ^ k * (((if (r - k * 2 ^ 52) / 2 ^ 52 = 0 then 0 else 2 ^ 52) +
      (r - k * 2 ^ 52) % 2 ^ 52) * 2 ^ ((r - k * 2 ^ 52) / 2 ^ 52 - 1))
  rw [ite_eq_right h1, ite_eq_right h2, hm, hd, hexp, Nat.pow_add, Nat.mul_left_comm]

private def expBiasDiff : Nat := f32ToF64Shift - 29 -- 896

private theorem narrow_lt_inf {r : Nat} (hhi : r < 0x47efffff00000000) :
    narrow (2 ^ 29) (r - 896 * 2 ^ 52) < Format.binary32.inf := by
  have hx_lt : r - 896 * 2 ^ 52 < 0x7f7ffff8 * 2 ^ 29 := by omega
  have hdiv : (r - 896 * 2 ^ 52) / 2 ^ 29 < 0x7f7ffff8 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr hx_lt
  unfold narrow; dsimp only
  split
  · exact Nat.lt_trans (Nat.add_lt_add_right hdiv 1) (by decide)
  · exact Nat.lt_trans hdiv (by decide)

private theorem above_scale {P : Nat} (hP : 0 < P) (a b i x : Nat) :
    Above a b i x ↔ Above (P * a) (P * b) i (P * x) := by
  unfold Above
  rw [← Nat.mul_add, Nat.mul_left_comm 2 P x]
  exact ⟨fun h => by
    rcases h with hlt | ⟨heq, hodd⟩
    · exact Or.inl ((Nat.mul_lt_mul_left hP).mpr hlt)
    · exact Or.inr ⟨congrArg (P * ·) heq, hodd⟩,
    fun h => by
    rcases h with hlt | ⟨heq, hodd⟩
    · exact Or.inl ((Nat.mul_lt_mul_left hP).mp hlt)
    · exact Or.inr ⟨Nat.eq_of_mul_eq_mul_left hP heq, hodd⟩⟩

private theorem scale_mid (P A B : Nat) :
    2 * (P * (2 ^ 29 * A + 2 ^ 28 * B)) = P * 2 ^ 29 * (A + (A + B)) := by
  have h3 : 2 * 2 ^ 28 = 2 ^ 29 := by decide
  rw [Nat.mul_left_comm 2 P, Nat.mul_add 2, ← Nat.mul_assoc 2 (2 ^ 28), h3,
    Nat.mul_left_comm 2 (2 ^ 29), Nat.two_mul A, Nat.mul_add (2 ^ 29),
    Nat.add_assoc, ← Nat.mul_add (2 ^ 29), ← Nat.mul_add (2 ^ 29), Nat.mul_assoc P]

/-- For a normal binary64 code `r ∈ [2^-126, 2^128)`, rounding `r` to binary32
agrees with `Grid.narrow (2^29) (r - 896 * 2^52)`. -/
private theorem round_f64_to_f32_eq_narrow {r : Nat}
    (hlo : 0x3810000000000000 ≤ r) (hhi : r < 0x47efffff00000000) :
    round .binary32 (2 ^ f32ToF64Shift) (value Format.binary64.n r) =
      narrow (2 ^ 29) (r - 896 * 2 ^ 52) := by
  let x := r - 896 * 2 ^ 52
  have hne := narrow_correct (n := Format.binary32.n) (d := 2 ^ 29) (by decide) (by decide) x
  have hn_lt : narrow (2 ^ 29) x < Format.binary32.inf := narrow_lt_inf hhi
  have hr_ge : (expBiasDiff + 1) * 2 ^ 52 ≤ r := hlo
  have hval : value Format.binary64.n r = 2 ^ expBiasDiff * value (2 ^ 29 * Format.binary32.n) x := by
    have h52 : Format.binary64.n = 2 ^ 29 * Format.binary32.n := by decide
    have := f64_shift_value_gen expBiasDiff hr_ge
    rwa [← h52]
  have ⟨_, hrc⟩ := round_correct .binary32 (d := 2 ^ f32ToF64Shift) (Nat.pow_pos (by decide)) (value Format.binary64.n r)
  have hpow925 : 2 ^ f32ToF64Shift = 2 ^ expBiasDiff * 2 ^ 29 := pow2_split (by decide)
  have hcut : ∀ i, i < Format.binary32.inf →
      (i < narrow (2 ^ 29) x ↔
        Above (2 ^ f32ToF64Shift * value Format.binary32.n i)
              (2 ^ f32ToF64Shift * value Format.binary32.n (i + 1)) i
          (value Format.binary64.n r)) := by
    intro i _
    rw [hne i, hval, hpow925, Nat.mul_assoc, Nat.mul_assoc]
    exact above_scale (Nat.pow_pos (by decide)) _ _ _ _
  rcases Nat.lt_trichotomy (round .binary32 (2 ^ f32ToF64Shift) (value Format.binary64.n r)) (narrow (2 ^ 29) x) with hlt | heq | hgt
  · exfalso
    have h1 := (hcut _ (Nat.lt_trans hlt hn_lt)).mp hlt
    have h2 := (hrc _ (Nat.lt_trans hlt hn_lt)).mpr h1
    exact Nat.lt_irrefl _ h2
  · exact heq
  · exfalso
    have h1 := (hrc _ hn_lt).mp hgt
    have h2 := (hcut _ hn_lt).mpr h1
    exact Nat.lt_irrefl _ h2

/-- Helper for modular halfway-guard arithmetic (kept free of large powers). -/
private theorem guard_bounds {r : Nat}
    (hlo : 0x3810000000000000 ≤ r) (hhi : r < 0x47efffff00000000)
    (hguard : 4 < (r - 0x0ffffffe) % 2 ^ 29) :
    let h := narrow (2 ^ 29) (r - 896 * 2 ^ 52)
    0x00800000 ≤ h ∧ h < 0x7f7ffff9 ∧
    896 * 2 ^ 52 + h * 2 ^ 29 - 2 ^ 28 < r - 2 ∧
    r + 2 < 896 * 2 ^ 52 + h * 2 ^ 29 + 2 ^ 28 := by
  dsimp only
  let x := r - 896 * 2 ^ 52
  have hmod_x : (r - 0x0ffffffe) % 2 ^ 29 = (x - 0x0ffffffe) % 2 ^ 29 := by
    have : r - 0x0ffffffe = (x - 0x0ffffffe) + (896 * 2 ^ 23) * 2 ^ 29 := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have hguard_x : 4 < (x - 0x0ffffffe) % 2 ^ 29 := by rwa [← hmod_x]
  have hrem_x : x % 2 ^ 29 < 0x0ffffffe ∨ 0x10000002 < x % 2 ^ 29 := by
    have hlt29 := Nat.mod_lt x (by decide : 0 < 2 ^ 29)
    by_cases h1 : x % 2 ^ 29 < 0x0ffffffe
    · exact Or.inl h1
    · by_cases h2 : 0x10000002 < x % 2 ^ 29
      · exact Or.inr h2
      · exfalso
        have hdiv := Nat.div_add_mod x (2 ^ 29)
        have hsub : x - 0x0ffffffe = 2 ^ 29 * (x / 2 ^ 29) + (x % 2 ^ 29 - 0x0ffffffe) := by omega
        have hmod : (x - 0x0ffffffe) % 2 ^ 29 = x % 2 ^ 29 - 0x0ffffffe := by
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
  change 0x00800000 ≤ narrow (2 ^ 29) x ∧ narrow (2 ^ 29) x < 0x7f7ffff9 ∧
    896 * 2 ^ 52 + narrow (2 ^ 29) x * 2 ^ 29 - 2 ^ 28 < r - 2 ∧
    r + 2 < 896 * 2 ^ 52 + narrow (2 ^ 29) x * 2 ^ 29 + 2 ^ 28
  unfold narrow; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega

private theorem midpoint_lo_val {h : Nat} (hh : 0x00800000 ≤ h) :
    2 * value Format.binary64.n (if h = 0x00800000 then 896 * 2 ^ 52 + (2 ^ 52 - 2 ^ 29)
        else 896 * 2 ^ 52 + h * 2 ^ 29 - 2 ^ 28) =
      2 ^ f32ToF64Shift * (value Format.binary32.n (h - 1) + value Format.binary32.n h) := by
  have hpow925 : 2 ^ f32ToF64Shift = 2 ^ expBiasDiff * 2 ^ 29 := pow2_split (by decide)
  by_cases hmin : h = 0x00800000
  · subst hmin
    simp only [↓reduceIte]
    have hd : (896 * 2 ^ 52 + (2 ^ 52 - 2 ^ 29)) / 2 ^ 52 = 896 := by decide
    have hm : (896 * 2 ^ 52 + (2 ^ 52 - 2 ^ 29)) % 2 ^ 52 = 2 ^ 52 - 2 ^ 29 := by decide
    have hv1 : value Format.binary32.n (0x00800000 - 1) = 0x007fffff := by decide
    have hv2 : value Format.binary32.n 0x00800000 = 0x00800000 := by decide
    rw [hv1, hv2]
    unfold value spacing
    have hn64 : Format.binary64.n = 2 ^ 52 := rfl
    rw [hn64, hd, hm]
    simp only [show (896 : Nat) ≠ 0 by decide, ↓reduceIte]
    have h925 : 2 ^ f32ToF64Shift = 2 ^ (expBiasDiff - 1) * 2 ^ 30 := pow2_split (by decide)
    have h895 : (896 : Nat) - 1 = expBiasDiff - 1 := rfl
    rw [h895, h925]
    have hc : 2 * (2 ^ 52 + (2 ^ 52 - 2 ^ 29)) = 2 ^ 30 * (0x007fffff + 0x00800000) := by decide
    rw [← Nat.mul_assoc, hc, Nat.mul_comm (2 ^ 30 * (0x007fffff + 0x00800000)), ← Nat.mul_assoc]
  · simp only [hmin, ↓reduceIte]
    have hge : (expBiasDiff + 1) * 2 ^ 52 ≤ 896 * 2 ^ 52 + h * 2 ^ 29 - 2 ^ 28 := by
      change 897 * 2 ^ 52 ≤ _; omega
    rw [f64_shift_value_gen expBiasDiff hge]
    have hmx : 896 * 2 ^ 52 + h * 2 ^ 29 - 2 ^ 28 - expBiasDiff * 2 ^ 52 = 2 ^ 29 * (h - 1) + 2 ^ 28 := by
      change 896 * 2 ^ 52 + h * 2 ^ 29 - 2 ^ 28 - 896 * 2 ^ 52 = _; omega
    rw [hmx]
    have href := refine_value Format.binary32.n (2 ^ 29) (2 ^ 29 * (h - 1) + 2 ^ 28)
    have hdiv : (2 ^ 29 * (h - 1) + 2 ^ 28) / 2 ^ 29 = h - 1 := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero]
    have hmod : (2 ^ 29 * (h - 1) + 2 ^ 28) % 2 ^ 29 = 2 ^ 28 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
    have h52 : Format.binary64.n = 2 ^ 29 * Format.binary32.n := by decide
    have hstep : value Format.binary32.n h = value Format.binary32.n (h - 1) + spacing Format.binary32.n (h - 1) := by
      have hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide) hh
      have := step Format.binary32.nt (h - 1)
      rwa [Nat.sub_add_cancel hh0] at this
    rw [h52, href, hdiv, hmod, hstep, hpow925]
    exact scale_mid (2 ^ expBiasDiff) (value Format.binary32.n (h - 1)) (spacing Format.binary32.n (h - 1))

private theorem midpoint_hi_val {h : Nat} (hh : 0x00800000 ≤ h) :
    2 * value Format.binary64.n (896 * 2 ^ 52 + h * 2 ^ 29 + 2 ^ 28) =
      2 ^ f32ToF64Shift * (value Format.binary32.n h + value Format.binary32.n (h + 1)) := by
  have hpow925 : 2 ^ f32ToF64Shift = 2 ^ expBiasDiff * 2 ^ 29 := pow2_split (by decide)
  have hge : (expBiasDiff + 1) * 2 ^ 52 ≤ 896 * 2 ^ 52 + h * 2 ^ 29 + 2 ^ 28 := by
    change 897 * 2 ^ 52 ≤ _; omega
  rw [f64_shift_value_gen expBiasDiff hge]
  have hmx : 896 * 2 ^ 52 + h * 2 ^ 29 + 2 ^ 28 - expBiasDiff * 2 ^ 52 = 2 ^ 29 * h + 2 ^ 28 := by
    change 896 * 2 ^ 52 + h * 2 ^ 29 + 2 ^ 28 - 896 * 2 ^ 52 = _; omega
  rw [hmx]
  have href := refine_value Format.binary32.n (2 ^ 29) (2 ^ 29 * h + 2 ^ 28)
  have hdiv : (2 ^ 29 * h + 2 ^ 28) / 2 ^ 29 = h := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero]
  have hmod : (2 ^ 29 * h + 2 ^ 28) % 2 ^ 29 = 2 ^ 28 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have h52 : Format.binary64.n = 2 ^ 29 * Format.binary32.n := by decide
  rw [h52, href, hdiv, hmod, step Format.binary32.nt h, hpow925]
  exact scale_mid (2 ^ expBiasDiff) (value Format.binary32.n h) (spacing Format.binary32.n h)

private theorem cancel_scale_lo {P A B : Nat} (h : P * A < 4 * (B * P)) : A < 4 * B := by
  rw [← Nat.mul_assoc 4 B P, Nat.mul_comm P A] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem cancel_scale_hi {P A B : Nat} (h : 4 * (B * P) < P * A) : 4 * B < A := by
  rw [← Nat.mul_assoc 4 B P, Nat.mul_comm P A] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem lower_gap_alg (R s : Nat) :
    4 * R ^ 2 + 12 * R * s + 9 * s ^ 2 = (2 * R + 3 * s) * (2 * R + 3 * s) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have h1 : s * R = R * s := Nat.mul_comm s R
  have h2 : R * (2 * R) = 2 * (R * R) := Nat.mul_left_comm R 2 R
  have h3 : R * (3 * s) = 3 * (R * s) := Nat.mul_left_comm R 3 s
  have h4 : s * (2 * R) = 2 * (R * s) := by rw [Nat.mul_left_comm, Nat.mul_comm s R]
  have h5 : s * (3 * s) = 3 * (s * s) := Nat.mul_left_comm s 3 s
  rw [h2, h3, h4, h5]; omega

private theorem upper_gap_alg (R s : Nat) :
    (R + (R + s)) ^ 2 + 12 * R * s + 15 * s ^ 2 = 4 * ((R + 2 * s) * (R + 2 * s)) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have h1 : s * R = R * s := Nat.mul_comm s R
  have h2 : R * (2 * s) = 2 * (R * s) := Nat.mul_left_comm R 2 s
  have h3 : s * (2 * s) = 2 * (s * s) := Nat.mul_left_comm s 2 s
  rw [h1, h2, h3]; omega

private theorem two_mul_sq (A : Nat) : (2 * A) ^ 2 = 4 * A ^ 2 := Nat.mul_pow 2 A 2

/-- **Widened Binary64 Correctly-Rounded `hypotf` Core Theorem (ISA-Independent)**:
If `s = RN_64(S32 * 2^(2*925) / 2^1074)` (`vmulpd` exact + `vfmadd231pd`) and
`r = √_64(s)` (`vsqrtpd`) satisfies the three cheap unsigned checks:
- `0x3810000000000000 ≤ r` (`r ≥ 2^-126`, no binary32 subnormal),
- `r < 0x47efffff00000000` (`r` safely below binary32 overflow),
- `4 < (r - 0x0ffffffe) % 2^29` (`r` is ≥ 3 binary64 ULPs from every binary32 halfway point),
then narrowing `r` to binary32 gives the EXACT IEEE-754 `Hypot.mag .binary32 S32`! -/
theorem widen_cr_f32_core {S32 s r : Nat}
    (hs : s = round .binary64 (2 ^ Format.binary64.q) (S32 * (2 ^ f32ToF64Shift) ^ 2))
    (hs_fin : s < Format.binary64.inf)
    (hr : r = root Format.binary64.n Format.binary64.q s Format.binary64.last)
    (hlo : 0x3810000000000000 ≤ r)
    (hhi : r < 0x47efffff00000000)
    (hguard : 4 < (r - 0x0ffffffe) % 2 ^ 29) :
    round .binary32 (2 ^ f32ToF64Shift) (value Format.binary64.n r) = mag .binary32 S32 := by
  rw [round_f64_to_f32_eq_narrow hlo hhi]
  let h := narrow (2 ^ 29) (r - 896 * 2 ^ 52)
  obtain ⟨hh_lo, hh_hi, hmLo_lt, hmHi_gt⟩ := guard_bounds hlo hhi hguard
  let mLo := if h = 0x00800000 then 896 * 2 ^ 52 + (2 ^ 52 - 2 ^ 29)
             else 896 * 2 ^ 52 + h * 2 ^ 29 - 2 ^ 28
  let mHi := 896 * 2 ^ 52 + h * 2 ^ 29 + 2 ^ 28
  have hmLo_lt' : mLo < r - 2 := by
    dsimp only [mLo]
    split
    · omega
    · exact hmLo_lt
  have hmLo_val : 2 * value Format.binary64.n mLo =
      2 ^ f32ToF64Shift * (value Format.binary32.n (h - 1) + value Format.binary32.n h) :=
    midpoint_lo_val hh_lo
  have hmHi_val : 2 * value Format.binary64.n mHi =
      2 ^ f32ToF64Shift * (value Format.binary32.n h + value Format.binary32.n (h + 1)) :=
    midpoint_hi_val hh_lo
  -- Step 3: Rounding bounds for `s` and `r = √_64(s)`
  have hs_le_last : s ≤ Format.binary64.last := Nat.le_sub_one_of_lt hs_fin
  have hroot := (root_correct Format.binary64.precision hs_le_last Format.binary64.one).2
  rw [← hr] at hroot
  have hr_pos : 2 ≤ r := Nat.le_trans (by decide) hlo
  have hr_lo_mid : midpoint4 Format.binary64.n (r - 1) < 4 * radicand Format.binary64.n Format.binary64.q s := by
    have h1 := (root_iff Format.binary64.precision).mp hroot (r - 1)
    have h2 := root_gap Format.binary64.precision Format.binary64.q s (r - 1)
    rcases h2 with ⟨hle, _⟩ | ⟨_, hmid⟩
    · exact absurd (h1.mp (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hr_pos) (by decide))) (Nat.not_lt_of_le hle)
    · exact hmid
  have hr_hi_mid : 4 * radicand Format.binary64.n Format.binary64.q s < midpoint4 Format.binary64.n r := by
    have h1 := (root_iff Format.binary64.precision).mp hroot r
    have h2 := root_gap Format.binary64.precision Format.binary64.q s r
    rcases h2 with ⟨_, hmid⟩ | ⟨hlt, _⟩
    · exact hmid
    · exact absurd (h1.mpr hlt) (Nat.lt_irrefl r)
  let S := S32 * (2 ^ f32ToF64Shift) ^ 2
  let Q := 2 ^ Format.binary64.q * value Format.binary64.n s
  let QS := 2 ^ Format.binary64.q * spacing Format.binary64.n s
  have herr_Q : 2 * distance Q S ≤ QS := by
    have hre := EFT.round_error .binary64 (d := 2 ^ Format.binary64.q) (Nat.pow_pos (by decide))
      S (by rw [← hs]; exact hs_fin)
    rw [← hs] at hre
    exact hre
  -- Step 4: `s` is normal, so `2^52 * spacing(s) ≤ value(s)`
  have hs_sp : 2 ^ 52 * spacing Format.binary64.n s ≤ value Format.binary64.n s := by
    by_cases hsn : s / 2 ^ 52 = 0
    · exfalso
      have hsv : value Format.binary64.n s < 2 ^ 52 := by
        simp [value, spacing, Format.binary64, hsn, Nat.mod_lt s (by decide : 0 < 2 ^ 52)]
      have hrv : 2 ^ (expBiasDiff - 1 + 52) ≤ value Format.binary64.n (r - 1) := by
        have hge : 0x380fffff_ffffffff ≤ r - 1 := Nat.le_sub_of_add_le hlo
        have hle : value Format.binary64.n 0x380fffff_ffffffff ≤ value Format.binary64.n (r - 1) := by
          rcases Nat.eq_or_lt_of_le hge with eq | lt
          · exact Nat.le_of_eq (congrArg _ eq)
          · exact Nat.le_of_lt (increasing Format.binary64.nt lt)
        have hval0 : 2 ^ (expBiasDiff - 1 + 52) ≤ value Format.binary64.n 0x380fffff_ffffffff := by
          have hd : (0x380fffff_ffffffff : Nat) / 2 ^ 52 = 896 := by decide
          have hm : (0x380fffff_ffffffff : Nat) % 2 ^ 52 = 2 ^ 52 - 1 := by decide
          unfold value spacing
          have hn64 : Format.binary64.n = 2 ^ 52 := rfl
          rw [hn64, hd, hm]
          simp only [show (896 : Nat) ≠ 0 by decide, ↓reduceIte]
          have h895 : (896 : Nat) - 1 = expBiasDiff - 1 := rfl
          rw [h895, Nat.pow_add, Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        exact Nat.le_trans hval0 hle
      have hmid_big : 2 ^ ((expBiasDiff - 1 + 52) + (expBiasDiff - 1 + 52)) ≤ midpoint4 Format.binary64.n (r - 1) := by
        unfold midpoint4
        have : 2 ^ (expBiasDiff - 1 + 52) ≤ value Format.binary64.n (r - 1) + value Format.binary64.n (r - 1 + 1) :=
          Nat.le_trans hrv (Nat.le_add_right _ _)
        have hsq := Nat.mul_le_mul this this
        rw [← Nat.pow_add, ← Nat.pow_two] at hsq
        exact hsq
      have hrad_small : 4 * radicand Format.binary64.n Format.binary64.q s < 2 ^ (2 + (52 + Format.binary64.q)) := by
        unfold radicand
        have h1 : value Format.binary64.n s * 2 ^ Format.binary64.q < 2 ^ 52 * 2 ^ Format.binary64.q :=
          Nat.mul_lt_mul_of_pos_right hsv (Nat.pow_pos (by decide))
        have h2 : 4 * (value Format.binary64.n s * 2 ^ Format.binary64.q) < 4 * (2 ^ 52 * 2 ^ Format.binary64.q) :=
          Nat.mul_lt_mul_of_pos_left h1 (by decide)
        have h4eq : 4 = 2 ^ 2 := rfl
        rw [h4eq, ← Nat.pow_add, ← Nat.pow_add] at h2
        exact h2
      exact Nat.not_lt_of_le (Nat.le_trans hmid_big (Nat.le_of_lt hr_lo_mid))
        (Nat.lt_trans hrad_small (pow2_lt (by decide)))
    · unfold value Format.binary64
      rw [ite_eq_right hsn]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  -- Step 5: `value(r - 2)^2 < S < value(r + 2)^2`!
  let R0 := value Format.binary64.n (r - 2)
  let R1 := value Format.binary64.n (r - 1)
  let R2 := value Format.binary64.n r
  let R3 := value Format.binary64.n (r + 1)
  let R4 := value Format.binary64.n (r + 2)
  let sp0 := spacing Format.binary64.n (r - 2)
  let sp1 := spacing Format.binary64.n (r - 1)
  let sp2 := spacing Format.binary64.n r
  let sp3 := spacing Format.binary64.n (r + 1)
  have hsp_mono : sp0 ≤ sp1 ∧ sp1 ≤ sp2 ∧ sp2 ≤ sp3 :=
    ⟨pow2_le (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_left (by decide) r)) 1),
     pow2_le (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le r 1)) 1),
     pow2_le (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.le_succ r)) 1)⟩
  have hsp_dbl : sp2 ≤ 2 * sp0 := by
    dsimp only [sp2, sp0, spacing, Format.binary64]
    have hdiv : r / 2 ^ 52 ≤ (r - 2) / 2 ^ 52 + 1 := by
      have : r ≤ (r - 2) + 2 ^ 52 := by omega
      have h1 := Nat.div_le_div_right (c := 2 ^ 52) this
      rwa [Nat.add_div_right _ (by decide)] at h1
    have hpos : 1 ≤ (r - 2) / 2 ^ 52 := by
      have : 2 ^ 52 ≤ r - 2 := by omega
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa using this)
    have h1 := pow2_le (Nat.sub_le_of_le_add hdiv)
    have hpow : 2 ^ ((r - 2) / 2 ^ 52) = 2 * 2 ^ ((r - 2) / 2 ^ 52 - 1) := by
      conv => lhs; rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
    rwa [hpow] at h1
  have hr21 : r - 2 + 1 = r - 1 := by omega
  have hr10 : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.lt_of_lt_of_le (by decide) hr_pos)
  have hR1 : R1 = R0 + sp0 := by simpa [R1, R0, sp0, hr21] using step Format.binary64.nt (r - 2)
  have hR2 : R2 = R1 + sp1 := by simpa [R2, R1, sp1, hr10] using step Format.binary64.nt (r - 1)
  have hR3 : R3 = R2 + sp2 := step Format.binary64.nt r
  have hR4 : R4 = R3 + sp3 := step Format.binary64.nt (r + 1)
  have hR3_le : R3 ≤ 2 * 2 ^ 52 * sp2 := by
    rw [hR3]
    dsimp only [R2, sp2, value, Format.binary64]
    rw [← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    have hm := Nat.mod_lt r (by decide : 0 < 2 ^ 52)
    split <;> omega
  have hQ_lo : midpoint4 Format.binary64.n (r - 1) < 4 * Q := by
    simpa [Q, radicand, Nat.mul_comm] using hr_lo_mid
  have hQ_hi : 4 * Q < midpoint4 Format.binary64.n r := by
    simpa [Q, radicand, Nat.mul_comm] using hr_hi_mid
  have hQ_lt_R3sq : Q < R3 ^ 2 := by
    have hmid_lt : midpoint4 Format.binary64.n r < 4 * R3 ^ 2 := by
      unfold midpoint4
      have : R2 + R3 < 2 * R3 := by
        rw [hR3]; have := spacing_pos Format.binary64.n r; omega
      have hsq := Nat.mul_lt_mul_of_lt_of_lt this this
      have h4 : 2 * R3 * (2 * R3) = 4 * R3 ^ 2 := by
        rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm R3 2, ← Nat.mul_assoc]
      simpa [Nat.pow_two, h4] using hsq
    exact Nat.lt_of_mul_lt_mul_left (a := 4) (Nat.lt_trans hQ_hi hmid_lt)
  have hQS_lt : QS < 2 * R3 * sp2 := by
    have h1 : 2 ^ 52 * QS < R3 ^ 2 := by
      dsimp only [QS]
      rw [Nat.mul_left_comm]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hs_sp) hQ_lt_R3sq
    have h2 : R3 ^ 2 ≤ 2 ^ 52 * (2 * R3 * sp2) := by
      rw [Nat.pow_two]
      have hmul := Nat.mul_le_mul_left R3 hR3_le
      have hrew : R3 * (2 * 2 ^ 52 * sp2) = 2 ^ 52 * (2 * R3 * sp2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm R3 (2 * 2 ^ 52), Nat.mul_comm 2 (2 ^ 52),
          Nat.mul_assoc (2 ^ 52), Nat.mul_assoc (2 ^ 52)]
      rwa [hrew] at hmul
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 h2)
  have h2QS : 2 * QS < 4 * R3 * sp2 := by
    have h := Nat.mul_lt_mul_of_pos_left hQS_lt (by decide : 0 < 2)
    have hrhs : 2 * (2 * R3 * sp2) = 4 * R3 * sp2 := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rwa [hrhs] at h
  have hR0_big : 2 ^ 51 * sp2 < R0 := by
    have hpos : 1 ≤ (r - 2) / 2 ^ 52 := by
      have : 2 ^ 52 ≤ r - 2 := by omega
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa using this)
    have hn0 : (r - 2) / 2 ^ 52 ≠ 0 := Nat.ne_of_gt hpos
    have hge : 2 ^ 52 * sp0 ≤ R0 := by
      dsimp only [R0, sp0, value, Format.binary64]
      rw [ite_eq_right hn0]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hsp0_pos : 0 < sp0 := spacing_pos Format.binary64.n (r - 2)
    by_cases hsame : sp2 = sp0
    · rw [hsame]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide) hsp0_pos) hge
    · have hdiv : (r - 2) / 2 ^ 52 < r / 2 ^ 52 := Nat.lt_of_not_ge fun hle => by
        have heq : r / 2 ^ 52 = (r - 2) / 2 ^ 52 :=
          Nat.le_antisymm hle (Nat.div_le_div_right (Nat.sub_le r 2))
        exact hsame (by dsimp only [sp2, sp0, spacing, Format.binary64]; rw [heq])
      have hmod : 2 ^ 52 - 2 ≤ (r - 2) % 2 ^ 52 := by
        have h1 := Nat.div_add_mod (r - 2) (2 ^ 52)
        have h2 := Nat.div_add_mod r (2 ^ 52)
        have h3 : (r - 2) / 2 ^ 52 + 1 ≤ r / 2 ^ 52 := hdiv
        have h4 : 2 ^ 52 * ((r - 2) / 2 ^ 52 + 1) ≤ 2 ^ 52 * (r / 2 ^ 52) :=
          Nat.mul_le_mul_left _ h3
        omega
      have hR0_eq : R0 = (2 ^ 52 + (r - 2) % 2 ^ 52) * sp0 := by
        dsimp only [R0, sp0, value, Format.binary64]; rw [ite_eq_right hn0]
      have h1 : 2 ^ 52 * sp0 < R0 := by
        rw [hR0_eq]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hsp0_pos
      have h2 : 2 ^ 51 * sp2 ≤ 2 ^ 52 * sp0 := by
        have := Nat.mul_le_mul_left (2 ^ 51) hsp_dbl
        rw [← Nat.mul_assoc, show 2 ^ 51 * 2 = 2 ^ 52 by decide] at this
        exact this
      exact Nat.lt_of_le_of_lt h2 h1
  have hS_gt_R0sq : R0 ^ 2 < S := by
    have hgap : 4 * R0 ^ 2 + 6 * R0 * sp2 ≤ midpoint4 Format.binary64.n (r - 1) := by
      unfold midpoint4
      rw [hr10]
      change 4 * R0 ^ 2 + 6 * R0 * sp2 ≤ (R1 + R2) ^ 2
      have hsum : 2 * R0 + 3 * sp0 ≤ R1 + R2 := by
        have := hsp_mono.1; rw [hR2, hR1]; omega
      have hsq := Nat.mul_le_mul hsum hsum
      have h6 : 6 * R0 * sp2 ≤ 12 * R0 * sp0 := by
        have h := Nat.mul_le_mul_left (6 * R0) hsp_dbl
        have hrhs : 6 * R0 * (2 * sp0) = 12 * R0 * sp0 := by
          rw [Nat.mul_left_comm (6 * R0) 2, ← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 6 = 12 by rfl]
        rwa [hrhs] at h
      rw [← lower_gap_alg R0 sp0, ← Nat.pow_two] at hsq
      exact Nat.le_trans (Nat.add_le_add_left h6 _) (Nat.le_trans (Nat.le_add_right _ _) hsq)
    have h4R3 : 4 * R3 * sp2 < 6 * R0 * sp2 := by
      have hR3_lt : 4 * R3 < 6 * R0 := by
        have h1 : R3 ≤ R0 + 3 * sp2 := by
          have := hsp_mono.1; have := hsp_mono.2.1; rw [hR3, hR2, hR1]; omega
        have h2 : 12 * sp2 < 2 * R0 := by
          have h12 : 12 * sp2 ≤ 2 ^ 51 * sp2 := Nat.mul_le_mul_right _ (by decide)
          have := Nat.lt_of_le_of_lt h12 hR0_big
          omega
        omega
      exact Nat.mul_lt_mul_of_pos_right hR3_lt (spacing_pos _ _)
    have h4diff : 4 * (Q - S) ≤ 2 * QS := by
      unfold distance at herr_Q
      have : 2 * (Q - S) ≤ QS := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) herr_Q
      have := Nat.mul_le_mul_left 2 this
      rwa [← Nat.mul_assoc] at this
    have hlt : 4 * R0 ^ 2 + 4 * (Q - S) < 4 * Q :=
      Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_of_le_of_lt h4diff (Nat.lt_trans h2QS h4R3)) _)
        (Nat.lt_of_le_of_lt hgap hQ_lo)
    have h4S : 4 * R0 ^ 2 < 4 * S := by
      by_cases hle : S ≤ Q
      · have hsub : 4 * Q = 4 * S + 4 * (Q - S) := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
        rw [hsub] at hlt; exact Nat.lt_of_add_lt_add_right hlt
      · exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
          (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hle) (by decide))
    exact Nat.lt_of_mul_lt_mul_left h4S
  have hS_lt_R4sq : S < R4 ^ 2 := by
    have hgap : midpoint4 Format.binary64.n r + 12 * R2 * sp2 + 15 * sp2 ^ 2 ≤ 4 * R4 ^ 2 := by
      unfold midpoint4
      change (R2 + R3) ^ 2 + 12 * R2 * sp2 + 15 * sp2 ^ 2 ≤ 4 * R4 ^ 2
      have hR4_ge : R2 + 2 * sp2 ≤ R4 := by
        have := hsp_mono.2.2; rw [hR4, hR3]; omega
      have hsq := Nat.mul_le_mul hR4_ge hR4_ge
      rw [hR3, upper_gap_alg R2 sp2, Nat.pow_two]
      exact Nat.mul_le_mul_left 4 hsq
    have h4R3 : 4 * R3 * sp2 < 12 * R2 * sp2 + 15 * sp2 ^ 2 := by
      have h1 : 4 * R3 * sp2 = 4 * R2 * sp2 + 4 * sp2 ^ 2 := by
        rw [hR3, Nat.mul_add, Nat.add_mul, Nat.pow_two, Nat.mul_assoc, Nat.mul_assoc]
      have hsp_pos : 0 < sp2 ^ 2 := Nat.pow_pos (spacing_pos _ _)
      have h4le : 4 * R2 * sp2 ≤ 12 * R2 * sp2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      rw [h1]
      exact Nat.add_lt_add_of_le_of_lt h4le (Nat.mul_lt_mul_of_pos_right (by decide) hsp_pos)
    have h4diff : 4 * (S - Q) ≤ 2 * QS := by
      unfold distance at herr_Q
      have : 2 * (S - Q) ≤ QS := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)) herr_Q
      have := Nat.mul_le_mul_left 2 this
      rwa [← Nat.mul_assoc] at this
    have h1 : 4 * Q + 4 * (S - Q) < midpoint4 Format.binary64.n r + (12 * R2 * sp2 + 15 * sp2 ^ 2) :=
      Nat.add_lt_add hQ_hi (Nat.lt_of_le_of_lt h4diff (Nat.lt_trans h2QS h4R3))
    have h4S : 4 * S < 4 * R4 ^ 2 := by
      have hle : 4 * S ≤ 4 * Q + 4 * (S - Q) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 4 (by omega)
      rw [← Nat.add_assoc] at h1
      exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le h1 hgap)
    exact Nat.lt_of_mul_lt_mul_left h4S
  -- Step 6: Chain `mLo < r - 2`, `r + 2 < mHi`, divide out `(2^925)^2`, and apply `mag_eq_of_strict_bracket`!
  have hvmLo : value Format.binary64.n mLo < R0 := increasing Format.binary64.nt hmLo_lt'
  have hvmHi : R4 < value Format.binary64.n mHi := increasing Format.binary64.nt hmHi_gt
  have hlo32 : midpoint4 Format.binary32.n (h - 1) < 4 * S32 := by
    have h1 : (2 * value Format.binary64.n mLo) ^ 2 < 4 * S := by
      have hsq : value Format.binary64.n mLo ^ 2 < R0 ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hvmLo hvmLo
      rw [two_mul_sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hsq hS_gt_R0sq) (by decide)
    rw [hmLo_val, Nat.mul_pow] at h1
    unfold midpoint4
    rw [Nat.sub_add_cancel (Nat.lt_of_lt_of_le (by decide) hh_lo)]
    exact cancel_scale_lo (P := (2 ^ f32ToF64Shift) ^ 2) h1
  have hhi32 : 4 * S32 < midpoint4 Format.binary32.n h := by
    have h1 : 4 * S < (2 * value Format.binary64.n mHi) ^ 2 := by
      have hsq : R4 ^ 2 < value Format.binary64.n mHi ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hvmHi hvmHi
      rw [two_mul_sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hS_lt_R4sq hsq) (by decide)
    rw [hmHi_val, Nat.mul_pow] at h1
    exact cancel_scale_hi (P := (2 ^ f32ToF64Shift) ^ 2) h1
  exact (mag_eq_of_strict_bracket .binary32 (Nat.lt_of_lt_of_le (by decide) hh_lo)
    (Nat.lt_trans hh_hi (by decide)) hlo32 hhi32).symm

/-! ### Exact Widened Binary64 Sterbenz Midpoint Comparison (`hypotf(x, y) < r`) -/

/-- Adjacent mantissas share a power of two even at a binade boundary.
The final pair includes the virtual finite point at the infinity code. -/
theorem f32_midpoint_parts {i : Nat} (hi : i < Format.binary32.inf) :
    ∃ M E, M < 2 ^ 24 ∧ E ≤ 253 ∧
      value Format.binary32.n i + value Format.binary32.n (i+1) = (2 * M + 1) * 2 ^ E := by
  let M := (if i / 2 ^ 23 = 0 then 0 else 2 ^ 23) + i % 2 ^ 23
  let E := i / 2 ^ 23 - 1
  have hdiv : i / 2 ^ 23 < 255 := by
    change i < 255 * 2 ^ 23 at hi
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have hmod : i % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt i (by decide)
  have hM : M < 2 ^ 24 := by dsimp only [M]; split <;> omega
  have hsum : value Format.binary32.n i + value Format.binary32.n (i+1) = (2 * M + 1) * 2 ^ E := by
    have hst : value Format.binary32.n (i+1) =
        value Format.binary32.n i + spacing Format.binary32.n i := by
      exact step Format.binary32.nt i
    have hv1 : value Format.binary32.n i = M * 2 ^ E := rfl
    have hsp1 : spacing Format.binary32.n i = 2 ^ E := rfl
    rw [hst, hv1, hsp1]
    rw [← Nat.add_assoc, ← Nat.add_mul, ← Nat.two_mul, ← Nat.succ_mul]
  exact ⟨M, E, hM, by dsimp [E]; omega, hsum⟩

/-- The square of every binary32 rounding midpoint fits in binary64,
including the overflow threshold. It needs at most 50 significand bits. -/
theorem midpoint_square {i : Nat} (hi : i < Format.binary32.inf) :
    ∃ m2 < Format.binary64.inf,
      4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
        midpoint4 Format.binary32.n i * (2 ^ f32ToF64Shift) ^ 2 := by
  obtain ⟨M, E, hM, hE', hsum⟩ := f32_midpoint_parts hi
  have hM2 : (2 * M + 1) ^ 2 < 2 ^ 53 := by
    have h1 : 2 * M + 1 < 2 ^ 25 := by omega
    have h2 : (2 * M + 1) ^ 2 < (2 ^ 25) ^ 2 := by
      simpa [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt h1 h1
    exact Nat.lt_trans h2 (by decide)
  have hE : 2 * E + 774 ≤ 2045 := by omega
  obtain ⟨m2, hm2, hvm2⟩ := exact_binary64 hM2 hE
  refine ⟨m2, hm2, ?_⟩
  have hmid : midpoint4 Format.binary32.n i = (2 * M + 1) ^ 2 * 2 ^ (2 * E) := by
    unfold midpoint4
    rw [hsum, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 2]
  have hexp : 2 + (2 * E + 774) + Format.binary64.q = 2 * E + f32ToF64Shift * 2 := by
    have h1 : f32ToF64Shift = 925 := rfl
    have h2 : Format.binary64.q = 1074 := rfl
    omega
  rw [hvm2, hmid, ← Nat.pow_mul]
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4, Nat.mul_assoc ((2 * M + 1) ^ 2), Nat.mul_left_comm (2 ^ 2) ((2 * M + 1) ^ 2),
    Nat.mul_assoc ((2 * M + 1) ^ 2), ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
    ← Nat.add_assoc, hexp]

/-- For any finite positive binary32 threshold `r` (`0 < r < Format.binary32.inf`),
the squared rounding midpoint `((value32(r - 1) + value32(r)) / 2)^2` is an EXACT
finite binary64 grid value (`m2 < Format.binary64.inf`, 50 mantissa bits ≤ 53). -/
theorem widen_f32_midpoint_sq_exact {r : Nat} (hr0 : 0 < r) (hr : r < Format.binary32.inf) :
    ∃ m2 < Format.binary64.inf,
      4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
        midpoint4 Format.binary32.n (r - 1) * (2 ^ f32ToF64Shift) ^ 2 := by
  exact midpoint_square (Nat.lt_trans (Nat.sub_lt hr0 (by decide)) hr)

/-- Whenever `a < r`, the widened binary64 square `pa` is strictly below the squared midpoint `m2`. -/
theorem f32_widen_pa_lt_m2 {a r pa m2 : Nat}
    (hr0 : 0 < r) (har : a < r)
    (hpa : value Format.binary64.n pa * 2 ^ Format.binary64.q = (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2)
    (hm2 : 4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
      midpoint4 Format.binary32.n (r - 1) * (2 ^ f32ToF64Shift) ^ 2) :
    value Format.binary64.n pa < value Format.binary64.n m2 := by
  have ha_le : value Format.binary32.n a ≤ value Format.binary32.n (r - 1) := by
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt har) with heq | hlt
    · exact Nat.le_of_eq (congrArg _ heq)
    · exact Nat.le_of_lt (increasing Format.binary32.nt hlt)
  have hstep : value Format.binary32.n (r - 1) < value Format.binary32.n r :=
    increasing Format.binary32.nt (Nat.sub_lt hr0 (by decide))
  have h2a : 2 * value Format.binary32.n a < value Format.binary32.n (r - 1) + value Format.binary32.n r := by
    omega
  have hsq : 4 * value Format.binary32.n a ^ 2 < midpoint4 Format.binary32.n (r - 1) := by
    unfold midpoint4
    rw [Nat.sub_add_cancel hr0]
    have := Nat.mul_lt_mul_of_lt_of_lt h2a h2a
    rw [← Nat.pow_two, ← Nat.pow_two, two_mul_sq] at this
    exact this
  have hmul : 4 * (value Format.binary64.n pa * 2 ^ Format.binary64.q) <
      4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) := by
    rw [hpa, hm2, Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hsq (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left hmul)

/-- **Exact Widened Binary64 Sterbenz Comparison Theorem (ISA-Independent)**:
For EVERY finite binary32 `(a, b, r)` with `0 < r < Format.binary32.inf` and
`b ≤ a < r`, let `pa, pb` be the exact binary64 squares of `a, b` (`vmulpd`),
`m2` be the exact binary64 squared midpoint `((r-1 + r)/2)^2`, and
`diff = round .binary64 1 (value64 m2 - value64 pa)` (`vsubpd` / `vfmsub231pd`).
Then:
- When `r` has even bits (`(r - 1) % 2 = 1`): `mag .binary32 (a² + b²) < r ↔ pb < diff`
- When `r` has odd bits (`(r - 1) % 2 = 0`): `mag .binary32 (a² + b²) < r ↔ pb ≤ diff`
Zero `sqrt`, zero division, zero rounding error across ALL `2^96` binary32 triples! -/
theorem f32_widen_sterbenz_lt_exact {a b r pa pb m2 : Nat}
    (hr0 : 0 < r) (hr : r < Format.binary32.inf)
    (hba : b ≤ a) (har : a < r)
    (hpa_fin : pa < Format.binary64.inf)
    (hm2_fin : m2 < Format.binary64.inf)
    (hpa : value Format.binary64.n pa * 2 ^ Format.binary64.q = (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2)
    (hpb : value Format.binary64.n pb * 2 ^ Format.binary64.q = (value Format.binary32.n b * 2 ^ f32ToF64Shift) ^ 2)
    (hm2 : 4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
      midpoint4 Format.binary32.n (r - 1) * (2 ^ f32ToF64Shift) ^ 2) :
    let diff := round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa)
    let S32 := value Format.binary32.n a ^ 2 + value Format.binary32.n b ^ 2
    ((r - 1) % 2 = 1 → (mag .binary32 S32 < r ↔ pb < diff)) ∧
    ((r - 1) % 2 = 0 → (mag .binary32 S32 < r ↔ pb ≤ diff)) := by
  dsimp only
  let diff := round .binary64 1 (value Format.binary64.n m2 - value Format.binary64.n pa)
  let S32 := value Format.binary32.n a ^ 2 + value Format.binary32.n b ^ 2
  have hpa_lt_m2 : value Format.binary64.n pa < value Format.binary64.n m2 :=
    f32_widen_pa_lt_m2 hr0 har hpa hm2
  have hsum_scale : 4 * ((value Format.binary64.n pa + value Format.binary64.n pb) * 2 ^ Format.binary64.q) =
      (4 * S32) * (2 ^ f32ToF64Shift) ^ 2 := by
    rw [Nat.add_mul, hpa, hpb, Nat.mul_pow, Nat.mul_pow, ← Nat.add_mul, ← Nat.mul_assoc]
  have hP_pos : 0 < (2 ^ f32ToF64Shift) ^ 2 := Nat.pow_pos (Nat.pow_pos (by decide))
  have hQ_pos : 0 < 2 ^ Format.binary64.q := Nat.pow_pos (by decide)
  have hlt_iff : 4 * S32 < midpoint4 Format.binary32.n (r - 1) ↔
      value Format.binary64.n pa + value Format.binary64.n pb < value Format.binary64.n m2 := by
    constructor
    · intro h
      have h1 := Nat.mul_lt_mul_of_pos_right h hP_pos
      rw [← hsum_scale, ← hm2] at h1
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left h1)
    · intro h
      have h1 : 4 * ((value Format.binary64.n pa + value Format.binary64.n pb) * 2 ^ Format.binary64.q) <
          4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h hQ_pos) (by decide)
      rw [hsum_scale, hm2] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
  have hle_iff : 4 * S32 ≤ midpoint4 Format.binary32.n (r - 1) ↔
      value Format.binary64.n pa + value Format.binary64.n pb ≤ value Format.binary64.n m2 := by
    constructor
    · intro h
      have h1 := Nat.mul_le_mul_right ((2 ^ f32ToF64Shift) ^ 2) h
      rw [← hsum_scale, ← hm2] at h1
      exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h1 (by decide)) hQ_pos
    · intro h
      have h1 : 4 * ((value Format.binary64.n pa + value Format.binary64.n pb) * 2 ^ Format.binary64.q) ≤
          4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (2 ^ Format.binary64.q) h)
      rw [hsum_scale, hm2] at h1
      exact Nat.le_of_mul_le_mul_right h1 hP_pos
  have hmag_iff : mag .binary32 S32 < r ↔ ¬ AboveSq Format.binary32.n S32 (r - 1) := by
    have ⟨_, hck⟩ := mag_correct .binary32 S32
    have hr1_lt : r - 1 < Format.binary32.inf := Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr
    have h1 := hck (r - 1) hr1_lt
    exact ⟨fun hlt hab => by have := h1.mpr hab; omega,
           fun hnab => by
             by_cases hgt : r - 1 < mag .binary32 S32
             · exact absurd (h1.mp hgt) hnab
             · omega⟩
  have hpb_le_pa : pb ≤ pa := by
    have hvb : value Format.binary32.n b ≤ value Format.binary32.n a := by
      rcases Nat.eq_or_lt_of_le hba with heq | hlt
      · exact Nat.le_of_eq (congrArg _ heq)
      · exact Nat.le_of_lt (increasing Format.binary32.nt hlt)
    have hvpb : value Format.binary64.n pb ≤ value Format.binary64.n pa := by
      have hsq : (value Format.binary32.n b * 2 ^ f32ToF64Shift) ^ 2 ≤
          (value Format.binary32.n a * 2 ^ f32ToF64Shift) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hvb) (Nat.mul_le_mul_right _ hvb)
      rw [← hpb, ← hpa] at hsq
      exact Nat.le_of_mul_le_mul_right hsq hQ_pos
    exact Nat.le_of_not_lt fun hgt =>
      Nat.not_lt_of_le hvpb (increasing Format.binary64.nt hgt)
  by_cases hst : value Format.binary64.n m2 ≤ 2 * value Format.binary64.n pa
  · -- Case 1 (Sterbenz): `m2 - pa` is EXACT in binary64!
    obtain ⟨d, hd, hvd⟩ := hypot_sterbenz_exact .binary64 hpa_fin hm2_fin (Nat.le_of_lt hpa_lt_m2) hst
    have hdiff_eq : diff = d := by
      dsimp only [diff]
      rw [← hvd]
      simpa using round_exact .binary64 (d := 1) (by decide) (Nat.le_of_lt hd)
    have hpb_lt_diff : pb < diff ↔ value Format.binary64.n pa + value Format.binary64.n pb < value Format.binary64.n m2 := by
      rw [hdiff_eq]
      constructor
      · intro hlt
        have := increasing Format.binary64.nt hlt
        rw [hvd] at this; omega
      · intro hlt
        exact Nat.lt_of_not_ge fun hge => by
          have hv : value Format.binary64.n d ≤ value Format.binary64.n pb := by
            rcases Nat.eq_or_lt_of_le hge with heq | hlt'
            · exact Nat.le_of_eq (congrArg _ heq)
            · exact Nat.le_of_lt (increasing Format.binary64.nt hlt')
          rw [hvd] at hv; omega
    have hpb_le_diff : pb ≤ diff ↔ value Format.binary64.n pa + value Format.binary64.n pb ≤ value Format.binary64.n m2 := by
      rw [hdiff_eq]
      constructor
      · intro hle
        have hv : value Format.binary64.n pb ≤ value Format.binary64.n d := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt'
          · exact Nat.le_of_eq (congrArg _ heq)
          · exact Nat.le_of_lt (increasing Format.binary64.nt hlt')
        rw [hvd] at hv; omega
      · intro hle
        exact Nat.le_of_not_lt fun hgt => by
          have := increasing Format.binary64.nt hgt
          rw [hvd] at this; omega
    constructor
    · intro hodd
      rw [hmag_iff, hpb_lt_diff, ← hlt_iff]
      unfold AboveSq; omega
    · intro heven
      rw [hmag_iff, hpb_le_diff, ← hle_iff]
      unfold AboveSq; omega
  · -- Case 2 (Far-inside): `2 * value64 pa < value64 m2` -> BOTH math and `pb < diff` are TRUE!
    have hfar : 2 * value Format.binary64.n pa < value Format.binary64.n m2 := Nat.lt_of_not_ge hst
    have hvb_le_va : value Format.binary64.n pb ≤ value Format.binary64.n pa := by
      rcases Nat.eq_or_lt_of_le hpb_le_pa with heq | hlt
      · exact Nat.le_of_eq (congrArg _ heq)
      · exact Nat.le_of_lt (increasing Format.binary64.nt hlt)
    have hmath_lt : 4 * S32 < midpoint4 Format.binary32.n (r - 1) :=
      hlt_iff.mpr (by omega)
    have hpa_lt_diff : pa < diff := by
      by_cases ha0 : a = 0
      · have hpa0 : pa = 0 := by
          have hv0 : value Format.binary64.n pa = 0 := by
            have : value Format.binary64.n pa * 2 ^ Format.binary64.q = 0 := by
              rw [hpa, ha0, show value Format.binary32.n 0 = 0 from rfl, Nat.zero_mul]
            exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt hQ_pos)
          rcases Nat.eq_zero_or_pos pa with h0 | hpos
          · exact h0
          · exfalso
            have := increasing Format.binary64.nt hpos
            have hz : value Format.binary64.n 0 = 0 := rfl
            omega
        have hm2_pos : 0 < m2 := by
          rcases Nat.eq_zero_or_pos m2 with hm0 | hpos
          · exfalso
            rw [hm0] at hpa_lt_m2
            have hz : value Format.binary64.n 0 = 0 := rfl
            omega
          · exact hpos
        have hdiff_m2 : diff = m2 := by
          dsimp only [diff]
          rw [hpa0, show value Format.binary64.n 0 = 0 from rfl, Nat.sub_zero]
          simpa using round_exact .binary64 (d := 1) (by decide) (Nat.le_of_lt hm2_fin)
        rw [hpa0, hdiff_m2]; exact hm2_pos
      · -- `a > 0`: `2^(2*Ea + 774)` divides both `value64 pa` and `value64 m2`, giving a ≥ 4 ULP gap!
        let Ma := (if a / 2 ^ 23 = 0 then 0 else 2 ^ 23) + a % 2 ^ 23
        let Ea := a / 2 ^ 23 - 1
        let Mr := (if (r - 1) / 2 ^ 23 = 0 then 0 else 2 ^ 23) + (r - 1) % 2 ^ 23
        let Er := (r - 1) / 2 ^ 23 - 1
        have hEa_le_Er : Ea ≤ Er :=
          Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.le_sub_one_of_lt har)) 1
        have hMa_lt : Ma < 2 ^ 24 := by
          have hmod := Nat.mod_lt a (by decide : 0 < 2 ^ 23)
          dsimp only [Ma]; split <;> omega
        have hMa_pos : 0 < Ma := by
          dsimp only [Ma]
          split
          · rename_i hd0
            have hdiv := Nat.div_add_mod a (2 ^ 23)
            rw [hd0, Nat.mul_zero, Nat.zero_add] at hdiv
            omega
          · omega
        have hva_eq : value Format.binary32.n a = Ma * 2 ^ Ea := rfl
        have hvpa_eq : value Format.binary64.n pa = Ma ^ 2 * 2 ^ (2 * Ea + 776) := by
          have hexp : (Ea + f32ToF64Shift) * 2 = (2 * Ea + 776) + Format.binary64.q := by
            have h1 : f32ToF64Shift = 925 := rfl
            have h2 : Format.binary64.q = 1074 := rfl
            omega
          have h1 : value Format.binary64.n pa * 2 ^ Format.binary64.q =
              (Ma ^ 2 * 2 ^ (2 * Ea + 776)) * 2 ^ Format.binary64.q := by
            rw [hpa, hva_eq, Nat.mul_assoc Ma, ← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul,
              Nat.mul_assoc, ← Nat.pow_add, hexp]
          exact Nat.eq_of_mul_eq_mul_right hQ_pos h1
        have hvm2_eq : value Format.binary64.n m2 = (2 * Mr + 1) ^ 2 * 2 ^ (2 * Er + 774) := by
          have hst : value Format.binary32.n r =
              value Format.binary32.n (r - 1) + spacing Format.binary32.n (r - 1) := by
            simpa [Nat.sub_add_cancel hr0] using step Format.binary32.nt (r - 1)
          have hsum : value Format.binary32.n (r - 1) + value Format.binary32.n r = (2 * Mr + 1) * 2 ^ Er := by
            have hv1 : value Format.binary32.n (r - 1) = Mr * 2 ^ Er := rfl
            have hsp1 : spacing Format.binary32.n (r - 1) = 2 ^ Er := rfl
            rw [hst, hv1, hsp1, ← Nat.add_assoc, ← Nat.add_mul, ← Nat.two_mul, ← Nat.succ_mul]
          have hmid : midpoint4 Format.binary32.n (r - 1) = (2 * Mr + 1) ^ 2 * 2 ^ (2 * Er) := by
            unfold midpoint4
            rw [Nat.sub_add_cancel hr0, hsum, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm Er 2]
          have hexp : 2 + (2 * Er + 774) + Format.binary64.q = 2 * Er + f32ToF64Shift * 2 := by
            have h1 : f32ToF64Shift = 925 := rfl
            have h2 : Format.binary64.q = 1074 := rfl
            omega
          have h1 : 4 * (value Format.binary64.n m2 * 2 ^ Format.binary64.q) =
              4 * (((2 * Mr + 1) ^ 2 * 2 ^ (2 * Er + 774)) * 2 ^ Format.binary64.q) := by
            rw [hm2, hmid, ← Nat.pow_mul]
            symm
            have h4 : (4 : Nat) = 2 ^ 2 := rfl
            rw [h4, Nat.mul_assoc ((2 * Mr + 1) ^ 2), Nat.mul_left_comm (2 ^ 2) ((2 * Mr + 1) ^ 2),
              Nat.mul_assoc ((2 * Mr + 1) ^ 2), ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
              ← Nat.add_assoc, hexp]
          exact Nat.eq_of_mul_eq_mul_right hQ_pos (Nat.eq_of_mul_eq_mul_left (by decide) h1)
        let G := 2 ^ (2 * Ea + 774)
        have hdvd_pa : G ∣ value Format.binary64.n pa := by
          rw [hvpa_eq]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 * Ea + 774 ≤ 2 * Ea + 776 by omega))
            (Nat.dvd_mul_left _ _)
        have hdvd_m2 : G ∣ value Format.binary64.n m2 := by
          rw [hvm2_eq]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 * Ea + 774 ≤ 2 * Er + 774 by omega))
            (Nat.dvd_mul_left _ _)
        have hdvd_gap : G ∣ value Format.binary64.n m2 - 2 * value Format.binary64.n pa :=
          Nat.dvd_sub hdvd_m2 (Nat.dvd_trans hdvd_pa (Nat.dvd_mul_left _ 2))
        have hgap_ge : G ≤ value Format.binary64.n m2 - 2 * value Format.binary64.n pa :=
          Nat.le_of_dvd (Nat.sub_pos_of_lt hfar) hdvd_gap
        have hpa_lt_G : value Format.binary64.n pa < 2 ^ 50 * G := by
          rw [hvpa_eq]
          have hMa2 : Ma ^ 2 < 2 ^ 48 := by
            simpa [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt hMa_lt hMa_lt
          have hpow : 2 ^ (2 * Ea + 776) = 2 ^ 2 * G := by
            dsimp only [G]; rw [← Nat.pow_add, Nat.add_comm 2]
          rw [hpow, ← Nat.mul_assoc, show (2 ^ 50 : Nat) = 2 ^ 48 * 2 ^ 2 by decide]
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hMa2 (by decide)) (Nat.pow_pos (by decide))
        have hpa_norm : 2 ^ 52 * spacing Format.binary64.n pa ≤ value Format.binary64.n pa := by
          have hpa_ge : 2 ^ 52 ≤ value Format.binary64.n pa := by
            rw [hvpa_eq]
            have h1 : 1 * 2 ^ 52 ≤ Ma ^ 2 * 2 ^ (2 * Ea + 776) :=
              Nat.mul_le_mul (Nat.pow_pos hMa_pos) (pow2_le (by omega))
            simpa using h1
          have hdiv_ne : pa / 2 ^ 52 ≠ 0 := by
            intro hd0
            have hlt : value Format.binary64.n pa < 2 ^ 52 := by
              simp [value, spacing, Format.binary64, hd0, Nat.mod_lt pa (by decide : 0 < 2 ^ 52)]
            omega
          unfold value Format.binary64
          rw [ite_eq_right hdiv_ne]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        have hsp_lt_G : spacing Format.binary64.n pa < G := by
          have h1 : 2 ^ 52 * spacing Format.binary64.n pa < 2 ^ 50 * G :=
            Nat.lt_of_le_of_lt hpa_norm hpa_lt_G
          have h2 : 2 ^ 50 * spacing Format.binary64.n pa < 2 ^ 50 * G :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) h1
          exact Nat.lt_of_mul_lt_mul_left h2
        have ⟨_, hrc⟩ := round_correct .binary64 (d := 1) (by decide)
          (value Format.binary64.n m2 - value Format.binary64.n pa)
        apply (hrc pa hpa_fin).mpr
        left
        have hst_pa := step Format.binary64.nt pa
        simp only [Nat.one_mul]
        omega
    have hpb_lt_diff : pb < diff := Nat.lt_of_le_of_lt hpb_le_pa hpa_lt_diff
    constructor
    · intro _
      rw [hmag_iff]
      refine ⟨fun _ => hpb_lt_diff, fun _ => ?_⟩
      unfold AboveSq; omega
    · intro _
      rw [hmag_iff]
      refine ⟨fun _ => Nat.le_of_lt hpb_lt_diff, fun _ => ?_⟩
      unfold AboveSq; omega

end AsIf.HypotExact
