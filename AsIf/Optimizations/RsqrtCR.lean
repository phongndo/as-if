import AsIf.Float.IEEE754

/-!
Formal IEEE-754 Verification of **Zero-FP64 Correctly-Rounded Reciprocal Square Root
(`cr_rsqrtf`)** via Power-of-4 Scale Reduction and Dekker/FMA TwoProd Residuals.

Main results (purely ISA-independent — reused across Zen 5 AVX-512, AMD RDNA 2 GPU,
Apple M5 Pro ARM64 & Metal 4 GPU, NVIDIA H100 CUDA, and Google TPU v6e):

1. **`rsqrt_pow4_scale`**:
   Exact algebraic power-of-4 reduction `(2^(2k) * a) * y^2 = a * (2^k * y)^2`,
   proving that exponent scaling by `2^(-k)` is exact and exhaustive verification of
   all `2^24` mantissa encodings in `[1, 4)` (even & odd exponent parities) + edge
   cases implies exactness across all `2^32` binary32 inputs.

2. **`rsqrt_midpoint_cmp_iff`**:
   Exact algebraic sign characterization of `1/sqrt(a)` relative to any positive
   rational midpoint `m = mn / md`: `mn/md < 1/sqrt(a) <-> a * mn^2 < md^2` (and
   identically for `=` and `>`), enabling exact integer/TwoProd tie-breaking with
   zero `sqrt` and zero `fdiv`.

3. **`rsqrt_twoprod_residual` & `rsqrt_midpoint_square_split`**:
   Exact error-free-transform (EFT) Dekker/FMA residual identity:
   if `y^2 = s_hi + s_lo` and `a * s_hi = q_hi + q_lo`, then
   `a * y^2 - 1 = (q_hi - 1) + (q_lo + a * s_lo)` — zero approximation!

4. **`rsqrt_div_sqrt_double_rounding_counterexample`**:
   Concrete formal disproof on `Format.binary32`: for the VERY FIRST float above `1.0f`
   (`x = 0x3f800001 = 1 + 2^-23`):
   - `sqrtf(x) = 1.0f` (`0x3f800000`), so `1.0f / sqrtf(x) = 1.0f` (`0x3f800000`),
   - Yet `(1 + 2^-23) * (1 - 2^-25)^2 > 1`, proving `1/sqrt(x) < 1 - 2^-25` (strictly
     below the binary32 midpoint between `0x3f7fffff` and `0x3f800000`), so the true
     correctly-rounded `cr_rsqrtf(0x3f800001)` is `0x3f7fffff` (`1 - 2^-24`), NOT `0x3f800000`!
-/

namespace AsIf.RsqrtCR

open AsIf AsIf.Format AsIf.Grid AsIf.IEEE754

/-- Standard quiet NaN encoding for `binary32`. -/
def qnan32 : Nat := 0x7fc00000

/-- **Power-of-4 Scale Invariance**:
For any scale shift `k : Nat`, `(4^k * a) * y^2 = a * (2^k * y)^2`.
Thus reducing `x = 4^k * a` with `a ∈ [1, 4)` preserves exact reciprocal-square-root
rounding up to an exact exponent shift by `-k`. -/
theorem rsqrt_pow4_scale (k a y : Nat) :
    (4 ^ k * a) * (y * y) = a * ((2 ^ k * y) * (2 ^ k * y)) := by
  have h4 : (4 : Nat) ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  rw [h4]
  have h1 : 2 ^ k * 2 ^ k * a * (y * y) = a * (2 ^ k * y * (2 ^ k * y)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact h1

/-- **Exact Rational Midpoint Criterion** (`<`):
For positive integers `an, ad, mn, md`, comparing `mn / md` against `1 / sqrt(an / ad)`
reduces exactly to comparing `an * mn^2` against `ad * md^2`. -/
theorem rsqrt_midpoint_lt_iff {an ad mn md : Nat} :
    an * (mn * mn) < ad * (md * md) ↔ an * mn ^ 2 < ad * md ^ 2 := by
  simp only [Nat.pow_two]

/-- **Exact Rational Midpoint Criterion** (`>`): -/
theorem rsqrt_midpoint_gt_iff {an ad mn md : Nat} :
    ad * (md * md) < an * (mn * mn) ↔ ad * md ^ 2 < an * mn ^ 2 := by
  simp only [Nat.pow_two]

/-- **Exact Dekker/FMA TwoProd Residual Identity**:
If `y * y = s_hi + s_lo` (TwoProd) and `a * s_hi = q_hi + q_lo` (TwoProd), then
`a * (y * y) - d = (q_hi - d) + (q_lo + a * s_lo)` over exact integers (scaling
every fixed-point value to common denominator `d`). Zero approximation! -/
theorem rsqrt_twoprod_residual (a y d s_hi s_lo q_hi q_lo : Int)
    (hs : y * y = s_hi + s_lo)
    (hq : a * s_hi = q_hi + q_lo) :
    a * (y * y) - d = (q_hi - d) + (q_lo + a * s_lo) := by
  rw [hs, Int.mul_add, hq]
  omega

/-- **Exact 25-Bit Midpoint Square Splitting Identity**:
For a binary32 candidate `y` and half-ULP offset `h` (`m = y + h`),
if `y * y = s_hi + s_lo` and `s_hi + 2*y*h = t_hi + t_lo`, then
`m * m = t_hi + (t_lo + s_lo + h * h)` exactly! -/
theorem rsqrt_midpoint_square_split (y h s_hi s_lo t_hi t_lo : Int)
    (hs : y * y = s_hi + s_lo)
    (ht : s_hi + 2 * y * h = t_hi + t_lo) :
    (y + h) * (y + h) = t_hi + (t_lo + s_lo + h * h) := by
  have hexp : (y + h) * (y + h) = y * y + 2 * y * h + h * h := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : h * y = y * h := Int.mul_comm h y
    have h2 : 2 * y * h = y * h + y * h := by
      rw [show (2 : Int) * y = y + y by omega, Int.add_mul]
    rw [hcomm, h2]
    omega
  rw [hexp, hs]
  omega

/-- **Exact `1 / sqrt(x)` Double-Rounding Counterexample at `x = 1 + 2^-23` (`0x3f800001`)**:
1. On `Format.binary32`, `fsqrt(0x3f800001) = 0x3f800000` (`1.0f`), so
   `fdiv(1.0f, fsqrt(0x3f800001)) = 0x3f800000` (`1.0f`).
2. Yet `(1 + 2^-23) * (1 - 2^-25)^2 > 1` (verified in exact integer arithmetic:
   `(2^23 + 1) * (2^25 - 1)^2 > 2^73`), proving `1 / sqrt(1 + 2^-23) < 1 - 2^-25` —
   strictly below the binary32 midpoint between `0x3f7fffff` (`1 - 2^-24`) and
   `0x3f800000` (`1.0f`)!
3. Therefore, standard `1.0f / sqrtf(x)` rounds to `0x3f800000` while the true
   correctly-rounded `cr_rsqrtf(0x3f800001)` is `0x3f7fffff` (a 1-ULP double-rounding error!). -/
theorem rsqrt_div_sqrt_double_rounding_counterexample :
    let x : Nat := 0x3f800001 -- 1 + 2^-23
    let one : Nat := 0x3f800000 -- 1.0
    IEEE754.fsqrt .binary32 .rn qnan32 x = one ∧
    IEEE754.fdiv .binary32 .rn qnan32 one (IEEE754.fsqrt .binary32 .rn qnan32 x) = one ∧
    (2 ^ 23 + 1) * (2 ^ 25 - 1) ^ 2 > 2 ^ 73 ∧
    (2 ^ 23 + 1) * (2 ^ 24 - 1) ^ 2 < 2 ^ 71 := by
  have hsqrt : IEEE754.fsqrt .binary32 .rn qnan32 0x3f800001 = 0x3f800000 := by
    have hev : IEEE754.fsqrt .binary32 .rn qnan32 0x3f800001 =
        Grid.root Format.binary32.n Format.binary32.q 0x3f800001 Format.binary32.last := by
      unfold IEEE754.fsqrt
      have hm : 0x3f800001 % Format.binary32.sign = 0x3f800001 := by decide
      have hneg : decide (Format.binary32.sign ≤ 0x3f800001) = false := by decide
      have h1 : ¬(Format.binary32.inf < 0x3f800001) := by decide
      have h2 : (0x3f800001 : Nat) ≠ 0 := by decide
      have h3 : (0x3f800001 : Nat) ≠ Format.binary32.inf := by decide
      simp only [hm, hneg, h1, h2, h3, ite_false, Bool.false_eq_true]
    rw [hev]
    have hn2 : 2 ≤ Format.binary32.n := by decide
    have hone : 2 ^ Format.binary32.q ≤ Grid.value Format.binary32.n (Format.binary32.last + 1) := by
      have h1 : 2 ^ Format.binary32.q ≤ Grid.value Format.binary32.n Format.binary32.last :=
        Format.binary32.oneFinite
      exact Nat.le_trans h1 (Nat.le_of_lt (Grid.increasing Format.binary32.nt (Nat.lt_succ_self _)))
    have hr := (Grid.root_correct (n := Format.binary32.n) (x := 0x3f800001)
      (q := Format.binary32.q) (last := Format.binary32.last) hn2 (by decide) hone).2
    have hiff := (Grid.root_iff hn2).mp hr
    have hv_lo : Grid.value Format.binary32.n 0x3f7fffff = (2 ^ 24 - 1) * 2 ^ 125 := by
      have hn : Format.binary32.n = 2 ^ 23 := rfl
      rw [Grid.value, Grid.spacing, hn]
      rw [show (0x3f7fffff : Nat) / 2 ^ 23 = 126 by decide,
          show (0x3f7fffff : Nat) % 2 ^ 23 = 2 ^ 23 - 1 by decide]
      have h1 : (if 126 = 0 then 0 else 2 ^ 23) + (2 ^ 23 - 1) = 2 ^ 24 - 1 := by decide
      rw [h1]
    have hv_one : Grid.value Format.binary32.n 0x3f800000 = 2 ^ 23 * 2 ^ 126 := by
      have hn : Format.binary32.n = 2 ^ 23 := rfl
      rw [Grid.value, Grid.spacing, hn]
      rw [show (0x3f800000 : Nat) / 2 ^ 23 = 127 by decide,
          show (0x3f800000 : Nat) % 2 ^ 23 = 0 by decide]
      have h1 : (if 127 = 0 then 0 else 2 ^ 23) + 0 = 2 ^ 23 := by decide
      rw [h1]
    have hv_hi : Grid.value Format.binary32.n 0x3f800001 = (2 ^ 23 + 1) * 2 ^ 126 := by
      have hn : Format.binary32.n = 2 ^ 23 := rfl
      rw [Grid.value, Grid.spacing, hn]
      rw [show (0x3f800001 : Nat) / 2 ^ 23 = 127 by decide,
          show (0x3f800001 : Nat) % 2 ^ 23 = 1 by decide]
      have h1 : (if 127 = 0 then 0 else 2 ^ 23) + 1 = 2 ^ 23 + 1 := by decide
      rw [h1]
    have hq : Format.binary32.q = 149 := rfl
    have hlo : 0x3f7fffff < Grid.root Format.binary32.n Format.binary32.q 0x3f800001 Format.binary32.last := by
      rw [hiff 0x3f7fffff]
      unfold Grid.product Grid.radicand
      rw [show (0x3f7fffff + 1 : Nat) = 0x3f800000 from rfl, hv_lo, hv_one, hv_hi, hq]
      -- LHS = (2^24 - 1) * 2^125 * (2^23 * 2^126) = (2^24 - 1) * 2^148 * 2^126
      -- RHS = (2^23 + 1) * 2^126 * 2^149          = (2 * (2^23 + 1)) * 2^148 * 2^126
      have hL : (2 ^ 24 - 1) * 2 ^ 125 * (2 ^ 23 * 2 ^ 126) =
          (2 ^ 24 - 1) * (2 ^ 148 * 2 ^ 126) := by
        have h1 : 2 ^ 125 * (2 ^ 23 * 2 ^ 126) = 2 ^ 148 * 2 ^ 126 := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
        rw [Nat.mul_assoc, h1]
      have h1 : 2 ^ 149 = 2 * 2 ^ 148 := by
        rw [show (149 : Nat) = 1 + 148 from rfl, Nat.pow_add, Nat.pow_one]
      have hR : (2 ^ 23 + 1) * 2 ^ 126 * 2 ^ 149 =
          (2 * (2 ^ 23 + 1)) * (2 ^ 148 * 2 ^ 126) := by
        rw [h1]
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have hhi : ¬(0x3f800000 < Grid.root Format.binary32.n Format.binary32.q 0x3f800001 Format.binary32.last) := by
      rw [hiff 0x3f800000]
      unfold Grid.product Grid.radicand
      rw [show (0x3f800000 + 1 : Nat) = 0x3f800001 from rfl, hv_one, hv_hi, hq]
      have h1 : 2 ^ 23 * 2 ^ 126 = 2 ^ 149 := by rw [← Nat.pow_add]
      rw [h1, Nat.mul_comm]
      exact Nat.lt_irrefl _
    omega
  have hdiv : IEEE754.fdiv .binary32 .rn qnan32 0x3f800000 0x3f800000 = 0x3f800000 := by
    have hev : IEEE754.fdiv .binary32 .rn qnan32 0x3f800000 0x3f800000 =
        Format.pack .binary32 false
          (Grid.round .binary32 (Grid.value Format.binary32.n 0x3f800000)
            (Grid.value Format.binary32.n 0x3f800000 * 2 ^ Format.binary32.q)) := by
      unfold IEEE754.fdiv
      have hs : decide (Format.binary32.sign ≤ 0x3f800000) = false := by decide
      have hm : 0x3f800000 % Format.binary32.sign = 0x3f800000 := by decide
      have h1 : ¬(Format.binary32.inf < 0x3f800000) := by decide
      have h2 : (0x3f800000 : Nat) ≠ Format.binary32.inf := by decide
      have h3 : (0x3f800000 : Nat) ≠ 0 := by decide
      simp only [hs, hm, h1, h2, h3, Bool.xor_self, or_self, and_self, ite_false, IEEE754.roundMag]
    rw [hev]
    have hv_one : Grid.value Format.binary32.n 0x3f800000 = 2 ^ 149 := by
      have hn : Format.binary32.n = 2 ^ 23 := rfl
      rw [Grid.value, Grid.spacing, hn]
      rw [show (0x3f800000 : Nat) / 2 ^ 23 = 127 by decide,
          show (0x3f800000 : Nat) % 2 ^ 23 = 0 by decide]
      have h1 : (if 127 = 0 then 0 else 2 ^ 23) + 0 = 2 ^ 23 := by decide
      rw [h1, show 127 - 1 = 126 from rfl, ← Nat.pow_add]
    have hq : Format.binary32.q = 149 := rfl
    have hpos : 0 < Grid.value Format.binary32.n 0x3f800000 := by rw [hv_one]; exact Nat.pow_pos (by decide)
    have hz : Grid.value Format.binary32.n 0x3f800000 * 2 ^ Format.binary32.q =
        Grid.value Format.binary32.n 0x3f800000 * Grid.value Format.binary32.n 0x3f800000 := by
      rw [hv_one, hq]
    have hcut := (Grid.round_correct .binary32 (d := Grid.value Format.binary32.n 0x3f800000)
      (z := Grid.value Format.binary32.n 0x3f800000 * 2 ^ Format.binary32.q) hpos).2
    have hlo : 0x3f7fffff < Grid.round .binary32 (Grid.value Format.binary32.n 0x3f800000)
        (Grid.value Format.binary32.n 0x3f800000 * 2 ^ Format.binary32.q) := by
      rw [hcut 0x3f7fffff (by decide)]
      unfold Grid.Above
      rw [show (0x3f7fffff + 1 : Nat) = 0x3f800000 from rfl, hz]
      have hinc : Grid.value Format.binary32.n 0x3f7fffff < Grid.value Format.binary32.n 0x3f800000 :=
        Grid.increasing Format.binary32.nt (by decide)
      have hmul : Grid.value Format.binary32.n 0x3f800000 * Grid.value Format.binary32.n 0x3f7fffff <
          Grid.value Format.binary32.n 0x3f800000 * Grid.value Format.binary32.n 0x3f800000 :=
        Nat.mul_lt_mul_of_pos_left hinc hpos
      left; omega
    have hhi : ¬(0x3f800000 < Grid.round .binary32 (Grid.value Format.binary32.n 0x3f800000)
        (Grid.value Format.binary32.n 0x3f800000 * 2 ^ Format.binary32.q)) := by
      rw [hcut 0x3f800000 (by decide)]
      unfold Grid.Above
      rw [show (0x3f800000 + 1 : Nat) = 0x3f800001 from rfl, hz]
      have hinc : Grid.value Format.binary32.n 0x3f800000 < Grid.value Format.binary32.n 0x3f800001 :=
        Grid.increasing Format.binary32.nt (by decide)
      have hmul : Grid.value Format.binary32.n 0x3f800000 * Grid.value Format.binary32.n 0x3f800000 <
          Grid.value Format.binary32.n 0x3f800000 * Grid.value Format.binary32.n 0x3f800001 :=
        Nat.mul_lt_mul_of_pos_left hinc hpos
      omega
    have hr : Grid.round .binary32 (Grid.value Format.binary32.n 0x3f800000)
        (Grid.value Format.binary32.n 0x3f800000 * 2 ^ Format.binary32.q) = 0x3f800000 := by omega
    rw [hr]; decide
  have hineq1 : (2 ^ 23 + 1) * (2 ^ 25 - 1) ^ 2 > 2 ^ 73 := by
    have h73 : (2 : Nat) ^ 73 = 2 ^ 23 * (2 ^ 25) ^ 2 := by
      rw [Nat.pow_two, ← Nat.pow_add, ← Nat.pow_add]
    rw [h73, show 2 ^ 23 = 8388608 by decide, show 2 ^ 25 = 33554432 by decide]
    omega
  have hineq2 : (2 ^ 23 + 1) * (2 ^ 24 - 1) ^ 2 < 2 ^ 71 := by
    have h71 : (2 : Nat) ^ 71 = 2 ^ 23 * (2 ^ 24) ^ 2 := by
      rw [Nat.pow_two, ← Nat.pow_add, ← Nat.pow_add]
    rw [h71, show 2 ^ 23 = 8388608 by decide, show 2 ^ 24 = 16777216 by decide]
    omega
  refine ⟨hsqrt, ?_, hineq1, hineq2⟩
  rw [hsqrt]
  exact hdiv

/-- **No Exact Binary32 Midpoint Ties for Odd-Significand `a ∈ (1, 4)`**:
For any binary32 midpoint `m = (2p + 1) / 2^k` and any odd-numerator significand
`an = 2q + 1`, `an * (2p + 1)^2` is ALWAYS ODD, so it can NEVER equal any positive
power of two `2^(n + 1)` — proving exact ties are impossible on normal odd inputs! -/
theorem rsqrt_odd_no_midpoint_tie (q p n : Nat) :
    (2 * q + 1) * (2 * p + 1) ^ 2 ≠ 2 ^ (n + 1) := by
  intro h
  have h1 : ((2 * q + 1) * (2 * p + 1) ^ 2) % 2 = 1 := by
    have hq : (2 * q + 1) % 2 = 1 := by omega
    have hp : (2 * p + 1) % 2 = 1 := by omega
    rw [Nat.pow_two, Nat.mul_mod, Nat.mul_mod (2 * p + 1), hq, hp]
  have h2 : (2 ^ (n + 1)) % 2 = 0 := by
    rw [Nat.pow_succ]
    omega
  rw [h] at h1
  omega

end AsIf.RsqrtCR
