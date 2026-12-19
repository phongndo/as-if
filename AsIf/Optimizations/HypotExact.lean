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

end AsIf.HypotExact
