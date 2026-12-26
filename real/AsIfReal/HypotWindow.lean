import AsIf.Optimizations.HypotMidpoint
import AsIfReal.Math64.Hypotf
import AsIfReal.Math64.Normal
import AsIfReal.Math64.RoundTest

/-!
Which exact sums round in binary64 to a value whose binary64 square root
is a given normal binary32 midpoint? Both roundings use the full grid.
We derive the local spacings from the encoding, including the change of
binade at the square of the midpoint. All codes below are magnitudes.
As in `HypotMidpoint.wide`, the extended grid interprets the infinity
code as the next power of two. A finite rounded sum has its usual value.
-/

namespace AsIfReal.HypotWindow

open AsIfReal.Math64 (point point_le point_lt)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- With the exponent field of the lower normal binary32 word equal to
`e+1`, the midpoint is an odd 25-bit integer times this scale. -/
noncomputable def scale (e : ℕ) : ℝ := 2^e / 2^150

/-- Five consecutive binary64 points at a common spacing, centered on an even code. -/
private structure Band (c : ℕ) (x u : ℝ) : Prop where
  lo : 2 ≤ c
  hi : c+1 < AsIf.Format.binary64.inf
  even : c % 2 = 0
  left2 : point .binary64 (c-2) = x - 2*u
  left : point .binary64 (c-1) = x - u
  here : point .binary64 c = x
  right : point .binary64 (c+1) = x + u
  right2 : point .binary64 (c+2) = x + 2*u

private theorem band {e m : ℕ} {x u : ℝ} (exp : e ≤ 2044) (lo : 2^52+2 ≤ m)
    (hi : m+2 ≤ 2^53) (even : m % 2 = 0)
    (unit : (2:ℝ)^e / 2^1074 = u) (center : (m:ℝ) * u = x) :
    Band (e * 2^52 + m) x u := by
  have val (i : ℕ) (a : 2^52 ≤ i) (b : i ≤ 2^53) :
      point .binary64 (e * 2^52 + i) = (i:ℝ) * u := by
    change (AsIf.Grid.value (2^52) (e * 2^52 + i) : ℝ) / 2^1074 = _
    rw [Math64.value_normal a b, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_assoc, unit]
  refine ⟨by omega, ?_, by omega, ?_, ?_, (val m (by omega) (by omega)).trans center, ?_, ?_⟩
  · rw [show AsIf.Format.binary64.inf = 2047 * 2^52 from rfl]
    omega
  · rw [show e * 2^52 + m - 2 = e * 2^52 + (m-2) by omega,
      val (m-2) (by omega) (by omega), Nat.cast_sub (show 2 ≤ m by omega), ← center]
    push_cast
    ring
  · rw [show e * 2^52 + m - 1 = e * 2^52 + (m-1) by omega,
      val (m-1) (by omega) (by omega), Nat.cast_sub (show 1 ≤ m by omega), ← center]
    push_cast
    ring
  · rw [Nat.add_assoc, val (m+1) (by omega) (by omega), ← center]
    push_cast
    ring
  · rw [Nat.add_assoc, val (m+2) (by omega) (by omega), ← center]
    push_cast
    ring

variable {c p r : ℕ} {x u v : ℝ}

/-- The central code owns both adjacent ties. -/
private theorem Band.one (g : Band c x u) (h : Math64.Nearest .binary64 v p) :
    p = c ↔ x - u/2 ≤ v ∧ v ≤ x + u/2 := by
  have size := g.lo
  have lo : Math64.cut .binary64 (c-1) = x - u/2 := by
    rw [Math64.cut_eq, show c-1+1 = c by omega, g.left, g.here]
    ring
  have hi : Math64.cut .binary64 c = x + u/2 := by
    rw [Math64.cut_eq, g.here, g.right]
    ring
  have eq : p = c ↔ Math64.Nearest .binary64 v c :=
    ⟨fun e => e ▸ h, h.unique⟩
  have odd : (c-1) % 2 = 1 := by have := g.even; omega
  rw [eq, Math64.RoundTest.nearest_iff (by omega) (Nat.lt_of_succ_lt g.hi), lo, hi]
  simp only [odd, g.even, Nat.zero_ne_one, and_false, or_false, and_true,
    ← le_iff_lt_or_eq, not_lt]

/-- With the two odd neighbors included, both outer ties belong to the exterior. -/
private theorem Band.three (g : Band c x u) (h : Math64.Nearest .binary64 v p) :
    c-2 < p ∧ p ≤ c+1 ↔ x - 3*u/2 < v ∧ v < x + 3*u/2 := by
  have size := g.lo
  have parity := g.even
  have lo : Math64.cut .binary64 (c-2) = x - 3*u/2 := by
    rw [Math64.cut_eq, show c-2+1 = c-1 by omega, g.left2, g.left]
    ring
  have hi : Math64.cut .binary64 (c+1) = x + 3*u/2 := by
    rw [Math64.cut_eq, g.right, g.right2]
    ring
  have room := g.hi
  rw [h.2 (c-2) (by omega), ← not_lt, h.2 (c+1) room, lo, hi]
  simp only [show (c-2) % 2 = 0 by omega, show (c+1) % 2 = 1 by omega,
    Nat.zero_ne_one, and_false, or_false, and_true, ← le_iff_lt_or_eq, not_le]

/-- The square-root cell, pulled back through the exact square root. -/
private theorem Band.root (g : Band c x u)
    (h : Math64.Nearest .binary64 (√(point .binary64 p)) r) :
    point .binary64 r = x ↔
      (x-u/2)^2 ≤ point .binary64 p ∧ point .binary64 p ≤ (x+u/2)^2 := by
  have mono : StrictMono (point .binary64) := fun _ _ lt => point_lt lt
  have eq : point .binary64 r = x ↔ r = c := by rw [← g.here, mono.injective.eq_iff]
  have a := Math64.point_nonneg (f := .binary64) (c-1)
  have b := Math64.point_nonneg (f := .binary64) c
  have d := Math64.point_nonneg (f := .binary64) (c+1)
  rw [g.left] at a
  rw [g.here] at b
  rw [g.right] at d
  rw [eq, g.one h, Real.le_sqrt (show 0 ≤ x-u/2 by linarith)
    (Math64.point_nonneg (f := .binary64) p), Real.sqrt_le_left (show 0 ≤ x+u/2 by linarith)]

/-- Locate a real interval between consecutive points at each end.
No assumption is needed about the spacing farther from the interval. -/
private theorem between {a b : ℝ} {i j : ℕ}
    (outL : point .binary64 i < a) (inL : a ≤ point .binary64 (i+1))
    (inR : point .binary64 j ≤ b) (outR : b < point .binary64 (j+1)) :
    a ≤ point .binary64 p ∧ point .binary64 p ≤ b ↔ i < p ∧ p ≤ j := by
  constructor
  · rintro ⟨l, r⟩
    exact ⟨lt_of_not_ge fun le => outL.not_ge (l.trans (point_le le)),
      le_of_not_gt fun lt => outR.not_ge ((point_le lt).trans r)⟩
  · rintro ⟨l, r⟩
    exact ⟨inL.trans (point_le l), (point_le r).trans inR⟩

/-- For normalized midpoint coefficient `k`, the two squared cuts
lie strictly between offsets 1/16 and 1/8 on either side. -/
private theorem gaps {k : ℕ} (lo : 2^24 < k) (hi : k < 2^25) {s : ℝ} (pos : 0 < s) :
    (k:ℝ)^2*s^2 - s^2/8 < (k*s - s/2^28/2)^2 ∧
    (k*s - s/2^28/2)^2 < (k:ℝ)^2*s^2 - s^2/16 ∧
    (k:ℝ)^2*s^2 + s^2/16 < (k*s + s/2^28/2)^2 ∧
    (k*s + s/2^28/2)^2 < (k:ℝ)^2*s^2 + s^2/8 := by
  have a : (2:ℝ)^24 + 1 ≤ k := by exact_mod_cast (show 2^24+1 ≤ k from lo)
  have b : (k:ℝ) + 1 ≤ 2^25 := by exact_mod_cast (show k+1 ≤ 2^25 from hi)
  have l := mul_le_mul_of_nonneg_right a (sq_nonneg s)
  have h := mul_le_mul_of_nonneg_right b (sq_nonneg s)
  have t : 0 < s^2 := by positivity
  norm_num at l h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [l, h, t]

/-- `S` is the exact sum in squared scale units. The first rounding is
of `S * scale e ^ 2`, the second of the square root of that rounded sum.
The condition on `e` covers all normal binary32 bins through the overflow
midpoint. In the lower square binade three sum codes reach the midpoint.
In the upper binade only the central sum code does. -/
theorem hit_iff {k e : ℕ} {S : ℝ} (lo : 2^24 < k) (hi : k < 2^25)
    (odd : k % 2 = 1) (exp : e ≤ 253)
    (sum : Math64.Nearest .binary64 (S * scale e ^ 2) p)
    (root : Math64.Nearest .binary64 (√(point .binary64 p)) r) :
    point .binary64 r = (k:ℝ) * scale e ↔
      if k^2 < 2^49 then |S - (k:ℝ)^2| < 3/32 else |S - (k:ℝ)^2| ≤ 1/16 := by
  have s : 0 < scale e := by unfold scale; positivity
  have s2 : 0 < scale e ^ 2 := by positivity
  have err : |S - (k:ℝ)^2| * scale e ^ 2 =
      |S * scale e ^ 2 - (k:ℝ)^2 * scale e ^ 2| := by
    rw [← sub_mul, abs_mul, abs_of_pos s2]
  have gr := band (e := e+896) (m := k*2^28) (x := k * scale e) (u := scale e / 2^28)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [scale, pow_add]; ring) (by push_cast; ring)
  rw [gr.root root]
  obtain ⟨a, b, d, t⟩ := gaps lo hi s
  split
  · rename_i low
    have k2 : 2^48 < k^2 := by
      rw [sq, show 48 = 24+24 by rfl, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt lo lo
    have g := band (e := 2*e+770) (m := k^2*16)
      (x := (k:ℝ)^2 * scale e ^ 2) (u := scale e ^ 2 / 16)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [scale, pow_add, Nat.mul_comm 2 e, pow_mul]; ring) (by push_cast; ring)
    let c := (2*e+770) * 2^52 + k^2*16
    have room : 2 ≤ c := g.lo
    refine (between (i := c-2) (j := c+1) ?_ ?_ ?_ ?_).trans ?_
    · rw [g.left2]
      linarith only [a]
    · rw [show c-2+1 = c-1 by omega, g.left]
      exact b.le
    · rw [g.right]
      exact d.le
    · rw [g.right2]
      linarith only [t]
    rw [g.three sum]
    refine Iff.trans ?_ (mul_lt_mul_iff_left₀ s2)
    rw [err, abs_lt]
    constructor <;> rintro ⟨l, h⟩ <;> constructor <;> linarith only [l, h]
  · rename_i high
    have k2 : k^2 < 2^50 := by
      rw [sq, show 50 = 25+25 by rfl, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hi hi
    have odd2 : k^2 % 2 = 1 := by rw [sq, Nat.mul_mod, odd]
    have g := band (e := 2*e+771) (m := k^2*8)
      (x := (k:ℝ)^2 * scale e ^ 2) (u := scale e ^ 2 / 8)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [scale, pow_add, Nat.mul_comm 2 e, pow_mul]; ring) (by push_cast; ring)
    let c := (2*e+771) * 2^52 + k^2*8
    have room : 2 ≤ c := g.lo
    refine (between (i := c-1) (j := c) ?_ ?_ ?_ ?_).trans ?_
    · rw [g.left]
      exact a
    · rw [show c-1+1 = c by omega, g.here]
      linarith only [b, s2]
    · rw [g.here]
      linarith only [d, s2]
    · rw [g.right]
      exact t
    rw [show c-1 < p ∧ p ≤ c ↔ p = c by omega, g.one sum]
    refine Iff.trans ?_ (mul_le_mul_iff_left₀ s2)
    rw [err, abs_le]
    constructor <;> rintro ⟨l, h⟩ <;> constructor <;> linarith only [l, h]

/-! ### Normal binary32 cuts and the integer implementation -/

/-- The exact sum `z` lies in the preimage of the midpoint above normal
code `i`. This version keeps `z` in its original real units. -/
def Window (i : ℕ) (z : ℝ) : Prop :=
  let k := 2 * (2^23 + i % 2^23) + 1
  let d := scale (i / 2^23 - 1)
  if k^2 < 2^49 then |z - cut i ^ 2| < 3/32 * d^2 else |z - cut i ^ 2| ≤ 1/16 * d^2

theorem cut_iff {i : ℕ} {z : ℝ} (lo : 2^23 ≤ i) (hi : i < 0x7f800000)
    (sum : Math64.Nearest .binary64 z p)
    (root : Math64.Nearest .binary64 (√(point .binary64 p)) r) :
    point .binary64 r = cut i ↔ Window i z := by
  let k := 2 * (2^23 + i % 2^23) + 1
  let e := i / 2^23 - 1
  let d := scale e
  have repr : cut i = (k:ℝ) * d := by
    have mid : AsIf.MathCore.mid i = k * 2^e := by
      rw [AsIf.MathCore.mid, AsIf.Grid.step (by decide), AsIf.EFT.Lane.value_fields lo,
        AsIf.Grid.spacing, AsIf.EFT.Lane.F_n]
      dsimp [k, e]
      ring
    change cut i = (k:ℝ) * (2^e / 2^150)
    rw [cut, mid, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
  have pos : 0 < d^2 := by unfold d scale; positivity
  have scaled : Math64.Nearest .binary64 (z / d^2 * scale e ^ 2) p := by
    change Math64.Nearest .binary64 (z / d^2 * d^2) p
    rwa [div_mul_cancel₀ _ pos.ne']
  have err : |z / d^2 - (k:ℝ)^2| * d^2 = |z - cut i ^ 2| := by
    calc
      _ = |(z / d^2 - (k:ℝ)^2) * d^2| := by rw [abs_mul, abs_of_pos pos]
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ pos.ne', repr, mul_pow]
  change point .binary64 r = cut i ↔
    if k^2 < 2^49 then |z - cut i ^ 2| < 3/32 * d^2 else |z - cut i ^ 2| ≤ 1/16 * d^2
  rw [← err, repr, hit_iff (k := k) (e := e) (by unfold k; omega) (by unfold k; omega)
    (by unfold k; omega) (by unfold e; omega) scaled root]
  split
  · exact (mul_lt_mul_iff_left₀ pos).symm
  · exact (mul_le_mul_iff_left₀ pos).symm

open AsIf.Grid AsIf.HypotExact AsIf.HypotMidpoint
open AsIf.Format (binary32 binary64)

private theorem wide_spec (z : ℕ) :
    ∃ p, Math64.Nearest .binary64 ((z:ℝ) / (2^1074)^2) p ∧
      Math64.Nearest .binary64 (√(point .binary64 p)) (wide .binary64 z) := by
  let p := AsIf.Grid.round binary64 (2^binary64.q) z
  refine ⟨p, ?_, ?_⟩
  · have h := Math64.nearest_round binary64 (Nat.two_pow_pos binary64.q) z
    rw [Nat.cast_pow, Nat.cast_ofNat, ← sq] at h
    exact h
  · have h := Math64.nearest_root binary64 (radicand binary64.n binary64.q p)
    have eq : ((radicand binary64.n binary64.q p : ℕ) : ℝ) / (2^binary64.q)^2 =
        point .binary64 p := by
      rw [radicand, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, point, sq,
        mul_div_mul_right _ _ (by positivity)]
    rw [eq] at h
    exact h

private theorem code_iff (r i : ℕ) :
    2 * value binary64.n r = AsIf.MathCore.mid i * 2^f32ToF64Shift ↔
      point .binary64 r = cut i := by
  rw [point, cut, div_eq_div_iff (by positivity) (by positivity),
    show f32ToF64Shift = 925 from rfl, show binary64.q = 1074 from rfl,
    show (2:ℝ)^150 = 2 * 2^149 from pow_succ' _ 149,
    show (2:ℝ)^1074 = 2^925 * 2^149 by rw [← pow_add],
    ← mul_assoc, ← mul_assoc, mul_left_inj' (by positivity),
    mul_comm (value binary64.n r : ℝ) 2]
  norm_cast

/-- The equality tested in `HypotMidpoint.narrow_adjusted`, now directly
on the exact sum `S` in squared binary32 subnormal units. No sum or root
rounding hypothesis remains. This requires a normal lower neighbor. -/
theorem wide_cut_iff {i : ℕ} (lo : 2^23 ≤ i) (hi : i < 0x7f800000) (S : ℕ) :
    let r := wide binary64 (S * (2^f32ToF64Shift)^2)
    2 * value binary64.n r = (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift ↔
      Window i ((S:ℝ) / (2^149)^2) := by
  let z := S * (2^f32ToF64Shift)^2
  obtain ⟨p, sum, root⟩ := wide_spec z
  have ratio : (z:ℝ) / (2^1074)^2 = (S:ℝ) / (2^149)^2 := by
    unfold z
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show f32ToF64Shift = 925 from rfl, show (2:ℝ)^1074 = 2^149 * 2^925 by rw [← pow_add],
      mul_pow, mul_div_mul_right _ _ (by positivity)]
  rw [ratio] at sum
  exact (code_iff (wide binary64 z) i).trans (cut_iff lo hi sum root)

end AsIfReal.HypotWindow
