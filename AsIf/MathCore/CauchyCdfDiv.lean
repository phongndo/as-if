import AsIf.MathCore.CauchyCdfMain
import AsIf.MathCore.CauchySum
import AsIf.MathCore.CauchyLast
import AsIf.MathCore.AtanpiRuns

/-! The three digits of `1/(π*d)`. They are those of `cauchy_pdff` for a denominator of one word. -/

namespace AsIf.CauchyCdf
open MathCore Real32 Model EFT EFT.Lane Alg Tanpi Grid Fused
open Cauchy (p0 p1 p2 p0_val p1_val p2_val first_near digits_order)
open Atanpi (invPi)

set_option exponentiation.threshold 700

variable {d : W}

theorem thirds_near (f0 : finite d) (lo : 1/2^31 ≤ rv d) (hi : rv d ≤ 2^68) :
    let q := thirds d
    finite q.1 ∧ finite q.2.1 ∧ finite q.2.2 ∧
      Within (rv d*rv q.1 - rv p0) (319/1000/2^24) ∧ Within (rv d*rv q.2.1) (1178/1000/2^24) ∧
      Within (rv d*rv q.2.2) (66/10/2^48) ∧
      Within ((rv q.1 + rv q.2.1 + rv q.2.2)*rv d - (rv p0 + rv p1 + rv p2)) (48/2^72) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^20/2^72 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have away : 1/2^40 ≤ rv d ∨ rv d ≤ -(1/2^40) := .inl (by grind)
  have wide : Within (rv d) (2^68) := by constructor <;> grind
  obtain ⟨g1', v1⟩ := p1_val
  obtain ⟨g2', v2⟩ := p2_val
  have first := first_near f0 lo hi
  dsimp only [thirds] at first ⊢
  generalize fdiv p0 d = q1 at *
  obtain ⟨g1, n1, h1, e1, -⟩ := first
  generalize fmaf (fneg q1) d p0 = e0 at *
  have r0 : Within (rv e0) (319/1000/2^24) := by rw [e1]; unfold Within at *; constructor <;> grind
  have a1 := two_near (S := 535/1000/2^24) h1 g1' (r0.mono (by decide +kernel))
    (by rw [v1]; constructor <;> decide +kernel) (by rw [v1]; unfold Within at *; constructor <;> grind)
  dsimp only at a1
  generalize asif_df_2sum e0 p1 = t at *
  obtain ⟨a1, a2, a3, a4⟩ := a1
  have b0 : Within (rv t.hi) (536/1000/2^24) := by
    rw [hu, v1] at *; unfold Within at *; constructor <;> grind
  -- The second digit.
  obtain ⟨g5, n5⟩ := quot_near a1 f0 b0 wide (by decide +kernel) away
  generalize fdiv t.hi d = q2 at *
  have n5 : Within (rv d*rv q2 - rv t.hi) (537/1000/2^48) := n5.mono (by decide +kernel)
  have nq2 : rv (fneg q2) = -rv q2 := rv_neg q2
  obtain ⟨g6, n6⟩ := fma_near (B := 537/1000/2^48) (finite_neg g5) f0 a1
    (by change Within (rv (fneg q2)*_ + _) _; rw [nq2]; unfold Within at *; constructor <;> grind)
    (by decide +kernel)
  change Within (rv (fmaf (fneg q2) d t.hi) - (rv (fneg q2)*_ + _)) _ at n6
  rw [nq2] at n6
  change finite (fmaf (fneg q2) d t.hi) at g6
  generalize fmaf (fneg q2) d t.hi = x1 at *
  obtain ⟨g7, n7⟩ := add_near (B := 1075/1000/2^48) g6 a2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fadd x1 t.lo = x2 at *
  obtain ⟨g8, n8⟩ := add_near (B := 112/100/2^48) g7 g2'
    (by rw [hu, v2] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fadd x2 p2 = x3 at *
  have c0 : Within (rv x3) (113/100/2^48) := by
    rw [hu, v2] at *; unfold Within at *; constructor <;> grind
  -- The third digit.
  obtain ⟨g10, n10⟩ := quot_near g8 f0 c0 wide (by decide +kernel) away
  generalize fdiv x3 d = q3 at *
  have n10 : Within (rv d*rv q3 - rv x3) (114/100/2^72) := n10.mono (by decide +kernel)
  refine ⟨g1, g5, g10, n1, ?_, ?_, ?_⟩
  · unfold Within at *; constructor <;> grind
  · unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind

/-- The sum of the digits as an integer. -/
structure Sum (d : W) (V : Nat) : Prop where
  f1 : finite (thirds d).1
  f2 : finite (thirds d).2.1
  f3 : finite (thirds d).2.2
  order : 32*((val (thirds d).2.1).natAbs + (val (thirds d).2.2).natAbs) ≤ (val (thirds d).1).natAbs
  ne : val (thirds d).1 ≠ 0
  top : (val (thirds d).1).natAbs ≤ 2^240
  sum : val (thirds d).1 + val (thirds d).2.1 + val (thirds d).2.2 = V
  pos : 0 < V
  third : 2^48*(val (thirds d).2.2).natAbs ≤ 21*V
  close : Within ((V:Rat)/2^149*rv d - (invPi:Rat)/2^200) (49/2^72)

theorem words_inv : Within (rv p0 + rv p1 + rv p2 - (invPi:Rat)/2^200) (1/2^76) := by
  rw [p0_val.2.2, p1_val.2, p2_val.2]; constructor <;> decide +kernel

theorem thirds_sum (f0 : finite d) (lo : 1/2^31 ≤ rv d) (hi : rv d ≤ 2^68) : ∃ V, Sum d V := by
  obtain ⟨g1, g2, g3, n1, n2, n3, n4⟩ := thirds_near f0 lo hi
  obtain ⟨o1, o2, o3, o4, o5⟩ := digits_order lo n1 n2 n3
  have w := words_inv
  generalize he : thirds d = q at *
  have pos : 0 < val q.1 + val q.2.1 + val q.2.2 := by
    have : (0:Rat) < ((val q.1 + val q.2.1 + val q.2.2 : Int) : Rat) := by
      rw [Rat.intCast_add, Rat.intCast_add]; unfold rv at o4; grind
    exact_mod_cast this
  obtain ⟨V, hV⟩ : ∃ V : Nat, (V:Int) = val q.1 + val q.2.1 + val q.2.2 := ⟨_, Int.toNat_of_nonneg (Int.le_of_lt pos)⟩
  have VR : (V:Rat)/2^149 = rv q.1 + rv q.2.1 + rv q.2.2 := by
    rw [← Rat.intCast_natCast, hV, Rat.intCast_add, Rat.intCast_add]; unfold rv; grind
  refine ⟨V, by rw [he]; exact g1, by rw [he]; exact g2, by rw [he]; exact g3, by rw [he]; exact o1, by rw [he]; exact o2,
    by rw [he]; exact o3, by rw [he]; exact hV.symm, by omega, ?_, ?_⟩
  · rw [he]
    rw [← VR] at o5
    have key : ((2^48*(val q.2.2).natAbs : Nat) : Rat) ≤ ((21*V : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, show ((2^48 : Nat) : Rat) = 2^48 by decide +kernel, show ((21 : Nat) : Rat) = 21 from rfl]
      unfold rv Within at o5
      rcases Cauchy.abs_cases (val q.2.2) with e | e <;> rw [e] <;> grind
    exact Rat.natCast_le_natCast.mp key
  · rw [VR]; unfold Within at *; constructor <;> grind

variable {V : Nat}

/-- One rounding of the sum. -/
theorem Sum.quot (h : Sum d V) : (quot d).toNat = round F 1 V ∧ round F 1 V ≤ 0x7f800000 := by
  have r := LogTools.rto_sum h.f1 h.f2 h.f3 h.order h.ne h.top
  dsimp only at r
  rw [h.sum, ite_eq_right (by omega), Nat.add_zero, Int.natAbs_natCast] at r
  exact ⟨r.2.1, r.2.2⟩

/-- The multiplication by `2^-64` is exact. -/
theorem mul_down {y : W} {k : Nat} (hy : y.toNat = k + 64*2^23) (k0 : 2^23 ≤ k) (fin : y.toNat < 0x7f800000) :
    (fmul y 0x1f800000#32).toNat = k := by
  have fy : finite y := by unfold finite; rw [F_sign, F_inf]; omega
  have c := val_code y
  rw [Nat.mod_eq_of_lt (by omega), hy, Cauchy.value_shift k0] at c
  have p := c.2.1 (by omega)
  have w : finite 0x1f800000#32 ∧ val 0x1f800000#32 = 2^85 := by unfold finite; decide +kernel
  have v : val y = ((value F.n k : Nat) : Int)*2^64 := by omega
  have r := mul_exact fy w.1 (y := ((value F.n k : Nat) : Int)) (by rw [w.2, v]; omega)
    ⟨k, by rw [F_inf]; omega, by rw [Int.natAbs_natCast]⟩
  change (EFT.Lane.mul y 0x1f800000#32).toNat = k
  generalize EFT.Lane.mul y 0x1f800000#32 = z at *
  have pos : 0 < value F.n k := by
    have := value_strict (show 0 < k by omega)
    omega
  have d := val_code z
  have lt : z.toNat < 2^31 := by
    apply Nat.lt_of_not_le
    intro le
    have := d.2.2 le
    omega
  have e : value F.n (z.toNat % 2^31) = value F.n k := by omega
  have := value_le.mp (Nat.le_of_eq e)
  have := value_le.mp (Nat.le_of_eq e.symm)
  omega

/-- The scaled quotient is one rounding of the scaled sum. -/
theorem Sum.down (h : Sum (fmul d 0x1f800000#32) V) (lo : 2^88 ≤ V) (hi : V ≤ 2^150) :
    (quotDown d).toNat = round F (2^64) V := by
  have r := round_between (T := V) (b := 66*2^23) (c := 130*2^23)
    (Nat.le_trans (by decide +kernel) lo) (Nat.le_trans hi (by decide +kernel)) (by decide)
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (show 64*2^23 ≤ round F 1 V by omega)
  rw [Nat.add_comm] at hK
  rw [Cauchy.round_shift hK (by omega) (by omega)]
  exact mul_down (by rw [h.quot.1, hK]) (by omega) (by rw [h.quot.1]; omega)

/-- The pair that the last step scales. -/
def lastPair (d : W) : DF :=
  ⟨(asif_df_2sum (thirds d).1 (thirds d).2.1).hi, fadd (asif_df_2sum (thirds d).1 (thirds d).2.1).lo (thirds d).2.2⟩

/-- The pair is normalized. -/
def Normal (d : W) : Prop := fadd (lastPair d).hi (lastPair d).lo = (lastPair d).hi

/-- The first word is a rounding of `V1`, and the pair is `V2`. -/
theorem Sum.pair (h : Sum d V) (small : V ≤ 2^123) : ∃ V1 V2 : Nat, finite (lastPair d).hi ∧ finite (lastPair d).lo ∧
    val (lastPair d).hi + val (lastPair d).lo = V2 ∧ (lastPair d).hi.toNat = round F 1 V1 ∧
    (fadd (lastPair d).hi (lastPair d).lo).toNat = round F 1 V2 ∧
    2^49*V1 ≤ 2^49*V + 42*V ∧ 2^49*V ≤ 2^49*V1 + 42*V ∧ 2^49*V2 ≤ 2^49*V + 3*V ∧ 2^49*V ≤ 2^49*V2 + 3*V := by
  obtain ⟨f1, f2, f3, order, ne, -, sum, pos, third, -⟩ := h
  unfold lastPair
  dsimp only
  generalize thirds d = q at *
  have b1 := Cauchy.within_one (w := q.1) (by omega)
  have b2 := Cauchy.within_one (w := q.2.1) (by omega)
  obtain ⟨g1, n1⟩ := Tanpi.add_near (B := 2) f1 f2 (by unfold Model.Within at *; constructor <;> grind)
    (by decide +kernel)
  have t : Real32.u*2 + Real32.tiny ≤ 1 := by decide +kernel
  have g2 := (Tanpi.sub_near (B := 4) g1 f1 (by unfold Model.Within at *; constructor <;> grind)
    (by decide +kernel)).1
  have p := pair_2sum f1 f2 g1 g2
  have hiEq : (asif_df_2sum q.1 q.2.1).hi = fadd q.1 q.2.1 := rfl
  have code := LogTools.sum_code f1 f2 (by omega)
  rw [← hiEq] at code
  have small := p.small
  have total := p.sum
  have fh := p.hi
  have fl := p.lo
  generalize asif_df_2sum q.1 q.2.1 = r at *
  have g3 := fadd_finite fl f3 (by omega)
  have er := rn_error (fadd_rn fl f3 g3)
  generalize fadd r.lo q.2.2 = l at *
  have code2 := LogTools.sum_code fh g3 (by omega)
  refine ⟨(val q.1 + val q.2.1).toNat, (val r.hi + val l).toNat, fh, g3, by omega, ?_, ?_,
    by omega, by omega, by omega, by omega⟩
  · rw [code.1, ite_eq_right (by omega), Nat.add_zero]; congr 1; omega
  · rw [code2.1, ite_eq_right (by omega), Nat.add_zero]; congr 1; omega

/-- The last step rounds the pair once. -/
theorem last_code {V2 : Nat} (n : Normal (fmul d 0x1f800000#32)) (f1 : finite (lastPair (fmul d 0x1f800000#32)).hi)
    (f2 : finite (lastPair (fmul d 0x1f800000#32)).lo)
    (sum : val (lastPair (fmul d 0x1f800000#32)).hi + val (lastPair (fmul d 0x1f800000#32)).lo = V2)
    (lo : 50*2^23 ≤ (lastPair (fmul d 0x1f800000#32)).hi.toNat) (hi : (lastPair (fmul d 0x1f800000#32)).hi.toNat < 253*2^23) :
    (quotLast d).toNat = round F (2^64) V2 := by
  change (asif_mc_scale_df_pow2 (lastPair (fmul d 0x1f800000#32)) (-64#32)).toNat = _
  unfold Normal at n
  generalize lastPair (fmul d 0x1f800000#32) = r at *
  have w := scale_spec (k := -64#32) (p := 0) (q := 64) f1 f2 n (by omega) (by omega) (by decide) (by decide) (by decide)
  rwa [sum, Int.natAbs_natCast, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt (by omega), Nat.zero_mul,
    Nat.zero_add] at w

end AsIf.CauchyCdf
