import AsIf.MathCore.TanpiDiv
import AsIf.MathCore.LogfOdd

/-!
The quotient of `cauchy_pdff`: three words `q1 + q2 + q3` for `1/pi` over `d0 + d1 + d2`. The bounds
are for the products with the denominator, in units of `2^-24`, `2^-48` and `2^-72`.
-/

namespace AsIf.Cauchy
open MathCore Real32 Model EFT EFT.Lane Alg Tanpi Grid Fused

set_option exponentiation.threshold 500

/-- `1/pi` in three words. -/
def p0 : W := 0x3ea2f983#32
def p1 : W := 0x325c9c88#32
def p2 : W := 0x25294fe1#32

/-- The three quotient digits, as the C function computes them. -/
def digits (d0 d1 d2 : W) : W × W × W :=
  let q1 := fdiv p0 d0
  let e0 := fmaf (fneg q1) d0 p0
  let m1 := asif_df_2prod (fneg q1) d1
  let s1 := asif_df_2sum e0 p1
  let s2 := asif_df_2sum s1.hi m1.hi
  let r1_lo := fsub (fadd (fadd (fadd s1.lo s2.lo) m1.lo) p2) (fmul q1 d2)
  let q2 := fdiv s2.hi d0
  let r2 := fsub (fadd (fmaf (fneg q2) d0 s2.hi) r1_lo) (fmul q2 d1)
  (q1, q2, fdiv r2 d0)

variable {a b q d0 d1 d2 : W} {A B S T X e : Rat}

/-- The remainder of a division by a normal divisor with a normal quotient fits in a word. -/
theorem remainder_exact {A k : Nat} (fa : finite a) (fb : finite b) (fq : finite q)
    (ha : (val a).natAbs = A*2^k) (A24 : A < 2^24) (k1 : k ≤ 252)
    (near : 2^24*(val b*val q - val a*((2^149 : Nat) : Int)).natAbs ≤
      (val b).natAbs*((val q).natAbs + 2^23))
    (bn : 2^23 ≤ (val b).natAbs) (qn : 2^47 ≤ (val q).natAbs)
    (big : 2^197 ≤ (val b).natAbs*(val q).natAbs) :
    finite (fmaf (fneg q) b a) ∧ rv (fmaf (fneg q) b a) = rv a - rv b*rv q := by
  obtain ⟨B, j, hB, B24, Bn, _⟩ := mantissa fb
  obtain ⟨Q, i, hQ, Q24, Qn, _⟩ := mantissa fq
  have i23 : 23 ≤ i := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i ≤ 22 by omega)
    have := Nat.mul_le_mul (show Q ≤ 2^24-1 by omega) this
    omega
  have Q23 : 2^23 ≤ Q := by omega
  have B23 : 2^23 ≤ B := by
    rcases Bn with z | h
    · rw [z, Nat.pow_zero, Nat.mul_one] at hB; omega
    · exact h
  have p23 := Nat.pow_le_pow_right (show 0 < 2 by decide) i23
  have prod : (val b).natAbs*(val q).natAbs = B*Q*2^(i+j) := by rw [hB, hQ, Nat.pow_add]; grind
  -- The remainder is below `B` units.
  have small : (val b*val q - val a*((2^149 : Nat) : Int)).natAbs ≤ B*2^(i+j) := by
    have h : (val b).natAbs*((val q).natAbs + 2^23) ≤ B*2^j*(2^24*2^i) := by
      rw [hB, hQ]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_right (2^i) (show Q+1 ≤ 2^24 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have e : B*2^j*(2^24*2^i) = 2^24*(B*2^(i+j)) := by rw [Nat.pow_add]; grind
    rw [e] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans near h) (by decide)
  have lower : i + j ≥ 149 := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i+j ≤ 148 by omega)
    have := Nat.mul_le_mul (Nat.mul_le_mul (show B ≤ 2^24-1 by omega) (show Q ≤ 2^24-1 by omega)) this
    rw [prod] at big
    have : (2^24-1)*(2^24-1)*2^148 < 2^197 := by decide
    omega
  have num : (val a*((2^149 : Nat) : Int)).natAbs = A*2^(k+149) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, ha, Nat.pow_add, Nat.mul_assoc]
  have upper : i + j ≤ k + 149 := by
    apply Nat.le_of_not_lt
    intro lt
    have h1 : B*Q*2^(i+j) ≤ A*2^(k+149) + B*2^(i+j) := by
      rw [← prod, ← num, ← Int.natAbs_mul]; omega
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k+149 ≤ i+j by omega)
    have h3 := Nat.mul_le_mul (show A ≤ 2^24 by omega) h2
    have h4 := Nat.mul_le_mul_right (2^(i+j)) (Nat.mul_le_mul B23 Q23)
    have h5 := Nat.mul_le_mul_right (2^(i+j)) (show B ≤ 2^24 by omega)
    have pos : 0 < 2^(i+j) := Nat.pow_pos (by decide)
    generalize 2^(i+j) = U at *
    omega
  have dvd : ((2^(i+j) : Nat) : Int) ∣ val b*val q - val a*((2^149 : Nat) : Int) := by
    apply Int.dvd_sub
    · rw [← Int.dvd_natAbs, Int.natAbs_mul, prod]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)
    · rw [← Int.dvd_natAbs, num]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_trans (Nat.pow_dvd_pow 2 upper) (Nat.dvd_mul_left _ _))
  obtain ⟨R, hR⟩ := dvd
  have pos : 0 < 2^(i+j) := Nat.pow_pos (by decide)
  have R24 : R.natAbs ≤ 2^24 := by
    rw [hR, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm] at small
    have := Nat.le_of_mul_le_mul_right small pos
    omega
  have split : ((2^(i+j) : Nat) : Int) = ((2^(i+j-149) : Nat) : Int)*2^149 := by
    rw [show (2:Int)^149 = ((2^149 : Nat) : Int) by decide, ← Int.natCast_mul, ← Nat.pow_add,
      show i+j-149+149 = i+j by omega]
  have key : val (fneg q)*val b + val a*2^149 = (-(R*((2^(i+j-149) : Nat) : Int)))*2^149 := by
    rw [show val (fneg q) = -val q from neg_val q]
    rw [split, show ((2^149 : Nat) : Int) = 2^149 by decide] at hR
    grind
  have ex := fused_exact (finite_neg fq) fb fa key
    (fits_of R.natAbs (i+j-149) (by rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]) R24
      (by omega))
  refine ⟨ex.1, ?_⟩
  have v : val (fmaf (fneg q) b a) = -(R*((2^(i+j-149) : Nat) : Int)) := ex.2
  rw [← v] at key
  have c := congrArg (fun z : Int => (z:Rat)) key
  rw [show val (fneg q) = -val q from neg_val q] at c
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
    Rat.intCast_mul, Rat.intCast_neg, show ((2^149 : Int) : Rat) = 2^149 by decide +kernel] at c
  unfold rv
  grind

theorem p0_val : finite p0 ∧ (val p0).natAbs = 10680707*2^124 ∧ rv p0 = 10680707/2^25 := by
  unfold finite; decide +kernel
theorem p1_val : finite p1 ∧ rv p1 = 14457992/2^50 := by unfold finite; decide +kernel
theorem p2_val : finite p2 ∧ rv p2 = 11096033/2^76 := by unfold finite; decide +kernel

theorem val_of_rv (w : W) : (val w : Rat) = rv w*2^149 := by unfold rv; grind

theorem natAbs_ge {x : Int} {n : Nat} (h : (n:Rat) ≤ x) : n ≤ x.natAbs := by
  rw [← Rat.intCast_natCast, Rat.intCast_le_intCast] at h
  omega

/-- The first digit and its exact remainder. -/
theorem first_near (f0 : finite d0) (lo : 1/2^31 ≤ rv d0) (hi : rv d0 ≤ 2^68) :
    let q1 := fdiv p0 d0
    let e0 := fmaf (fneg q1) d0 p0
    finite q1 ∧ Within (rv d0*rv q1 - rv p0) (319/1000/2^24) ∧ finite e0 ∧
      rv e0 = rv p0 - rv d0*rv q1 ∧ 0 < rv q1 := by
  dsimp only
  obtain ⟨fp, ap, vp⟩ := p0_val
  have q := quot_near (X := 3184/10000) (Y := 2^68) fp f0 (by rw [vp]; constructor <;> decide +kernel)
    (by constructor <;> grind) (by decide +kernel) (.inl (by grind))
  have n := fdiv_near fp f0 (fun h => by
    unfold rv at lo; rw [h] at lo; exact absurd lo (by decide +kernel))
    (nat_of_rv (n := 0) (m := 31) (k := 100) (x := val p0) (y := val d0)
      (by change Within (rv p0) _; rw [vp]; constructor <;> decide +kernel) (.inl lo) (by decide))
  generalize fdiv p0 d0 = q1 at *
  have near : Within (rv d0*rv q1 - rv p0) (319/1000/2^24) := q.2.mono (by decide +kernel)
  have pos : (318/1000 : Rat) ≤ rv d0*rv q1 := by
    rw [vp] at near; unfold Within at near; grind
  have q0 : 1/2^70 ≤ rv q1 := by
    apply Rat.not_lt.mp
    intro lt
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) (show 0 ≤ rv d0 by grind)
    grind
  have b1 : (2:Nat)^118 ≤ (val d0).natAbs := natAbs_ge (by
    rw [val_of_rv, show ((2^118 : Nat) : Rat) = 1/2^31*2^149 by decide +kernel]
    exact Rat.mul_le_mul_of_nonneg_right lo (by decide +kernel))
  have b2 : (2:Nat)^79 ≤ (val q1).natAbs := natAbs_ge (by
    rw [val_of_rv, show ((2^79 : Nat) : Rat) = 1/2^70*2^149 by decide +kernel]
    exact Rat.mul_le_mul_of_nonneg_right q0 (by decide +kernel))
  have r := remainder_exact fp f0 q.1 ap (by decide) (by decide) n.2 (by omega) (by omega)
    (Nat.le_trans (by decide) (Nat.mul_le_mul b1 b2))
  exact ⟨q.1, near, r.1, r.2, by grind⟩

/-- The sum of the remainder's terms. `t` is `q1*d1` and `s` is `q1*d2`. -/
theorem rest_near {e0 mh ml w : W} {t s : Rat} (f1 : finite e0) (f2 : finite mh) (f3 : finite ml)
    (f4 : finite w) (h1 : Within (rv e0) (319/1000/2^24)) (h2 : Within (rv mh) (642/1000/2^24))
    (h3 : Within (rv ml) (643/1000/2^48)) (h4 : Within (rv w) (643/1000/2^48))
    (e1 : Within (rv mh + rv ml + t) (65/100/2^72)) (e2 : Within (rv w - s) (65/100/2^72)) :
    let s1 := asif_df_2sum e0 p1
    let s2 := asif_df_2sum s1.hi mh
    let r := fsub (fadd (fadd (fadd s1.lo s2.lo) ml) p2) w
    finite s2.hi ∧ finite r ∧ Within (rv s2.hi) (1177/1000/2^24) ∧ Within (rv r) (3041/1000/2^48) ∧
      Within (rv s2.hi + rv r - (rv e0 + rv p1 + rv p2 - t - s)) (11/2^72) := by
  dsimp only
  obtain ⟨g1, v1⟩ := p1_val
  obtain ⟨g2, v2⟩ := p2_val
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^20/2^72 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have a1 := two_near (S := 535/1000/2^24) f1 g1 (h1.mono (by decide +kernel))
    (by rw [v1]; constructor <;> decide +kernel) (by rw [v1]; unfold Within at *; constructor <;> grind)
  dsimp only at a1
  generalize asif_df_2sum e0 p1 = s1 at *
  obtain ⟨a1, a2, a3, a4⟩ := a1
  have b1 := two_near (S := 11771/10000/2^24) a1 f2
    (by rw [hu, v1] at *; unfold Within at *; constructor <;> grind) (h2.mono (by decide +kernel))
    (by rw [hu, v1] at *; unfold Within at *; constructor <;> grind)
  dsimp only at b1
  generalize asif_df_2sum s1.hi mh = s2 at *
  obtain ⟨b1, b2, b3, b4⟩ := b1
  obtain ⟨c1, c2⟩ := add_near (B := 1713/1000/2^48) a2 b2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fadd s1.lo s2.lo = r1 at *
  obtain ⟨d1, d2⟩ := add_near (B := 2357/1000/2^48) c1 f3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fadd r1 ml = r2 at *
  obtain ⟨d3, d4⟩ := add_near (B := 2399/1000/2^48) d1 g2
    (by rw [hu, v2] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fadd r2 p2 = r3 at *
  obtain ⟨d5, d6⟩ := sub_near (B := 30409/10000/2^48) d3 f4
    (by rw [hu, v2] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fsub r3 w = r4 at *
  rw [hu, v1, v2] at *
  unfold Within at *
  refine ⟨b1, d5, ?_, ?_, ?_⟩ <;> constructor <;> grind

theorem thin_two {l h : W} (s : 1000*2^24*(val l).natAbs ≤ 2001*(val h).natAbs) (y : Rat)
    (w : Within (y*rv h) B) : Within (y*rv l) (2001/1000*B/2^24) := by
  have k (n : Int) (x : W) : y*((n*val x : Int):Rat) = n*(2^149*(y*rv x)) := by
    rw [Rat.intCast_mul]; unfold rv; grind
  have := thin (p := 1000*val l) (r := 2001*val h) (by omega) y (B := 2001*(2^149*B)) (by
    rw [k, show ((2001 : Int) : Rat) = 2001 from rfl]
    unfold Within at *; constructor <;> grind)
  rw [k, show ((1000 : Int) : Rat) = 1000 from rfl] at this
  unfold Within at *; constructor <;> grind

/-- The three digits together, for any denominator that is almost normalized. -/
theorem digits_near (f0 : finite d0) (f1 : finite d1) (f2 : finite d2) (lo : 1/2^31 ≤ rv d0)
    (hi : rv d0 ≤ 2^68) (l1 : 1000*2^24*(val d1).natAbs ≤ 2001*(val d0).natAbs)
    (l2 : 2^24*(val d2).natAbs ≤ (val d1).natAbs) :
    let q := digits d0 d1 d2
    finite q.1 ∧ finite q.2.1 ∧ finite q.2.2 ∧ 0 < rv q.1 ∧
      Within (rv d0*rv q.1 - rv p0) (319/1000/2^24) ∧ Within (rv d0*rv q.2.1) (1178/1000/2^24) ∧
      Within (rv d0*rv q.2.2) (66/10/2^48) ∧
      Within ((rv q.1 + rv q.2.1 + rv q.2.2)*(rv d0 + rv d1 + rv d2) - (rv p0 + rv p1 + rv p2))
        (48/2^72) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^20/2^72 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have away : 1/2^40 ≤ rv d0 ∨ rv d0 ≤ -(1/2^40) := .inl (by grind)
  have wide : Within (rv d0) (2^68) := by constructor <;> grind
  obtain ⟨fp, -, vp⟩ := p0_val
  have first := first_near f0 lo hi
  dsimp only [digits, asif_df_2prod] at first ⊢
  generalize fdiv p0 d0 = q1 at *
  obtain ⟨g1, n1, h1, e1, pos⟩ := first
  generalize fmaf (fneg q1) d0 p0 = e0 at *
  have nq : rv (fneg q1) = -rv q1 := rv_neg q1
  have a0 : Within (rv q1*rv d0) (31832/100000) := by
    rw [vp] at n1; unfold Within at *; constructor <;> grind
  have a1 := thin_two l1 (rv q1) a0
  have a2 := thin_word l2 (rv q1) a1
  obtain ⟨g2, n2⟩ := mul_near (B := 6370/10000/2^24) (finite_neg g1) f1
    (by change Within (rv (fneg q1)*_) _; rw [nq]; unfold Within at *; constructor <;> grind)
    (by decide +kernel)
  change Within (rv (fmul (fneg q1) d1) - rv (fneg q1)*_) _ at n2
  rw [nq] at n2
  change finite (fmul (fneg q1) d1) at g2
  generalize fmul (fneg q1) d1 = mh at *
  have nm : rv (fneg mh) = -rv mh := rv_neg mh
  obtain ⟨g3, n3⟩ := fma_near (B := 6371/10000/2^48) (finite_neg g1) f1 (finite_neg g2)
    (by
      change Within (rv (fneg q1)*_ + rv (fneg mh)) _
      rw [nq, nm]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by decide +kernel)
  change Within (rv (fmaf (fneg q1) d1 (fneg mh)) - (rv (fneg q1)*_ + rv (fneg mh))) _ at n3
  rw [nq, nm] at n3
  change finite (fmaf (fneg q1) d1 (fneg mh)) at g3
  generalize fmaf (fneg q1) d1 (fneg mh) = ml at *
  obtain ⟨g4, n4⟩ := mul_near (B := 6370/10000/2^48) g1 f2
    (by unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fmul q1 d2 = w at *
  have rest := rest_near (t := rv q1*rv d1) (s := rv q1*rv d2) h1 g2 g3 g4
    (by rw [e1]; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  dsimp only at rest
  generalize asif_df_2sum e0 p1 = s1 at *
  generalize asif_df_2sum s1.hi mh = s2 at *
  generalize fsub (fadd (fadd (fadd s1.lo s2.lo) ml) p2) w = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := rest
  clear n2 n3 n4 g2 g3 g4
  -- The second digit.
  obtain ⟨g5, n5⟩ := quot_near r1 f0 r3 wide (by decide +kernel) away
  generalize fdiv s2.hi d0 = q2 at *
  have n5 : Within (rv d0*rv q2 - rv s2.hi) (11771/10000/2^48) := n5.mono (by decide +kernel)
  have b0 : Within (rv q2*rv d0) (11771/10000/2^24) := by unfold Within at *; constructor <;> grind
  have b1 := thin_two l1 (rv q2) b0
  have b2 := thin_word l2 (rv q2) b1
  have nq2 : rv (fneg q2) = -rv q2 := rv_neg q2
  obtain ⟨g6, n6⟩ := fma_near (B := 11771/10000/2^48) (finite_neg g5) f0 r1
    (by change Within (rv (fneg q2)*_ + _) _; rw [nq2]; unfold Within at *; constructor <;> grind)
    (by decide +kernel)
  change Within (rv (fmaf (fneg q2) d0 s2.hi) - (rv (fneg q2)*_ + _)) _ at n6
  rw [nq2] at n6
  change finite (fmaf (fneg q2) d0 s2.hi) at g6
  generalize fmaf (fneg q2) d0 s2.hi = x1 at *
  obtain ⟨g7, n7⟩ := add_near (B := 42182/10000/2^48) g6 r2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fadd x1 r = x2 at *
  obtain ⟨g8, n8⟩ := mul_near (B := 23554/10000/2^48) g5 f1
    (by unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fmul q2 d1 = x3 at *
  obtain ⟨g9, n9⟩ := sub_near (B := 65737/10000/2^48) g7 g8
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
  generalize fsub x2 x3 = x4 at *
  have c0 : Within (rv x4) (65738/10000/2^48) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  -- The third digit.
  obtain ⟨g10, n10⟩ := quot_near g9 f0 c0 wide (by decide +kernel) away
  generalize fdiv x4 d0 = q3 at *
  have n10 : Within (rv d0*rv q3 - rv x4) (658/100/2^72) := n10.mono (by decide +kernel)
  have c1 : Within (rv q3*rv d0) (65739/10000/2^48) := by unfold Within at *; constructor <;> grind
  have c2 := thin_two l1 (rv q3) c1
  have c3 := thin_word l2 (rv q3) c2
  refine ⟨g1, g5, g10, pos, n1, ?_, ?_, ?_⟩
  · unfold Within at *; constructor <;> grind
  · unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind

end AsIf.Cauchy
