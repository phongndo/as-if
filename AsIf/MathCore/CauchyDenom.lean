import AsIf.MathCore.CauchyCore

/-! The denominator of `cauchy_pdff`: `1 + a^2` in three words, or the square of `2^-48*a`. -/

namespace AsIf.Cauchy
open MathCore Real32 Model EFT EFT.Lane Alg Tanpi Grid Fused

set_option exponentiation.threshold 700

variable {a b : W}

/-- `TwoProd` loses at most half of the least subnormal. -/
theorem prod_near (fa : finite a) (fb : finite b) (hp : finite (fmul a b)) :
    let r := asif_df_2prod a b
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi + rv r.lo - rv a*rv b) (1/2^149) := by
  have r := product_result fa fb hp
  refine ⟨r.high, r.low, ?_⟩
  have c := r.closest
  unfold Product.Closest at c
  change Within (rv (EFT.Lane.mul a b) + rv (prodError a b) - _) _
  generalize EFT.Lane.mul a b = p at *
  generalize prodError a b = e at *
  rw [show Product.scale F = 2^149 by decide] at c
  have cast {a b : Int} (h : a ≤ b) : (a:Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  have k : (((2^149 : Nat) : Int) : Rat) = 2^149 := by decide +kernel
  have c1 := cast (show val a*val b - ((2^149 : Nat) : Int)*(val p + val e) ≤ ((2^149 : Nat) : Int) by omega)
  have c2 := cast (show -((2^149 : Nat) : Int) ≤ val a*val b - ((2^149 : Nat) : Int)*(val p + val e) by omega)
  rw [Rat.intCast_neg] at c2
  rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, k] at c1 c2
  unfold rv
  constructor <;> grind

theorem abs_cases (x : Int) : ((x.natAbs : Nat) : Rat) = x ∨ ((x.natAbs : Nat) : Rat) = -(x : Rat) := by
  rcases Int.le_total 0 x with h | h
  · left; rw [← Rat.intCast_natCast]; congr 1; omega
  · right; rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega

/-- A bound relative to a positive word, as a bound on the integers. -/
theorem two_of_within {l h : W} (w : Within (rv l) (2001/1000/2^24*rv h)) :
    1000*2^24*(val l).natAbs ≤ 2001*(val h).natAbs := by
  have k : ((1000*2^24 : Nat) : Rat) = 1000*2^24 := by decide +kernel
  have k2 : ((2001 : Nat) : Rat) = 2001 := by decide +kernel
  generalize 1000*2^24 = c at k ⊢
  rw [← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_mul, k, k2]
  unfold rv Within at *
  rcases abs_cases (val l) with e | e <;> rcases abs_cases (val h) with f | f <;> rw [e, f] <;> grind

/-- `1 + a^2`. -/
theorem denom_near (fa : finite a) (lo : 1/2^13 ≤ rv a) (hi : rv a ≤ 2^33) :
    let x := asif_df_2prod a a
    let s := asif_df_2sum x.hi 0x3f800000#32
    let t := asif_df_2sum s.lo x.lo
    finite s.hi ∧ finite t.hi ∧ finite t.lo ∧ 1/2 ≤ rv s.hi ∧ rv s.hi ≤ 2^68 ∧
      1000*2^24*(val t.hi).natAbs ≤ 2001*(val s.hi).natAbs ∧
      2^24*(val t.lo).natAbs ≤ (val t.hi).natAbs ∧
      Within (rv s.hi + rv t.hi + rv t.lo - (1 + rv a*rv a)) (1/2^149) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have sq1 : 1/2^26 ≤ rv a*rv a := by
    have := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ rv a by grind)
    grind
  have sq2 : rv a*rv a ≤ 2^66 := by
    have := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ rv a by grind)
    grind
  have t1 : tiny ≤ 1/2^100*(rv a*rv a) := by
    have : tiny ≤ 1/2^100*(1/2^26) := by decide +kernel
    grind
  have t2 : 1/2^149 ≤ 1/2^100*(rv a*rv a) := t1
  obtain ⟨g1, n1⟩ := mul_near (B := rv a*rv a) fa fa (by constructor <;> grind) (by grind)
  obtain ⟨h1, h2, h3⟩ := prod_near fa fa g1
  dsimp only
  have hiEq : (asif_df_2prod a a).hi = fmul a a := rfl
  rw [← hiEq] at n1
  generalize asif_df_2prod a a = x at *
  generalize rv a*rv a = X at *
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := by unfold finite; decide +kernel
  generalize 0x3f800000#32 = o at *
  have top : Within (rv x.hi + rv o) (2^67) := by
    rw [one.2]; rw [hu] at *; unfold Within at *; constructor <;> grind
  have hb : Within (rv x.hi) (2^90) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have s1 := two_near h1 one.1 hb (by rw [one.2]; constructor <;> decide +kernel) top
  obtain ⟨s2, s3⟩ := add_near h1 one.1 (B := 1 + X*(1+1/2^20))
    (by rw [one.2]; rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind)
  have p1 := pair_2sum h1 one.1 s2 (by
    have := sub_near (B := 2^68) s2 h1 (by
      rw [one.2] at *; rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
    exact this.1)
  dsimp only at s1
  have hiEq : (asif_df_2sum x.hi o).hi = fadd x.hi o := rfl
  rw [← hiEq] at s3
  generalize asif_df_2sum x.hi o = s at *
  obtain ⟨g2, g3, e2, -⟩ := s1
  have small := p1.small
  rw [one.2] at *
  have big : 1 + X*(1-1/2^20) ≤ rv s.hi*(1+1/2^20) := by
    rw [hu] at *; unfold Within at *; grind
  have sl : Within (rv s.lo) (rv s.hi/2^24) := by
    have := thin_word small 1 (B := rv s.hi) (by constructor <;> grind)
    unfold Within at *; constructor <;> grind
  have xl : Within (rv x.lo) (10001/10000/2^24*rv s.hi) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have up : rv s.hi ≤ 2^67*(1+1/2^20) := by
    rw [hu] at *; unfold Within at *; grind
  have sb : Within (rv s.lo) (2^90) := by unfold Within at *; constructor <;> grind
  have xb : Within (rv x.lo) (2^90) := by unfold Within at *; constructor <;> grind
  have r1 := two_near g3 h2 sb xb (S := 20001/10000/2^24*rv s.hi)
    (by unfold Within at *; constructor <;> grind)
  obtain ⟨r2, r3⟩ := add_near g3 h2 (B := 20001/10000/2^24*rv s.hi)
    (by unfold Within at *; constructor <;> grind) (by grind)
  have p2 := pair_2sum g3 h2 r2 (by
    have := sub_near (B := 2^68) r2 g3 (by
      rw [hu] at *; unfold Within at *; constructor <;> grind) (by decide +kernel)
    exact this.1)
  dsimp only at r1
  have hiEq : (asif_df_2sum s.lo x.lo).hi = fadd s.lo x.lo := rfl
  rw [← hiEq] at r3
  generalize asif_df_2sum s.lo x.lo = t at *
  obtain ⟨g4, g5, e3, -⟩ := r1
  refine ⟨g2, g4, g5, by grind, by grind, two_of_within ?_, p2.small, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · unfold Within at *; constructor <;> grind

/-- Multiplication by `2^-48` is exact for large words. -/
theorem scale_down (fa : finite a) (lo : 2^33 ≤ rv a) :
    finite (fmul a 0x27800000#32) ∧ rv (fmul a 0x27800000#32) = rv a/2^48 := by
  obtain ⟨m, s, h, m24, _, s1⟩ := mantissa fa
  have big : (2:Nat)^182 ≤ (val a).natAbs := natAbs_ge (by
    rw [val_of_rv, show ((2^182 : Nat) : Rat) = 2^33*2^149 by decide +kernel]
    exact Rat.mul_le_mul_of_nonneg_right lo (by decide +kernel))
  have s0 : 48 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul (show m ≤ 2^24 by omega) (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show s ≤ 48 by omega))
    have : (2:Nat)^24*2^48 < 2^182 := by decide
    omega
  have pos : 0 ≤ val a := by
    have : (0:Rat) ≤ val a := by rw [val_of_rv]; exact Rat.mul_nonneg (by grind) (by decide +kernel)
    exact_mod_cast this
  have c : finite 0x27800000#32 ∧ val 0x27800000#32 = 2^101 := by unfold finite; decide +kernel
  have e : val a = ((m*2^(s-48) : Nat) : Int)*2^48 := by
    have : m*2^s = m*2^(s-48)*2^48 := by
      rw [Nat.mul_assoc, ← Nat.pow_add, show s-48+48 = s by omega]
    omega
  have x := mul_exact (y := ((m*2^(s-48) : Nat) : Int)) fa c.1 (by rw [c.2, e]; omega)
    (fits_of m (s-48) (by rw [Int.natAbs_natCast]) (by omega) (by omega))
  refine ⟨x.1, ?_⟩
  have v : val (fmul a 0x27800000#32) = ((m*2^(s-48) : Nat) : Int) := x.2
  have k := congrArg (fun z : Int => (z : Rat)) e
  rw [Rat.intCast_mul, ← v, show ((2^48 : Int) : Rat) = 2^48 by decide +kernel] at k
  unfold rv
  grind

/-- The square of the scaled argument. -/
theorem denom_scaled {m : W} (fm : finite m) (lo : 1/2^15 ≤ rv m) (hi : rv m ≤ 2^28) :
    let x := asif_df_2prod m m
    finite x.hi ∧ finite x.lo ∧ 1/2^31 ≤ rv x.hi ∧ rv x.hi ≤ 2^68 ∧
      1000*2^24*(val x.lo).natAbs ≤ 2001*(val x.hi).natAbs ∧
      Within (rv x.hi + rv x.lo - rv m*rv m) (1/2^149) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have sq1 : 1/2^30 ≤ rv m*rv m := by
    have := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ rv m by grind)
    grind
  have sq2 : rv m*rv m ≤ 2^56 := by
    have := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ rv m by grind)
    grind
  have t1 : tiny ≤ 1/2^100*(rv m*rv m) := by
    have : tiny ≤ 1/2^100*(1/2^30) := by decide +kernel
    grind
  have t2 : 1/2^149 ≤ 1/2^100*(rv m*rv m) := t1
  obtain ⟨g1, n1⟩ := mul_near (B := rv m*rv m) fm fm (by constructor <;> grind) (by grind)
  obtain ⟨h1, h2, h3⟩ := prod_near fm fm g1
  dsimp only
  have hiEq : (asif_df_2prod m m).hi = fmul m m := rfl
  rw [← hiEq] at n1
  generalize asif_df_2prod m m = x at *
  generalize rv m*rv m = X at *
  refine ⟨h1, h2, ?_, ?_, two_of_within ?_, h3⟩
  · rw [hu] at *; unfold Within at *; grind
  · rw [hu] at *; unfold Within at *; grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind

end AsIf.Cauchy
