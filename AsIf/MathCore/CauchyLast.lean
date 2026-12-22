import AsIf.MathCore.CauchyMain

/-! The last step of `cauchy_pdff` rounds the sum of the digits once. -/

namespace AsIf.Cauchy
open MathCore EFT EFT.Lane Alg Grid Fused

set_option exponentiation.threshold 700

variable {x y : W} {q : W × W × W} {s b m V D E : Nat}

/-- The word for the sum of the digits. -/
theorem Sum.rto (h : Sum q s b m V) :
    (asif_mc_rto_add3 q.1 q.2.1 q.2.2).toNat = round F 1 V ∧ round F 1 V ≤ 0x7f800000 := by
  have r := LogTools.rto_sum h.f1 h.f2 h.f3 h.order h.ne h.top
  dsimp only at r
  rw [h.sum, Int.natAbs_natCast, ite_eq_right (by omega), Nat.add_zero] at r
  exact r.2

theorem near_right (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x50000000)
    (far : Far (2*(expOf x-127)) (2^136) (exact (expOf x) (sigOf x))) :
    Right (exact (expOf x) (sigOf x)) 0 0 (2*(expOf x-127)) (as_if_cauchy_pdff_cr x) := by
  obtain ⟨V, h⟩ := near_sum lo hi
  rw [eq_near lo hi]
  exact right_of_far far (s := 0) h.rto.1 h.close (by decide)

/-! ### Division by `2^96` -/

theorem value_shift {c : Nat} (h : 2^23 ≤ c) (k : Nat) : value F.n (c + k*2^23) = 2^k*value F.n c := by
  rw [value_fields h, value_fields (by omega), show (c + k*2^23) % 2^23 = c % 2^23 by omega,
    show (c + k*2^23)/2^23 - 1 = k + (c/2^23 - 1) by omega, Nat.pow_add]
  generalize 2^k = K
  grind

/-- Rounding commutes with a power of two when the result stays normal. -/
theorem round_shift {k K : Nat} (h : round F 1 V = K + k*2^23) (K0 : 2^23 < K)
    (fin : K + k*2^23 < 0x7f800000) : round F (2^k) V = K := by
  have c := (round_correct F (show 0 < 1 by decide) V).2
  rw [F_inf] at c
  have c1 := (c (K-1+k*2^23) (by omega)).mp (by omega)
  have c2 := mt (c (K+k*2^23) (by omega)).mpr (by omega)
  rw [show K-1+k*2^23+1 = K+k*2^23 by omega, value_shift (by omega), value_shift (by omega),
    Nat.one_mul, Nat.one_mul] at c1
  rw [show K+k*2^23+1 = K+1+k*2^23 by omega, value_shift (by omega), value_shift (by omega),
    Nat.one_mul, Nat.one_mul] at c2
  refine round_eq_of_bracket F (Nat.pow_pos (by decide)) (by rw [F_inf]; omega) (.inr ?_) ?_
  · unfold Above at c1 ⊢
    omega
  · unfold Above at c2 ⊢
    omega

/-- The multiplication by `2^-96` is exact. -/
theorem mul_down {k : Nat} (hy : y.toNat = k + 96*2^23) (k0 : 2^23 ≤ k) (fin : y.toNat < 0x7f800000) :
    (fmul y 0x0f800000#32).toNat = k := by
  have fy : finite y := by unfold finite; rw [F_sign, F_inf]; omega
  have c := val_code y
  rw [Nat.mod_eq_of_lt (by omega), hy, value_shift k0] at c
  have p := c.2.1 (by omega)
  have w : finite 0x0f800000#32 ∧ val 0x0f800000#32 = 2^53 := by unfold finite; decide +kernel
  have v : val y = ((value F.n k : Nat) : Int)*2^96 := by omega
  have r := mul_exact fy w.1 (y := ((value F.n k : Nat) : Int)) (by rw [w.2, v]; omega)
    ⟨k, by rw [F_inf]; omega, by rw [Int.natAbs_natCast]⟩
  change (EFT.Lane.mul y 0x0f800000#32).toNat = k
  generalize EFT.Lane.mul y 0x0f800000#32 = z at *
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

/-- The size of the sum, from the size of the result. -/
theorem Sum.size (h : Sum q 96 b m V) (big : 2^196 ≤ exact b m) (top : exact b m ≤ 2^199)
    {i j : Nat} (hi : i + 2*(b-127) ≤ 195 + 45) (hj : 245 ≤ j + 2*(b-127)) : 2^i ≤ V ∧ V ≤ 2^j := by
  have c := h.close
  have e : ((V*2^(51+2*(b-127)) : Nat) : Int) = V*((2^(51+2*(b-127)) : Nat) : Int) := by
    rw [Int.natCast_mul]
  have l : 2^i*2^(51+2*(b-127)) ≤ 2^195*2^96 := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2^200*2^96 ≤ 2^j*2^(51+2*(b-127)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 2^(51+2*(b-127)) := Nat.pow_pos (by decide)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    omega
  · apply Nat.le_of_mul_le_mul_right _ pos
    omega

theorem far_right (lo : 0x50000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x5e000000)
    (big : 2^196 ≤ exact (expOf x) (sigOf x)) (top : exact (expOf x) (sigOf x) ≤ 2^199)
    (dist : Far (2*(expOf x-127)) (2^136) (exact (expOf x) (sigOf x))) :
    Right (exact (expOf x) (sigOf x)) 0 0 (2*(expOf x-127)) (as_if_cauchy_pdff_cr x) := by
  obtain ⟨V, h⟩ := far_sum lo (by omega)
  have b1 : 160 ≤ expOf x := by unfold expOf; omega
  have b2 : expOf x < 188 := by unfold expOf; omega
  have sz := h.size big top (i := 120) (j := 179) (by omega) (by omega)
  have r := round_between (T := V) (b := 98*2^23) (c := 158*2^23)
    (Nat.le_trans (by decide +kernel) sz.1) (Nat.le_trans sz.2 (by decide +kernel)) (by decide)
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (show 96*2^23 ≤ round F 1 V by omega)
  rw [Nat.add_comm] at hK
  rw [eq_far lo hi]
  refine right_of_far dist (s := 96) (V := V) ?_ h.close (by decide)
  rw [round_shift hK (by omega) (by omega)]
  exact mul_down (by rw [h.rto.1, hK]) (by omega) (by rw [h.rto.1]; omega)

/-! ### Results that may be subnormal -/

/-- Another sum `A` that differs from `V` by at most `k*V/2^49`. -/
theorem carry {A V X P k D : Nat} (h1 : 2^49*A ≤ 2^49*V + k*V) (h2 : 2^49*V ≤ 2^49*A + k*V) (hk : k ≤ 42)
    (c : (((V*X : Nat) : Int) - P).natAbs ≤ 2^135) (big : 2^196 ≤ P) (d : (k+1)*P ≤ 2^49*D) :
    (((A*X : Nat) : Int) - P).natAbs + 2^120 < D := by
  have a := Nat.mul_le_mul_right X h1
  have b := Nat.mul_le_mul_right X h2
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc] at a b
  generalize ht : 2^135 = t at *
  have e : k*(V*X) ≤ k*(P + t) := Nat.mul_le_mul_left _ (by omega)
  have f : k*t ≤ 42*t := Nat.mul_le_mul_right _ hk
  rw [Nat.mul_add] at e
  rw [Nat.add_mul, Nat.one_mul] at d
  generalize k*(V*X) = K at *
  generalize k*P = L at *
  generalize k*t = M at *
  generalize V*X = V at *
  generalize A*X = A at *
  omega

theorem within_one {w : W} (h : (val w).natAbs ≤ 2^149) : Model.Within (Real32.rv w) 1 := by
  have k : ((2^149 : Nat) : Rat) = 2^149 := by decide +kernel
  have := Rat.natCast_le_natCast.mpr h
  rw [k] at this
  unfold Real32.rv
  rcases abs_cases (val w) with e | e <;> rw [e] at this <;> constructor <;> grind

/-- The rounded pair that goes into the scaling step. -/
theorem Sum.pair (h : Sum q 96 b m V) (small : V ≤ 2^123) :
    let r := asif_df_2sum q.1 q.2.1
    let l := fadd r.lo q.2.2
    ∃ V1 V2 : Nat, finite r.hi ∧ finite l ∧ val q.1 + val q.2.1 = V1 ∧ val r.hi + val l = V2 ∧
      r.hi.toNat = round F 1 V1 ∧ (fadd r.hi l).toNat = round F 1 V2 ∧
      2^49*V1 ≤ 2^49*V + 42*V ∧ 2^49*V ≤ 2^49*V1 + 42*V ∧ 2^49*V2 ≤ 2^49*V + 3*V ∧
      2^49*V ≤ 2^49*V2 + 3*V := by
  dsimp only
  obtain ⟨f1, f2, f3, order, ne, -, sum, pos, third, -⟩ := h
  have b1 := within_one (w := q.1) (by omega)
  have b2 := within_one (w := q.2.1) (by omega)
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
  refine ⟨(val q.1 + val q.2.1).toNat, (val r.hi + val l).toNat, fh, g3, by omega, by omega, ?_, ?_,
    by omega, by omega, by omega, by omega⟩
  · rw [code.1, ite_eq_right (by omega), Nat.add_zero]; congr 1; omega
  · rw [code2.1, ite_eq_right (by omega), Nat.add_zero]; congr 1; omega

/-- The words that go into the scaling step form a normalized pair. -/
def Normal (x : W) : Prop :=
  fadd (asif_df_2sum (far x).1 (far x).2.1).hi (fadd (asif_df_2sum (far x).1 (far x).2.1).lo (far x).2.2) =
    (asif_df_2sum (far x).1 (far x).2.1).hi

theorem last_step (lo : 0x5e000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x65000000)
    (big : 2^196 ≤ exact (expOf x) (sigOf x)) (top : exact (expOf x) (sigOf x) ≤ 2^199) :
    (∀ C, Far (2*(expOf x-127) - 96) C (exact (expOf x) (sigOf x)) →
      22*exact (expOf x) (sigOf x) ≤ 2^48*C → Normal x) ∧
    (Normal x → ∀ D, Far (2*(expOf x-127)) D (exact (expOf x) (sigOf x)) →
      2*exact (expOf x) (sigOf x) ≤ 2^48*D →
      Right (exact (expOf x) (sigOf x)) 0 0 (2*(expOf x-127)) (as_if_cauchy_pdff_cr x)) := by
  obtain ⟨V, h⟩ := far_sum (by omega) hi
  have b1 : 188 ≤ expOf x := by unfold expOf; omega
  have b2 : expOf x < 202 := by unfold expOf; omega
  have sz := h.size big top (i := 92) (j := 123) (by omega) (by omega)
  obtain ⟨V1, V2, fh, fl, s1, s2, c1, c2, n1, n2, n3, n4⟩ := h.pair sz.2
  rw [eq_last lo hi]
  unfold Normal
  generalize (asif_df_2sum (far x).1 (far x).2.1).hi = hh at *
  generalize fadd (asif_df_2sum (far x).1 (far x).2.1).lo (far x).2.2 = l at *
  have split := Nat.pow_add 2 (51+(2*(expOf x-127)-96)) 96
  rw [show 51+(2*(expOf x-127)-96)+96 = 51+2*(expOf x-127) by omega] at split
  have close := h.close
  rw [split] at close
  have scale (A : Nat) : ((A*(2^(51+(2*(expOf x-127)-96))*2^96) : Nat) : Int) -
      (exact (expOf x) (sigOf x) : Int)*((2^96 : Nat) : Int) =
      (((A*2^(51+(2*(expOf x-127)-96)) : Nat) : Int) - (exact (expOf x) (sigOf x) : Int))*((2^96 : Nat) : Int) := by
    rw [Int.sub_mul, ← Int.natCast_mul (A*_), Nat.mul_assoc]
  rw [scale, Int.natAbs_mul, Int.natAbs_natCast] at close
  have close := Nat.le_of_mul_le_mul_right close (by decide)
  constructor
  · intro C first hC
    have a1 := carry (D := C) n1 n2 (by decide) close big (by omega)
    have a2 := carry (D := C) (k := 3) n3 n4 (by decide) close big (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [c1, c2]
    exact (same_of_far first (by omega) (by omega)).symm
  intro norm D dist hD
  have a3 := carry (D := D) (k := 3) n3 n4 (by decide) close big (by omega)
  have r := round_between (T := V1) (b := 69*2^23) (c := 102*2^23)
    (Nat.le_trans (show _ ≤ 2^91 by decide +kernel) (by omega))
    (Nat.le_trans (show _ ≤ 2^124 by omega) (by decide +kernel)) (by decide)
  rw [← c1] at r
  have w := scale_spec (k := -96#32) (p := 0) (q := 96) fh fl norm (by omega) (by omega) (by decide)
    (by decide) (by decide)
  rw [s2, Int.natAbs_natCast, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt (by omega), Nat.zero_mul,
    Nat.zero_add] at w
  refine right_of_far dist w (E := D - 2^120 - 1) ?_ (by omega)
  rw [split, scale, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ (by omega)

end AsIf.Cauchy
