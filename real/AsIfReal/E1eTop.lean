import AsIfReal.E1eHard

/-!
`as_if_e1ef_cr` from `2^126` on: the program divides 1 by the significand and scales the quotient. Apart from the two inputs
of `last_hard`, `1/x` and `G(x)` lie on the same side of every rounding midpoint.
-/

namespace AsIfReal.E1e
open AsIf AsIf.E1e AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIfReal.Softsign AsIfReal.E1 Real

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

set_option maxHeartbeats 1000000 in
theorem last_correct {x : W} (lo : 0x7e800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Nearest (G (real x)) (AsIf.E1e.last x) := by
  by_cases hard : x = 0x7ea1e58f#32 ∨ x = 0x7eca6691#32
  · exact last_hard hard
  push Not at hard
  obtain ⟨m, f, hm, hf, m0, m1, -, f1, -, fx, rx, low⟩ := parts (x := x) (by omega) hi
  have f0 : 253 ≤ f := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = real x := ⟨_, rfl⟩
  rw [← ht] at rx low ⊢
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
  have M1 : (m:ℝ) < 2^24 := by exact_mod_cast m1
  have t126 : 2^126 ≤ t := low 126 (by omega)
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) t126
  -- The divisor.
  have un : (unit x).toNat = 127*2^23 + (m-2^23) := by
    unfold unit
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32 : W).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show ((127#32 : W) <<< 23).toNat = 2^23*127 from rfl]
    have := Nat.two_pow_add_eq_or_of_lt (i := 23) (Nat.mod_lt x.toNat (by decide)) 127
    rw [← this]; omega
  have fu : finite (unit x) := by unfold finite; rw [F_sign, F_inf]; omega
  have ru : real (unit x) = m/2^23 := by
    have v := (word_cut (f := 127) (r := m) (by norm_num) m0 m1).1
    unfold real
    rw [val_signed, ite_eq_right (by omega), show (unit x).toNat % 2^31 = 127*2^23 + (m-2^23) by omega, v]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have rz : real 0x00000000#32 = 0 := by
    unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; norm_num
  have fz : finite 0x00000000#32 := by unfold finite; decide +kernel
  have one := Hypot1.real_one
  have word {a : W} (fa : finite a) : Ok ⟨a, 0x00000000#32⟩ ∧ dv ⟨a, 0x00000000#32⟩ = real a := by
    refine ⟨⟨fa, fz, ?_⟩, ?_⟩
    · change |real 0x00000000#32| ≤ _; rw [rz, abs_zero]; positivity
    · change real a + real 0x00000000#32 = _; rw [rz, add_zero]
  have u1 : 1 ≤ real (unit x) := by rw [ru, le_div_iff₀ (by positivity)]; linarith
  have u2 : real (unit x) ≤ 2 := by
    rw [ru, div_le_iff₀ (by positivity)]; linarith [show (2:ℝ)^24 = 2*2^23 by norm_num]
  obtain ⟨oD, eD⟩ := df_div_real (z := 0x00000000#32) one.1 fz (by decide +kernel) (word fu).1
    (by change _ ≤ real (unit x); linarith) (by change real (unit x) ≤ _; linarith [show (2:ℝ) ≤ 2^30 by norm_num])
    (by rw [one.2]; norm_num) (by rw [one.2]; norm_num)
  obtain ⟨-, ⟨X, own⟩, -⟩ := Sigmoid1.div_any (word one.1).1 (word fu).1
    (by change _ ≤ |real (unit x)|; rw [abs_of_pos (by linarith)]; norm_num; linarith)
    (by change |real (unit x)| ≤ _; rw [abs_of_pos (by linarith)]; norm_num; linarith)
    (by change _ ≤ |real 0x3f800000#32|; rw [one.2]; norm_num) (by change |real 0x3f800000#32| ≤ _; rw [one.2]; norm_num)
  rw [(word fu).2, one.2, abs_one, mul_one] at eD
  have form : AsIf.E1e.last x = asif_mc_scale_df_pow2 (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨unit x, 0x00000000#32⟩)
    (-((x >>> 23) - 127#32)) := rfl
  rw [form]
  generalize asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨unit x, 0x00000000#32⟩ = D at *
  obtain ⟨u, hu⟩ : ∃ u, u = real (unit x) := ⟨_, rfl⟩
  rw [← hu] at eD ru u1 u2
  have eD' := abs_le.mp eD
  have D0 : 0.4 ≤ dv D := by
    by_contra n
    have n := not_le.mp n
    have : u*dv D ≤ 2*0.4 := by
      rcases le_total (dv D) 0 with c | c
      · have := mul_le_mul_of_nonneg_left c (show 0 ≤ u by linarith)
        linarith
      · exact mul_le_mul u2 n.le c (by norm_num)
    norm_num at eD' this; linarith [eD'.1]
  have D1 : dv D ≤ 1.1 := by
    by_contra n
    have n := not_le.mp n
    have : 1*1.1 ≤ u*dv D := mul_le_mul u1 n.le (by norm_num) (by linarith)
    norm_num at eD' this; linarith [eD'.2]
  obtain ⟨tp, tp', tp2⟩ := LambertW.top_of oD
  have aD : |dv D| = dv D := abs_of_pos (by linarith)
  rw [aD] at tp tp2
  have EP : Exp.Pair D.hi D.lo := Sigmoid1.to_pair own (fun z => by rw [z] at tp2; norm_num at tp2 D0; linarith)
    (tp.trans (by norm_num at D1 ⊢; linarith))
  have S : ((val D.hi + val D.lo : ℤ) : ℝ) = dv D*2^149 := by unfold dv real; push_cast; field_simp
  -- The exponent.
  obtain ⟨n, hn⟩ : ∃ n, n = f - 127 := ⟨_, rfl⟩
  have kw : (-((x >>> 23) - 127#32) : W).toInt = -(n:ℤ) := by
    have e : x >>> 23 = BitVec.ofNat 32 f := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
    rw [e]
    rcases (show f = 253 ∨ f = 254 by omega) with rfl | rfl
    · rw [hn]; decide
    · rw [hn]; decide
  have N := scaled_wide (k := -((x >>> 23) - 127#32)) EP
    (by
      have : ((2^100 : ℤ) : ℝ) ≤ ((val D.hi + val D.lo : ℤ) : ℝ) := by
        rw [S]
        calc ((2^100 : ℤ) : ℝ) ≤ 0.4*2^149 := by norm_num
          _ ≤ _ := by gcongr
      exact_mod_cast this)
    (by
      have : ((val D.hi + val D.lo : ℤ) : ℝ) ≤ ((2^160 : ℤ) : ℝ) := by
        rw [S]
        calc dv D*2^149 ≤ 1.1*2^149 := by gcongr
          _ ≤ _ := by norm_num
      exact_mod_cast this) (by rw [kw]; omega) (by rw [kw]; omega)
  rw [kw, zpow_neg, zpow_natCast] at N
  change Nearest (dv D*(2^n)⁻¹) _ at N
  have tu : t = u*2^n := by
    rw [rx, ru, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add]
    congr 2; omega
  have V1 : |dv D*(2^n)⁻¹*t - 1| ≤ 3.1/2^48 := by
    rw [show dv D*(2^n)⁻¹*t = u*dv D by rw [tu]; field_simp]
    exact eD.trans (by norm_num)
  have G1 : |G t*t - 1| ≤ 1/2^126 := by
    have a := G_lower t0
    have b := G_upper t0
    rw [le_div_iff₀ t0] at b
    have c : 1 - 1/t ≤ G t*t := by
      rw [div_le_iff₀ (by linarith)] at a
      have : G t ≤ 1/t := G_upper t0
      linarith
    have d : 1/t ≤ 1/2^126 := by gcongr
    rw [abs_le]; constructor <;> linarith
  have V1 := abs_le.mp V1
  have G1 := abs_le.mp G1
  have small : (1:ℝ)/2^126 ≤ 0.1/2^48 := by norm_num
  -- Both numbers lie on the same side of every cut.
  refine ⟨N.1, fun i hi => (N.2 i hi).trans ?_⟩
  have far : cut i*t ≤ 1 - 4/2^48 ∨ 1 + 4/2^48 ≤ cut i*t := by
    obtain ⟨c, hc⟩ : ∃ c, c = mid i := ⟨_, rfl⟩
    have e : cut i*t = ((c*m : ℕ) : ℝ)/2^(300-f) := by
      unfold cut
      rw [rx, ← hc, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      rw [show (c:ℝ)*(m*2^(f-150))*2^(300-f) = c*m*(2^(f-150)*2^(300-f)) by ring, ← pow_add]
      congr 2; omega
    have ne : c*m ≠ 2^(300-f) := by
      intro h
      have := cut_ne (m := m) (k := f-150) (by
        calc (m:ℝ)*2^(f-150) < 2^24*2^(f-150) := by gcongr
          _ = 2^(24+(f-150)) := (pow_add ..).symm
          _ ≤ 2^150 := pow_le_pow_right₀ one_le_two (by omega)) i
      rw [← rx, e, h] at this
      apply this; push_cast; field_simp
    rw [e]
    rcases (show f = 253 ∨ f = 254 by omega) with h | h
    · rw [h, show 300-253 = 47 by norm_num] at ne ⊢
      have n1 : c*m ≠ 2^47+1 := fun e => by
        refine no_factors e m1 ?_
        by_contra n
        have : (2^24+1)*2^23 ≤ c*m := Nat.mul_le_mul (by omega) m0
        omega
      have n2 : c*m ≠ 2^47-1 := fun e => by
        rcases two_factors e m0 m1 with r | r
        · refine hard.2 (BitVec.eq_of_toNat_eq ?_)
          change x.toNat = 0x7eca6691; omega
        · refine hard.1 (BitVec.eq_of_toNat_eq ?_)
          change x.toNat = 0x7ea1e58f; omega
      rcases (show c*m + 2 ≤ 2^47 ∨ 2^47 + 2 ≤ c*m by omega) with b | b
      · left
        have b : ((c*m : ℕ) : ℝ) + 2 ≤ 2^47 := by exact_mod_cast b
        rw [div_le_iff₀ (by positivity)]
        linarith [show (1 - 4/2^48)*(2:ℝ)^47 = 2^47 - 2 by norm_num]
      · right
        have b : (2:ℝ)^47 + 2 ≤ ((c*m : ℕ) : ℝ) := by exact_mod_cast b
        rw [le_div_iff₀ (by positivity)]
        linarith [show (1 + 4/2^48)*(2:ℝ)^47 = 2^47 + 2 by norm_num]
    · rw [h, show 300-254 = 46 by norm_num] at ne ⊢
      rcases (show c*m + 1 ≤ 2^46 ∨ 2^46 + 1 ≤ c*m by omega) with b | b
      · left
        have b : ((c*m : ℕ) : ℝ) + 1 ≤ 2^46 := by exact_mod_cast b
        rw [div_le_iff₀ (by positivity)]
        linarith [show (1 - 4/2^48)*(2:ℝ)^46 = 2^46 - 1 by norm_num]
      · right
        have b : (2:ℝ)^46 + 1 ≤ ((c*m : ℕ) : ℝ) := by exact_mod_cast b
        rw [le_div_iff₀ (by positivity)]
        linarith [show (1 + 4/2^48)*(2:ℝ)^46 = 2^46 + 1 by norm_num]
  have lt {a b : ℝ} : a*t < b*t ↔ a < b := mul_lt_mul_iff_left₀ t0
  generalize dv D*(2^n)⁻¹ = V at *
  rcases far with h | h
  · have a : cut i < V := lt.mp (by linarith [V1.1, V1.2])
    have b : cut i < G t := lt.mp (by linarith [G1.1, G1.2])
    exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · have a : V < cut i := lt.mp (by linarith [V1.1, V1.2])
    have b : G t < cut i := lt.mp (by linarith [G1.1, G1.2])
    constructor <;> rintro (c | c) <;> exfalso <;> linarith [c]

end AsIfReal.E1e
