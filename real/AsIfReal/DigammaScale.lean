import AsIfReal.DigammaTurn
import AsIfReal.Atanpi
import AsIf.MathCore.Scale
import AsIf.MathCore.DigammaMain

/-! The scaling at the end of the code for small inputs rounds once. -/

namespace AsIfReal.Digamma
open AsIfReal.Rsqrt1p (ok_parts)
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The scaling -/

/-- `Asin.df_add_real` for the normal form: the high word is the rounded sum. -/
theorem df_add_pair {r s : DF} {L : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (hl : |real r.lo| + |real s.lo| ≤ L)
    (small : L ≤ 1/2^12 * |real r.hi + real s.hi|) (big : |real r.hi| + |real s.hi| ≤ 2^90) :
    ∃ x, Alg.Pair x (asif_df_add r s) := by
  obtain ⟨H, hH⟩ : ∃ H, H = |real r.hi + real s.hi| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := hH ▸ abs_nonneg _
  have t1 := abs_add_le (real r.hi) (real s.hi)
  have t2 := abs_add_le (real r.lo) (real s.lo)
  have l0 := abs_nonneg (real r.lo)
  have l1 := abs_nonneg (real s.lo)
  obtain ⟨o1, e1⟩ := two_real r1 s1 (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o2, e2⟩ := two_real r2 s2 (by norm_num [-abs_nonneg] at *; linarith)
  unfold asif_df_add
  dsimp only
  have p1 := ok_parts o1
  have p2 := ok_parts o2
  have q1 := o1.small
  have q2 := o2.small
  rw [e1, ← hH] at p1
  rw [e2] at p2
  rw [← hH] at small t1
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Hb : H ≤ 2^90 := by linarith
  have Sl : |real S.lo| ≤ 1/2^24*(1+1/2^23)*H := by norm_num [-abs_nonneg] at *; linarith
  have Th : |real T.hi| ≤ (1+1/2^23)*L := by norm_num [-abs_nonneg] at *; linarith
  have Tl : |real T.lo| ≤ 1/2^23*L := by norm_num [-abs_nonneg] at *; linarith
  have L0 : 0 ≤ L := by linarith
  clear p2 q1 q2 t1 t2 l0 l1 big hl
  have t4 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have Lb : |real U| ≤ (1+1/2^21)*(1/2^24*H + L) := by norm_num [-abs_nonneg] at *; linarith
  have t5 := abs_add_le (real S.hi) (real U)
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  have p3 := ok_parts o3
  rw [e3] at p3
  generalize asif_df_fast2sum S.hi U = V at *
  have Vh1 : (1-1/2^11)*H ≤ |real V.hi| := by
    have t6 := abs_add_le (real S.hi + real U) (-real U)
    rw [abs_neg, add_neg_cancel_right] at t6
    norm_num [-abs_nonneg] at *; linarith
  have Vh2 : |real V.hi| ≤ (1+1/2^11)*H := by norm_num [-abs_nonneg] at *; linarith
  have Vl : |real V.lo| ≤ 1/2^24*(1+1/2^11)*H := by
    have := o3.small
    norm_num [-abs_nonneg] at *; linarith
  clear p3 t5 t4 n1
  have t7 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have Nb : |real N| ≤ (1+1/2^10-1/2^20)*(1/2^24*H) + 1/2^22*L := by
    norm_num [-abs_nonneg] at *; linarith
  have t8 := abs_add_le (real V.hi) (real N)
  exact ⟨_, fast_pair o3.hi f2 (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)⟩

theorem pair_negative {x : ℤ} {r : DF} (p : Pair x r) : Pair (-x) ⟨fneg r.hi, fneg r.lo⟩ := by
  refine ⟨finite_neg p.hi, finite_neg p.lo, ?_, ?_⟩
  · have a : val (fneg r.hi) = -val r.hi := neg_val _
    have b : val (fneg r.lo) = -val r.lo := neg_val _
    have := p.sum
    dsimp only; rw [a, b]; omega
  · have a : val (fneg r.hi) = -val r.hi := neg_val _
    dsimp only; rw [a]; exact p.near.negate

/-- A pair with a value is normalized. -/
theorem normal_pair {x : ℤ} {r : DF} (p : Pair x r) (x0 : x ≠ 0) (h0 : val r.hi ≠ 0) : fadd r.hi r.lo = r.hi := by
  have c := (LogTools.sum_code p.hi p.lo (by rw [p.sum]; exact x0)).1
  have top := (LogTools.sum_code p.hi p.lo (by rw [p.sum]; exact x0)).2
  rw [p.sum] at c top
  have m := p.near.mag
  have s := (val_code r.hi).1
  have k := (val_code r.hi).2
  have e : r.hi.toNat % 2^31 = round F 1 x.natAbs := Atanpi.value_inj (by rw [m, s])
  refine BitVec.eq_of_toNat_eq ?_
  rw [c, ← e]
  have lt := r.hi.isLt
  by_cases n : x < 0
  · have := p.near.neg (by omega)
    rw [ite_eq_left n]
    have : 2^31 ≤ r.hi.toNat := by
      by_contra q
      have := k.1 (by omega); omega
    omega
  · have := p.near.pos (by omega)
    rw [ite_eq_right n]
    have : r.hi.toNat < 2^31 := by
      by_contra q
      have := k.2 (by omega); omega
    omega

/-- The word of the scaled pair. -/
theorem scaled_word {r : DF} {k : W} {p : ℕ} (o : Ok r) (n : ∃ x, Pair x r) (lo : 1/8 ≤ |dv r|) (hi : |dv r| ≤ 8)
    (hk : k.toInt = p) (hp : p ≤ 200) :
    ∃ x, Pair x r ∧ (asif_mc_scale_df_pow2 r k).toNat = r.hi.toNat/2^31*2^31 + round F 1 (x.natAbs*2^p) := by
  obtain ⟨x, P⟩ := n
  have pt := ok_parts o
  have h0 : 1/16 ≤ |real r.hi| ∧ |real r.hi| ≤ 16 := by constructor <;> linarith [pt.1, pt.2.1]
  have v : |real r.hi| = (value F.n (r.hi.toNat % 2^31) : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_int, (val_code r.hi).1, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  have H0 : val r.hi ≠ 0 := by
    intro z
    have : real r.hi = 0 := by unfold real; rw [z]; simp
    rw [this, abs_zero] at h0; norm_num at h0
  have x0 : x ≠ 0 := by
    intro z
    have : dv r = 0 := by rw [(ok_of_pair P).2, z]; simp
    rw [this, abs_zero] at lo; norm_num at lo
  have e1 : 50*2^23 ≤ r.hi.toNat % 2^31 := by
    by_contra c
    have : value F.n (r.hi.toNat % 2^31) ≤ value F.n (50*2^23) := value_le.mpr (by omega)
    rw [show value F.n (50*2^23) = 2^72 by decide +kernel] at this
    have : (value F.n (r.hi.toNat % 2^31) : ℝ) ≤ 2^72 := by exact_mod_cast this
    have := h0.1
    rw [v, le_div_iff₀ (by positivity)] at this
    norm_num at *; linarith
  have e2 : r.hi.toNat % 2^31 < 254*2^23 := by
    by_contra c
    have : value F.n (254*2^23) ≤ value F.n (r.hi.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n (254*2^23) = 2^276 by decide +kernel] at this
    have : (2:ℝ)^276 ≤ value F.n (r.hi.toNat % 2^31) := by exact_mod_cast this
    have := h0.2
    rw [v, div_le_iff₀ (by positivity)] at this
    norm_num at *; linarith
  have s := scale_spec (p := p) (q := 0) o.hi o.lo (normal_pair P x0 H0) (by omega) (by omega) (by rw [hk]; simp) (by omega) (by omega)
  rw [P.sum, pow_zero] at s
  exact ⟨x, P, s⟩

/-- **The scaling rounds once.** -/
theorem rounds_scaled {r : DF} {k : W} {p : ℕ} (o : Ok r) (n : ∃ x, Pair x r) (lo : 1/8 ≤ |dv r|) (hi : |dv r| ≤ 8)
    (hk : k.toInt = p) (hp : p ≤ 200) : Rounds (dv r*2^p) (asif_mc_scale_df_pow2 r k) := by
  obtain ⟨x, P, s⟩ := scaled_word o n lo hi hk hp
  have near {y : W} (e : y.toNat = round F 1 (x.natAbs*2^p)) : Nearest (|dv r| * 2^p) y := by
    have n := nearest_round (by norm_num) _ e
    convert n using 1
    rw [(ok_of_pair P).2, abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
    push_cast; ring
  have top := (round_correct F (show 0 < 1 by decide) (x.natAbs*2^p)).1
  rw [F_inf] at top
  have T : (0:ℝ) < 2^p := by positivity
  have pt := ok_parts o
  have lt := r.hi.isLt
  have d : |dv r - real r.hi| ≤ 1/2^20 := by
    have : dv r - real r.hi = real r.lo := by unfold dv; ring
    rw [this]
    have a := o.small
    norm_num [-abs_nonneg] at *; linarith [pt.1]
  have d := abs_le.mp d
  rcases lt_or_ge (dv r) 0 with c | c
  · rw [abs_of_neg c] at near lo
    have sg : r.hi.toNat/2^31 = 1 := by
      have : 2^31 ≤ r.hi.toNat := by
        by_contra q
        have := (val_code r.hi).2.1 (by omega)
        have : 0 ≤ real r.hi := by unfold real; have : (0:ℝ) ≤ val r.hi := by exact_mod_cast this
                                   positivity
        norm_num at *; linarith
      omega
    rw [sg] at s
    refine .inr ⟨mul_neg_of_neg_of_pos c T, by omega, ?_⟩
    rw [← neg_mul]
    exact near (by rw [mag_eq, s]; omega)
  · rw [abs_of_nonneg c] at near lo
    have sg : r.hi.toNat/2^31 = 0 := by
      have : r.hi.toNat < 2^31 := by
        by_contra q
        have := (val_code r.hi).2.2 (by omega)
        have : real r.hi ≤ 0 := by unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) (by positivity)
        norm_num at *; linarith
      omega
    rw [sg] at s
    exact .inl ⟨mul_pos (by linarith) T, near (by omega)⟩

end AsIfReal.Digamma
