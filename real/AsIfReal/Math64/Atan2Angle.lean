import AsIfReal.Math64.Atan2Series
import AsIfReal.Math64.TrigSide

/-!
**The fast path of `atan2f`.** `asif_m64_atan2_fast(b, a, left)` is the angle of `(a, b)` or
`(-a, b)` with an error below `10 * 2^-53` of its value: `fast_spec`.
-/

namespace AsIfReal.Math64.Atan2
open AsIf AsIf.Math64 AsIf.Float64 Real TrigSide

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a b : W64}

/-- The angle from its part in the table and that of the quotient. -/
theorem angle_split (s l : Bool) {n d : ℝ} {i : ℕ} (hn : 0 < n) (hd : 0 < d) (hi : i ≤ 4)
    (near : |4*n - i*d| ≤ d/2) :
    angleOf l (cond s d n) (cond s n d) = base s l i +
      cond (s == l) (arctan ((4*n - i*d)/(4*d + i*n))) (-arctan ((4*n - i*d)/(4*d + i*n))) := by
  have h := (split hn hd hi near).1
  have inv : arctan (d/n) = π/2 - arctan (n/d) := by
    rw [← arctan_inv_of_pos (div_pos hn hd), inv_div]
  unfold angleOf base A
  cases s <;> cases l <;> simp only [Bool.cond_true, Bool.cond_false, beq_self_eq_true] <;>
    first
    | linarith
    | (simp only [Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.cond_false]; linarith)

theorem arctan_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/8) : 0.994*x ≤ arctan x := by
  have s := abs_le.mp (series_pos h0 (by linarith) 1)
  simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at s
  have c : x^3 ≤ x*(1/64) := by
    rw [show x^3 = x*x^2 by ring]
    have : x^2 ≤ (1/8)^2 := by gcongr
    have := mul_le_mul_of_nonneg_left this h0
    linarith
  norm_num at s
  linarith [s.1]

/-- The quotient is not much larger than the angle. -/
theorem quotient_le (s l : Bool) {n d T : ℝ} {i : ℕ} (hn : 0 < n) (hd : 0 < d) (le : n ≤ d)
    (hi : i ≤ 4) (near : |4*n - i*d| ≤ d/2) (lt : i ≠ 0 → d < 8*n)
    (hT : T = (4*n - i*d)/(4*d + i*n)) : |T| ≤ 1.01*angleOf l (cond s d n) (cond s n d) := by
  have t8 := (split hn hd hi near).2
  rw [← hT] at t8
  have top : arctan (n/d) ≤ π/4 := by
    rw [← arctan_one]; exact arctan_strictMono.monotone ((div_le_one hd).mpr le)
  have p := pi_gt_d2
  have low := arctan_pos.mpr (div_pos hn hd)
  have inv : arctan (d/n) = π/2 - arctan (n/d) := by
    rw [← arctan_inv_of_pos (div_pos hn hd), inv_div]
  unfold angleOf
  cases s <;> cases l <;> simp only [Bool.cond_true, Bool.cond_false]
  · by_cases i0 : i = 0
    · subst i0
      have e : T = n/d := by
        rw [hT, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero,
          mul_div_mul_left _ _ (by norm_num)]
      have q := (div_pos hn hd).le
      rw [e, abs_of_nonneg q] at t8 ⊢
      have := arctan_ge q t8
      linarith
    · have : 1/8 ≤ n/d := by rw [div_le_div_iff₀ (by norm_num) hd]; linarith [lt i0]
      have := arctan_strictMono.monotone this
      have := arctan_ge (x := 1/8) (by norm_num) le_rfl
      linarith
  all_goals (norm_num at p; linarith)

theorem arctan_abs (x : ℝ) : |arctan x| ≤ |x| := by
  have := lipschitz x 0
  rwa [arctan_zero, sub_zero, sub_zero] at this

/-- The sum of all errors. `K` is the entry of the table, `r` the series, `t` the quotient, and `η`
bounds the errors of underflow. -/
theorem total {θ k K S T t r o η : ℝ} (e0 : 0 ≤ η) (hθ : θ = K + arctan S) (ts : |S| = |T|)
    (hT : |T| ≤ 1.01*θ) (hk : |k - K| ≤ K/2^52) (ht : |t - S| ≤ |T|/2^53 + η)
    (hr : |r - arctan t| ≤ 3.3*|t|/2^53 + η) (ho : |o - (k + r)| ≤ |k + r|/2^53) :
    |o - θ| ≤ 10/2^53*θ + 8*η := by
  have T0 := abs_nonneg T
  have l := (lipschitz t S).trans ht
  have as : |arctan S| ≤ |T| := (arctan_abs S).trans_eq ts
  have t1 : |t| ≤ 1.001*|T| + η := by
    have a := abs_le.mp ht
    have b := abs_le.mp (le_of_eq ts)
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have r1 : |r - arctan S| ≤ 4.31*|T|/2^53 + 3*η := by
    have a := abs_le.mp hr
    have b := abs_le.mp l
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have as := abs_le.mp as
  have K1 : K ≤ 2.01*θ := by linarith [as.1]
  have s1 : |k + r - θ| ≤ 8.5/2^53*θ + 3*η := by
    have a := abs_le.mp hk
    have b := abs_le.mp r1
    rw [hθ] at *
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have θ0 : 0 ≤ θ := by linarith
  have s2 : |k + r| ≤ 1.1*θ + 3*η := by
    have a := abs_le.mp s1
    rw [abs_le]; constructor <;> linarith [a.1, a.2]
  have s3 : |k + r|/2^53 ≤ (1.1*θ + 3*η)/2^53 := by gcongr
  have a := abs_le.mp s1
  have b := abs_le.mp ho
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The C code in terms of the parts above. -/
theorem fast_eq (l : Bool) {s : Bool} (h : dlt a b = s) :
    asif_m64_atan2_fast b a (bit l) =
      dadd (get ASIF_M64_ATAN2_BASE ((5#32 * ((2#32 * bit s) + bit l)) +
          index (cond s a b) (cond s b a)))
        (asif_m64_atan_series
          (quotient (s == l) (cond s a b) (cond s b a) (index (cond s a b) (cond s b a)))) := by
  unfold asif_m64_atan2_fast
  rw [h]
  cases s <;> cases l <;> rfl

theorem ordered_spec {n d : W64} {N D e f : ℤ} (hn : Bits24 n N e) (hd : Bits24 d D f)
    (le : real64 n ≤ real64 d) (s l : Bool) :
    let o := dadd (get ASIF_M64_ATAN2_BASE ((5#32 * ((2#32 * bit s) + bit l)) + index n d))
      (asif_m64_atan_series (quotient (s == l) n d (index n d)))
    let θ := angleOf l (cond s (real64 d) (real64 n)) (cond s (real64 n) (real64 d))
    finite o ∧ |real64 o - θ| ≤ 10/2^53*θ + 1/2^895 := by
  obtain ⟨i, hi, ei, near, lt⟩ := index_spec hn hd le
  have n0 := hn.pos
  have d0 := hd.pos
  obtain ⟨T, hT⟩ : ∃ T, T = (4*real64 n - i*real64 d)/(4*real64 d + i*real64 n) := ⟨_, rfl⟩
  have t8 := (split n0 d0 hi near).2
  rw [← hT] at t8
  have θT := quotient_le s l n0 d0 le hi near lt hT
  have θe := angle_split s l n0 d0 hi near
  rw [← hT] at θe
  obtain ⟨fq, q⟩ := quotient_spec hn hd le hi lt near (s == l) hT
  obtain ⟨fk, k⟩ := table_spec s l hi
  have η : tiny ≤ 1/2^900 := tiny_le (by norm_num)
  have top := (angleOf_mem (b := cond s (real64 d) (real64 n)) (a := cond s (real64 n) (real64 d))
    (by cases s <;> assumption) (by cases s <;> assumption) l)
  have p := pi_lt_d2
  intro o θ
  obtain ⟨S, hS, sT⟩ : ∃ S, S = cond (s == l) T (-T) ∧ |S| = |T| :=
    ⟨_, rfl, by cases (s == l) <;> simp⟩
  have θe : θ = base s l i + arctan S := by
    rw [hS]; refine Eq.trans θe ?_
    cases (s == l)
    · rw [Bool.cond_false, Bool.cond_false, arctan_neg]
    · rfl
  rw [← hS] at q
  have q8 : |real64 (quotient (s == l) n d (BitVec.ofNat 32 i))| ≤ 0.126 := by
    refine size_of (q.trans (add_le_add (div_le_div_of_nonneg_right t8 (by positivity)) η))
      (sT.le.trans t8) (by norm_num)
  obtain ⟨fr, r⟩ := series_spec fq q8
  have S8 := abs_le.mp ((arctan_abs S).trans (sT.le.trans t8))
  have K : base s l i ≤ 4 := by
    norm_num at p
    linarith [S8.1, top.2]
  change finite (dadd _ _) ∧ _
  rw [show o = dadd _ _ from rfl, ei]
  have R : |real64 (asif_m64_atan_series (quotient (s == l) n d (BitVec.ofNat 32 i)))| ≤ 2 := by
    have h : 3.3*|real64 (quotient (s == l) n d (BitVec.ofNat 32 i))|/2^53 ≤ 3.3*0.126/2^53 := by
      gcongr
    exact size_of (r.trans (add_le_add_left h _)) ((arctan_abs _).trans q8) (by norm_num)
  have K' : |base s l i| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith [S8.2, top.1]
  have F := size_of (N := 16) (k.trans (div_le_div_of_nonneg_right K (by positivity))) K'
    (by norm_num)
  obtain ⟨fo, z⟩ := dadd_spec fk fr ((abs_add_le _ _).trans ((add_le_add F R).trans
    ((by norm_num : (16:ℝ) + 2 ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
  refine ⟨fo, ?_⟩
  have := total (η := 1/2^898) (by positivity) θe sT θT k
    (q.trans (add_le_add_right (η.trans (by norm_num)) _)) r z
  exact this.trans (by norm_num)

/-- **The fast path.** Its error is below `10 * 2^-53` of the angle, but for underflow. -/
theorem fast_spec {N M e f : ℤ} (hb : Bits24 b N e) (ha : Bits24 a M f) (l : Bool) :
    finite (asif_m64_atan2_fast b a (bit l)) ∧
      |real64 (asif_m64_atan2_fast b a (bit l)) - angleOf l (real64 b) (real64 a)| ≤
        10/2^53*angleOf l (real64 b) (real64 a) + 1/2^895 := by
  have c := dlt_iff ha.fin hb.fin
  cases h : dlt a b
  · rw [h] at c
    have le : real64 b ≤ real64 a := not_lt.mp fun g => absurd (c.mpr g) (by decide)
    rw [fast_eq l h]
    exact ordered_spec hb ha le false l
  · rw [fast_eq l h]
    exact ordered_spec ha hb (c.mp h).le true l

end AsIfReal.Math64.Atan2
