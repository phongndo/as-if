import AsIfReal.Asinh
import AsIfReal.Softplus
import AsIf.MathCore.LogerfcLog

/-! `asif_log_df` of a pair below 1. The proofs are those of `Logerfc.lean`, which depends on all sweeps of `logerfcf`. -/

namespace AsIfReal.Log1p
open AsIf AsIf.Sigmoid1 AsIf.Logerfc AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Model Real Softsign AsIfReal.Sigmoid1

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- A word without the sign bit. -/
theorem val_pos {h : BitVec 32} (s : h.toNat < 2^31) : val h = (value F.n h.toNat : ℤ) := by
  have a := (val_code h).1
  have b := (val_code h).2.1 s
  rw [Nat.mod_eq_of_lt s] at a
  omega

/-- The high word with the exponent `-n`. -/
theorem high_low {h : BitVec 32} {n m : ℕ} (n26 : n ≤ 26) (code : h.toNat = (127-n)*2^23 + m) (m23 : m < 2^23) :
    real h = (1 + (m:ℝ)/2^23)/2^n := by
  have v := val_pos (h := h) (by omega)
  rw [code, value_fields (by omega),
    show ((127-n)*2^23+m) % 2^23 = m by omega, show ((127-n)*2^23+m)/2^23 - 1 = 126-n by omega] at v
  unfold real
  rw [v]
  push_cast
  rw [show (2:ℝ)^149 = 2^(126-n)*2^n*2^23 by rw [← pow_add, ← pow_add]; congr 1; omega]
  field_simp
  norm_num

/-- A small word has a small code. -/
theorem code_below {a : BitVec 32} (h : |real a| ≤ 2) : a.toNat % 2^31 < 0x71000000 := by
  by_contra n
  have le : (value F.n 0x71000000 : ℝ) ≤ value F.n (a.toNat % 2^31) := by exact_mod_cast value_le.mpr (not_lt.mp n)
  rw [← (val_code a).1, show value F.n 0x71000000 = 2^248 by decide +kernel] at le
  unfold real at h
  rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)] at h
  have := le.trans h
  norm_num at this

set_option maxHeartbeats 1000000 in
/-- **`asif_log_df` of a pair below 1.** `-n` is the exponent. -/
theorem log_low_real {y : DF} (o : Ok y) {n m : ℕ} (n1 : 1 ≤ n) (n26 : n ≤ 26) (code : y.hi.toNat = (127-n)*2^23 + m)
    (m23 : m < 2^23) (away : n = 1 → m < 8192000) :
    |dv (asif_log_df y 0#32) - log (dv y)| ≤ (15*(n+1) + 11.4)/2^49 ∧
      (1/2^7 ≤ |log (dv y)| → Ok (asif_log_df y 0#32)) := by
  obtain ⟨he, hm, hj⟩ := low_fields n1 (by omega) code m23
  obtain ⟨-, -, fk, vk, fw, vw⟩ := scales n (by omega)
  have rh := high_low n26 code m23
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have rs : real (Log2.significand m) = M := by
    rw [hM]; refine Asin.of_val vs ?_
    push_cast; ring
  rw [← hM] at rh
  have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
  have M1 : 1 ≤ M := by rw [hM]; have : 0 ≤ (m:ℝ)/2^23 := by positivity
                        linarith
  have M2 : M < 2 := by rw [hM]; have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
                        linarith
  have E0 : (0:ℝ) < 2^n := by positivity
  have E1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have M0 : 0 < M := by linarith
  have sm := o.small
  rw [rh, abs_of_pos (show 0 < M/2^n by positivity)] at sm
  have ly : |real y.lo*2^n| ≤ 1/2^24*M := by
    rw [abs_mul, abs_of_pos E0]
    calc _ ≤ 1/2^24*(M/2^n)*2^n := by gcongr
      _ = _ := by field_simp
  have ylo : |real y.lo| ≤ 2 := by
    refine (le_mul_of_one_le_right (abs_nonneg _) E1).trans ?_
    rw [abs_mul, abs_of_pos E0] at ly
    refine ly.trans ?_
    norm_num; linarith
  obtain ⟨fl, vl⟩ := shifted_word (by omega) o.lo (code_below ylo) fk vk
  have el : real (AsIf.Asinh.lowOf y) = real y.lo*2^n := by
    rw [low_word (by omega) he]; unfold real; rw [vl]; push_cast; ring
  have ol : Ok ⟨Log2.significand m, AsIf.Asinh.lowOf y⟩ := by
    refine ⟨fs, by rw [low_word (by omega) he]; exact fl, ?_⟩
    dsimp only
    rw [el, rs, abs_of_pos M0]; exact ly
  -- The table.
  obtain ⟨j, hj'⟩ : ∃ j, j = (m+2^16)/2^17 := ⟨_, rfl⟩
  have j65 : j < 65 := by omega
  rw [← hj'] at hj
  obtain ⟨t1, t2, t3⟩ := Asinh.entries j j65
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range j j65
  have tab := Log.table_near j65
  have two := Log.ln2_near
  have nc := Asinh.near_center m23
  rw [← hj'] at nc
  rw [AsIf.Asinh.log_parts, he, hm, hj, t1, t2, t3]
  generalize hc : ASIF_LOG2_INVC.getD j 0 = c at *
  have rc : real c = ((Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; ring
  generalize Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have near : |M*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show M*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hM]; push_cast; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  have C1 : (1:ℝ)/2 ≤ I/256 := by linarith
  have C2 : (I:ℝ)/256 ≤ 1 := by linarith
  generalize hC : (I:ℝ)/256 = C at *
  obtain ⟨z1, z2, z3, z4, z5⟩ := Asinh.reduced_real ol rs fc rc M1 M2.le C1 C2 near
  generalize hz : Asinh.reduced ⟨Log2.significand m, AsIf.Asinh.lowOf y⟩ c = z at *
  obtain ⟨S, d, eq, fS, fd, dz, Sz, r1, r2, near'⟩ := tail_low (z := z) (Asinh.inside_small z1 z2 z3 z4) j65
    (e := -(n:ℤ)) (by omega) (by omega) (by omega) fw vw
  rw [eq]
  have dz : |real d| ≤ 1/2^10 := by
    have := Softplus.within_real dz
    rw [Rat.cast_mul, Softplus.unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at *; linarith
  have Sz : |real S| ≤ 2^10 := by
    have := Softplus.within_real Sz
    rw [Rat.cast_mul, Softplus.unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at *; linarith
  have near' := Softplus.within_real near'
  rw [Rat.cast_mul, Softplus.unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_add, Rat.cast_add, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv,
    ← Softsign.real_rv, Rat.cast_mul, Rat.cast_div, Rat.cast_div, Logf.centers_eq j j65, Logf.ln2_eq] at near'
  simp only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at near'
  rw [el] at z5
  have b0 : |real y.lo*2^n*C| ≤ 1/2^23 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < C)]
    exact (mul_le_mul ly C2 (by linarith) (by positivity)).trans (by norm_num; linarith)
  have b0' := abs_le.mp b0
  have n1' := abs_le.mp near
  have z5' := abs_le.mp z5
  obtain ⟨X, hX⟩ : ∃ X, X = (M + real y.lo*2^n)*C := ⟨_, rfl⟩
  have eX : X = M*C + real y.lo*2^n*C := by rw [hX]; ring
  rw [← hX] at z5'
  have size : |dv z| ≤ 77/2^13 := by
    rw [abs_le]; norm_num at n1' b0' z5' ⊢; constructor <;> linarith [n1'.1, n1'.2, b0'.1, b0'.2, z5'.1, z5'.2]
  have pz := Logf.ln_poly_near size
  change |dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + _ + _)| * _ ≤ _ at near'
  have ly' := abs_le.mp ly
  have Q0 : 0 < M + real y.lo*2^n := by norm_num at ly' ⊢; linarith [ly'.1]
  have C0 : 0 < C := by linarith
  have size' := abs_le.mp size
  have X0 : 99/100 ≤ X := by norm_num at n1' b0' ⊢; linarith [n1'.1, b0'.1]
  have logs := Log.log_close (a := 1 + dv z) (b := X) (d := 104/10/2^49) (B := 99/100) (by norm_num)
    (by norm_num at size' ⊢; linarith [size'.1]) X0 (by rw [← hX] at z5; rwa [show 1 + dv z - X = dv z - (X - 1) by ring])
  have value : log (dv y) = log X + -log C - n*log 2 := by
    have : dv y = X/C/2^n := by
      unfold dv
      rw [rh, hX, mul_div_assoc, div_self C0.ne', mul_one, add_div, mul_div_assoc, div_self E0.ne', mul_one]
    rw [this, Real.log_div (div_pos (hX ▸ mul_pos Q0 C0) C0).ne' E0.ne', Real.log_div (hX ▸ mul_pos Q0 C0).ne' C0.ne',
      Real.log_pow]; ring
  have ln : |(((-(n:ℤ) : ℤ)) : ℝ)*(Log.ln2/2^100) + n*log 2| ≤ 1/2^90 := by
    rw [show (((-(n:ℤ) : ℤ)) : ℝ)*(Log.ln2/2^100) + n*log 2 = n*(log 2 - Log.ln2/2^100) by push_cast; ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
    have : (n:ℝ) ≤ 26 := by exact_mod_cast n26
    exact (mul_le_mul this two (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have key : |dv (asif_df_fast2sum S d) - log (dv y)| ≤ (15*(n+1) + 11.4)/2^49 := by
    rw [← le_div_iff₀ (by positivity)] at near'
    have g : (((Logf.gap (-(n:ℤ)) + 2^109 + (2^110 + 2^63) : ℕ) : ℝ))/2^160 ≤ (15*(n+1) + 8/10)/2^49 := by
      unfold Logf.gap Logf.reach
      rw [ite_eq_right (by omega), show (1 - -(n:ℤ)).toNat = n + 1 by omega]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith
    have near' := near'.trans g
    rw [value]
    rw [show dv (asif_df_fast2sum S d) - (log X + -log C - n*log 2) =
      (dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + (Log.lnTable.getD j 0 : ℤ)/2^100 +
        ((-(n:ℤ) : ℤ) : ℝ)*(Log.ln2/2^100))) + (((log (1 + dv z) - log X) - (log (1 + dv z) - Log.poly Logf.coeffs (dv z))) +
        ((((-(n:ℤ) : ℤ) : ℝ)*(Log.ln2/2^100) + n*log 2) - (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100))) by ring]
    have a1 := abs_sub (log (1 + dv z) - log X) (log (1 + dv z) - Log.poly Logf.coeffs (dv z))
    have a2 := abs_sub (((-(n:ℤ) : ℤ) : ℝ)*(Log.ln2/2^100) + n*log 2) (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100)
    refine (abs_add_le _ _).trans ((add_le_add near' ((abs_add_le _ _).trans (add_le_add (a1.trans
      (add_le_add logs pz)) (a2.trans (add_le_add ln tab))))).trans ?_)
    rw [show (15*((n:ℝ)+1) + 11.4)/2^49 = (15*(n+1) + 8/10)/2^49 + 10.6/2^49 by ring]
    refine add_le_add le_rfl ?_
    norm_num
  refine ⟨key, fun large => ?_⟩
  refine Softplus.fast_ok fS fd dz Sz ?_
  have a := abs_sub_abs_le_abs_sub (log (dv y)) (dv (asif_df_fast2sum S d))
  rw [abs_sub_comm] at a
  have n26' : (n:ℝ) ≤ 26 := by exact_mod_cast n26
  have : (15*((n:ℝ)+1) + 11.4)/2^49 ≤ 1/2^9 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  norm_num [-abs_nonneg] at *; linarith


/-- The exponent and the fraction of a word below 1. -/
theorem low_code {h : W} {N : ℕ} (N26 : N ≤ 26) (lo : 1/2^N ≤ real h) (hi : real h < 1) :
    ∃ n m, 1 ≤ n ∧ n ≤ N ∧ m < 2^23 ∧ h.toNat = (127-n)*2^23 + m := by
  have P : (0:ℝ) < 2^149 := by positivity
  have pos : 0 < real h := lt_of_lt_of_le (by positivity) lo
  have s : h.toNat < 2^31 := by
    by_contra n
    have c := (val_code h).2.2 (not_lt.mp n)
    have : real h ≤ 0 := by unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast c) P.le
    linarith
  have r : real h = (value F.n h.toNat : ℝ)/2^149 := by
    rw [← abs_of_pos pos]
    unfold real
    rw [abs_div, abs_int, abs_of_pos P, (val_code h).1, Nat.mod_eq_of_lt s]
  have c1 : (127-N)*2^23 ≤ h.toNat := by
    rw [← value_le, value_fields (by omega), show (127-N)*2^23 % 2^23 = 0 by omega, show (127-N)*2^23/2^23 - 1 = 126-N by omega]
    rw [r, div_le_div_iff₀ (by positivity) P, one_mul] at lo
    have e : (2:ℝ)^149 = ((2^23+0)*2^(126-N))*2^N := by rw [add_zero, ← pow_add, ← pow_add]; congr 1; omega
    rw [e] at lo
    exact_mod_cast le_of_mul_le_mul_right lo (by positivity)
  have c2 : h.toNat < 127*2^23 := by
    by_contra n
    have n := value_le.mpr (not_lt.mp n)
    rw [show value F.n (127*2^23) = 2^149 by decide +kernel] at n
    have n : ((2:ℝ)^149) ≤ value F.n h.toNat := by exact_mod_cast n
    rw [r, div_lt_one P] at hi
    linarith
  exact ⟨127 - h.toNat/2^23, h.toNat%2^23, by omega, by omega, by omega, by omega⟩

end AsIfReal.Log1p
