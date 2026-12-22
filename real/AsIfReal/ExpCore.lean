import AsIfReal.Exp2
import AsIf.MathCore.ExpCoreWords
import AsIf.MathCore.ExpGrid

/-!
**The core of the exponentials.** `asif_exp_df_scaled` returns a normalized pair and an exponent
whose value is the real exponential of `arg.hi + arg.lo`, up to the relative error
`(17 + 5*2^e)/2^48` for `|arg.hi| ≤ 2^e`. More than 40 functions of the math core call it.
-/

namespace AsIfReal
open AsIf AsIf.Exp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Exp2 (series coeffs entry)

set_option maxRecDepth 10000

/-- The value of a double word. -/
noncomputable def realPair (v : DF) : ℝ := real v.hi + real v.lo

theorem real_rv (w : W) : ((Real32.rv w : ℚ) : ℝ) = real w := by
  unfold Real32.rv real; push_cast; rfl

theorem cast_within {x r : ℚ} (h : Model.Within x r) : |(x:ℝ)| ≤ r := by
  rw [abs_le]
  constructor
  · have := (Rat.cast_le (K := ℝ)).mpr h.1
    push_cast at this; exact this
  · exact_mod_cast h.2

theorem ln2_bounds : 0.6931 < log 2 ∧ log 2 < 0.6932 := by
  have h := abs_le.mp ln2_near
  have a : (0.6931:ℝ) + 1/2^99 < ln2 := by unfold ln2; norm_num
  have b : ln2 + 1/2^99 < 0.6932 := by unfold ln2; norm_num
  constructor <;> linarith [h.1, h.2]

/-- The series of `2^r` on the range that a remainder with a low word can reach. -/
theorem series_near {r : ℝ} (h : |r| ≤ 258/2^15) : |(2:ℝ)^r - poly coeffs r| ≤ 1/2^70 := by
  have l0 : 0 < ln2 := by unfold ln2; norm_num
  have l1 : ln2 ≤ 7/10 := by unfold ln2; norm_num
  have size : |ln2*r| ≤ 7/1000 := by
    rw [abs_mul, abs_of_pos l0]
    calc ln2*|r| ≤ 7/10*(258/2^15) := by gcongr
      _ ≤ _ := by norm_num
  have first : |(2:ℝ)^r - exp (ln2*r)| ≤ 1/2^90 := by
    have e : (2:ℝ)^r = exp (ln2*r)*exp ((log 2 - ln2)*r) := by
      rw [rpow_def_of_pos (by norm_num), ← exp_add]; congr 1; ring
    have small : |(log 2 - ln2)*r| ≤ 1/2^99 := by
      rw [abs_mul]
      calc |log 2 - ln2| * |r| ≤ 1/2^99*1 := by
            gcongr
            · exact ln2_near
            · exact h.trans (by norm_num)
        _ = _ := by ring
    have d := abs_exp_sub_one_le (small.trans (by norm_num))
    have top : exp (ln2*r) ≤ 3 := by
      have a := add_one_le_exp (-(ln2*r))
      have b : exp (ln2*r)*exp (-(ln2*r)) = 1 := by rw [← exp_add]; simp
      have u := (le_abs_self _).trans size
      nlinarith [exp_pos (ln2*r)]
    rw [e, show exp (ln2*r)*exp ((log 2 - ln2)*r) - exp (ln2*r) =
      exp (ln2*r)*(exp ((log 2 - ln2)*r) - 1) by ring, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (ln2*r)*|exp ((log 2 - ln2)*r) - 1| ≤ 3*(2*(1/2^99)) := by
          gcongr
          exact d.trans (by linarith)
      _ ≤ _ := by norm_num
  have second := exp_bound (size.trans (by norm_num)) (show 0 < 9 by norm_num)
  have tail : |ln2*r|^9*((Nat.succ 9 : ℕ)/((Nat.factorial 9 : ℕ)*(9:ℕ)) : ℝ) ≤ 1/2^75 := by
    calc _ ≤ (7/1000:ℝ)^9*((Nat.succ 9 : ℕ)/((Nat.factorial 9 : ℕ)*(9:ℕ)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have pow (i : ℕ) : |r^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^98) : |c*r^i - d*r^i| ≤ 1/2^98 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |r^i| ≤ 1/2^98*1 := by gcongr; exact pow i
      _ = 1/2^98 := by ring
  have t2 := term 2 (c := ln2^2/2) (d := 304523275737434945356972821977/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t3 := term 3 (c := ln2^3/6) (d := 70359816664093944221728970202/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t4 := term 4 (c := ln2^4/24) (d := 12192427136357843501221134698/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t5 := term 5 (c := ln2^5/120) (d := 1690229298749801415833541225/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t6 := term 6 (c := ln2^6/720) (d := 195262945488039724103259212/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t7 := term 7 (c := ln2^7/5040) (d := 19335137161837861274167526/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t8 := term 8 (c := ln2^8/40320) (d := 1675261976183467065016294/2^100)
    (by unfold ln2; norm_num [abs_le])
  have expand : poly coeffs r = 1 + ln2*r + 304523275737434945356972821977/2^100*r^2 +
      70359816664093944221728970202/2^100*r^3 + 12192427136357843501221134698/2^100*r^4 +
      1690229298749801415833541225/2^100*r^5 + 195262945488039724103259212/2^100*r^6 +
      19335137161837861274167526/2^100*r^7 + 1675261976183467065016294/2^100*r^8 := by
    simp only [coeffs, poly, ln2]; push_cast; ring
  have taylor : ∑ m ∈ Finset.range 9, (ln2*r)^m/(m.factorial : ℝ) = 1 + ln2*r + ln2^2/2*r^2 +
      ln2^3/6*r^3 + ln2^4/24*r^4 + ln2^5/120*r^5 + ln2^6/720*r^6 + ln2^7/5040*r^7 +
      ln2^8/40320*r^8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [taylor] at second
  have second := second.trans tail
  rw [expand]
  have small : (1:ℝ)/2^90 + 1/2^75 + 7*(1/2^98) ≤ 1/2^70 := by norm_num
  rw [abs_le] at *
  constructor <;> linarith [first.1, first.2, second.1, second.2, t2.1, t2.2, t3.1, t3.2, t4.1,
    t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2]

/-- The pair against the exact product of the table entry and the series. -/
theorem pair_error {A B P T V E : ℝ} (hE : |A - E| ≤ 1/2^100) (hT : |T - E| ≤ 31/2^54)
    (A0 : 0 ≤ A) (A2 : A ≤ 1.985) (B0 : 0 ≤ B) (B2 : B ≤ 1.0056) (S : |B - P| ≤ 1/2^70)
    (hV : |V - T*P| ≤ 1/2^44) : |V - A*B| ≤ 16.6/2^48 := by
  have T1 : |T - A| ≤ 31/2^54 + 1/2^100 := by
    calc |T - A| = |(T - E) - (A - E)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have T2 : |T| ≤ 2 := by
    have := abs_le.mp T1
    have : (31:ℝ)/2^54 + 1/2^100 ≤ 0.001 := by norm_num
    rw [abs_le]; constructor <;> linarith
  have S : |P - B| ≤ 1/2^70 := by rw [abs_sub_comm]; exact S
  have B3 : |B| ≤ 1.0056 := by rw [abs_of_nonneg B0]; exact B2
  have p1 : |T*(P - B)| ≤ 2*(1/2^70) := by
    rw [abs_mul]; exact mul_le_mul T2 S (abs_nonneg _) (by norm_num)
  have p2 : |(T - A)*B| ≤ (31/2^54 + 1/2^100)*1.0056 := by
    rw [abs_mul]; exact mul_le_mul T1 B3 (abs_nonneg _) (by positivity)
  have num : (1:ℝ)/2^44 + (2*(1/2^70) + (31/2^54 + 1/2^100)*1.0056) ≤ 16.6/2^48 := by norm_num
  calc |V - A*B| = |(V - T*P) + (T*(P - B) + (T - A)*B)| := by congr 1; ring
    _ ≤ |V - T*P| + (|T*(P - B)| + |(T - A)*B|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ _ := by linarith

/-- From an absolute error at `W` to a relative one at `W*C`. -/
theorem relative_error {V W C d : ℝ} (err : |V - W| ≤ 16.6/2^48) (W1 : 0.9945 ≤ W) (d0 : 0 ≤ d)
    (D : |C - 1| ≤ 0.6933*d + 1/2^79) (C1 : 1 - 0.0000001 ≤ C) :
    |V - W*C| ≤ (17/2^48 + 5/7*d)*(W*C) := by
  have C0 : 0 < C := by linarith [show (0:ℝ) < 1 - 0.0000001 by norm_num]
  have Y1 : 0.994 ≤ W*C := by
    calc (0.994:ℝ) ≤ 0.9945*(1 - 0.0000001) := by norm_num
      _ ≤ W*C := by gcongr
  have g : |C-1| ≤ (0.6934*d + 1/2^78)*C := by
    refine D.trans ?_
    have n1 : (0.6933:ℝ) ≤ 0.6934*(1 - 0.0000001) := by norm_num
    have n2 : (1:ℝ)/2^79 ≤ 1/2^78*(1 - 0.0000001) := by norm_num
    have m1 := mul_le_mul_of_nonneg_right n1 d0
    have m2 := mul_le_mul_of_nonneg_left C1 (show (0:ℝ) ≤ 0.6934*d + 1/2^78 by positivity)
    linarith
  have move : |W - W*C| ≤ (0.6934*d + 1/2^78)*(W*C) := by
    rw [show W - W*C = -(W*(C-1)) by ring, abs_neg, abs_mul, abs_of_pos (by linarith)]
    calc W*|C-1| ≤ W*((0.6934*d + 1/2^78)*C) := by gcongr
      _ = _ := by ring
  have a : (16.6:ℝ)/2^48 ≤ 16.9/2^48*(W*C) := by
    have : (16.6:ℝ)/2^48 ≤ 16.9/2^48*0.994 := by norm_num
    exact this.trans (by gcongr)
  have b : 0.6934*d + 1/2^78 + 16.9/2^48 ≤ 17/2^48 + 5/7*d := by
    have : (1:ℝ)/2^78 + 16.9/2^48 ≤ 17/2^48 := by norm_num
    linarith
  have b := mul_le_mul_of_nonneg_right b (show 0 ≤ W*C by linarith)
  calc |V - W*C| = |(V - W) + (W - W*C)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- `2^t` for a small error `t` of the exponent. -/
theorem drift {t d : ℝ} (d0 : 0 ≤ d) (hd : d ≤ 1/2^38) (h : |t| ≤ d + 1/2^80) :
    |(2:ℝ)^t - 1| ≤ 0.6933*d + 1/2^79 := by
  obtain ⟨l1, l2⟩ := ln2_bounds
  have lt : |log 2*t| ≤ 0.6932*d + 1/2^80 := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc log 2*|t| ≤ 0.6932*(d + 1/2^80) := by gcongr
      _ ≤ _ := by linarith [show (0:ℝ) < 1/2^80 by positivity]
  have lt1 : |log 2*t| ≤ 1/2^38 := lt.trans (by
    have : (0.6932:ℝ)*(1/2^38) + 1/2^80 ≤ 1/2^38 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 0.6932 by norm_num)])
  rw [rpow_def_of_pos (by norm_num)]
  have q := abs_exp_sub_one_sub_id_le (lt1.trans (by norm_num))
  have sq : (log 2*t)^2 ≤ 1/2^38*(0.6932*d + 1/2^80) := by
    rw [← sq_abs, sq]
    exact mul_le_mul lt1 lt (abs_nonneg _) (by positivity)
  have : |exp (log 2*t) - 1| ≤ |log 2*t| + (log 2*t)^2 := by
    calc |exp (log 2*t) - 1| = |(exp (log 2*t) - 1 - log 2*t) + log 2*t| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have n1 : (1:ℝ)/2^38*0.6932 ≤ 0.0001 := by norm_num
  have n2 : (1:ℝ)/2^38*(1/2^80) + 1/2^80 ≤ 1/2^79 := by norm_num
  have := mul_le_mul_of_nonneg_right n1 d0
  linarith

/-- The two factors of the result. -/
theorem factor_sizes {r : ℝ} (h : |r| ≤ 258/2^15) :
    0.9945 ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 1.0056 := by
  obtain ⟨l1, l2⟩ := ln2_bounds
  have s : |log 2*r| ≤ 0.0055 := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc log 2*|r| ≤ 0.6932*(258/2^15) := by gcongr
      _ ≤ _ := by norm_num
  have s := abs_le.mp s
  rw [rpow_def_of_pos (by norm_num)]
  constructor
  · linarith [add_one_le_exp (log 2*r)]
  · have a := add_one_le_exp (-(log 2*r))
    have b : exp (log 2*r)*exp (-(log 2*r)) = 1 := by rw [← exp_add]; simp
    have p := exp_pos (log 2*r)
    have c : exp (log 2*r)*0.9945 ≤ 1 := by
      rw [← b]; gcongr; linarith
    linarith

/-- **`2^y` from its parts.** `y` is a real number within `2^-80` of the rational `x`. The pair is
within `17/2^48 + 5/7*d` of `2^y / 2^k`, relative to that number. -/
theorem power_real {x d : ℚ} {v : DF} {k : W} (h : Power x d v k) (d0 : 0 ≤ d) (hd : d ≤ 1/2^38)
    {y : ℝ} (near : |y - x| ≤ 1/2^80) :
    |realPair v - (2:ℝ)^y*(2:ℝ)^(-k.toInt)| ≤ (17/2^48 + 5/7*d)*((2:ℝ)^y*(2:ℝ)^(-k.toInt)) ∧
      0.98 ≤ (2:ℝ)^y*(2:ℝ)^(-k.toInt) ∧ (2:ℝ)^y*(2:ℝ)^(-k.toInt) ≤ 2.02 := by
  obtain ⟨-, n, r, T, -, hk, hx, hr, hT, hV⟩ := h
  have hx := cast_within hx
  have hr := cast_within hr
  have hT := cast_within hT
  have hV := cast_within hV
  push_cast at hx hr hT hV
  rw [real_rv, real_rv, poly_cast] at hV
  have hd : (d:ℝ) ≤ 1/2^38 := by
    have := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at this; exact this
  have d0 : (0:ℝ) ≤ d := by exact_mod_cast d0
  have j64 : (n%64).toNat < 64 := by omega
  have E := entry_near j64
  have Esize := (Exp2.entry_size j64).1
  have Etop := (Exp2.entry_size j64).2.2
  have nj : (n:ℝ) = 64*(k.toInt:ℝ) + ((n%64).toNat : ℝ) := by
    rw [hk]; exact_mod_cast (by omega : n = 64*(n/64) + ((n%64).toNat : ℤ))
  generalize (n%64).toNat = j at *
  generalize k.toInt = K at *
  -- `y` is the exponent, the table index, the remainder and an error `t`.
  set t : ℝ := y - n/64 - r with ht
  have t1 : |t| ≤ d + 1/2^80 := by
    calc |t| = |(y - x) + (x - n/64 - r)| := by rw [ht]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have split : (2:ℝ)^y*(2:ℝ)^(-K) = (2:ℝ)^((j:ℝ)/64)*2^(r:ℝ)*2^t := by
    rw [← rpow_intCast, ← rpow_add (by norm_num), ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
    congr 1
    rw [ht, nj]; push_cast; ring
  rw [split]
  have S := series_near hr
  obtain ⟨R1, R2⟩ := factor_sizes hr
  have A1 : (1:ℝ) ≤ (2:ℝ)^((j:ℝ)/64) := one_le_rpow (by norm_num) (by positivity)
  have A2 : (2:ℝ)^((j:ℝ)/64) ≤ 1.985 := by
    have e : (entry j : ℝ)/2^100 ≤ 256/129 := by
      have : (129:ℝ)*entry j ≤ 256*2^100 := by exact_mod_cast Etop
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have := (abs_le.mp E).2
    have : (256:ℝ)/129 + 1/2^100 ≤ 1.985 := by norm_num
    linarith
  have D := drift d0 hd t1
  clear_value t
  generalize (2:ℝ)^((j:ℝ)/64) = A at *
  generalize (2:ℝ)^(r:ℝ) = B at *
  generalize (2:ℝ)^t = C at *
  generalize poly coeffs (r:ℝ) = P at *
  have err := pair_error E hT (by linarith) A2 (by linarith) R2 S hV
  have D' := abs_le.mp D
  have Dtop : (0.6933:ℝ)*d + 1/2^79 ≤ 0.0000001 := by
    have : (0.6933:ℝ)*(1/2^38) + 1/2^79 ≤ 0.0000001 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 0.6933 by norm_num)]
  have W1 : 0.9945 ≤ A*B := by
    calc (0.9945:ℝ) = 1*0.9945 := by norm_num
      _ ≤ A*B := by gcongr
  have W2 : A*B ≤ 1.985*1.0056 := by gcongr
  have C1 : 1 - 0.0000001 ≤ C := by linarith [D'.1]
  have C2 : C ≤ 1 + 0.0000001 := by linarith [D'.2]
  have C0 : 0 ≤ C := by linarith [show (0:ℝ) < 1 - 0.0000001 by norm_num]
  refine ⟨relative_error err W1 d0 D C1, ?_, ?_⟩
  · calc (0.98:ℝ) ≤ 0.9945*(1 - 0.0000001) := by norm_num
      _ ≤ A*B*C := by gcongr
  · calc A*B*C ≤ (1.985*1.0056)*(1 + 0.0000001) := by gcongr
      _ ≤ _ := by norm_num

/-- `1/ln 2` as the core multiplies by it. -/
theorem rate_near : |1/log 2 - (rate:ℝ)/2^100| ≤ 1/2^97 := by
  have h := abs_le.mp ln2_near
  obtain ⟨l1, l2⟩ := ln2_bounds
  have p : 0 < log 2 := by linarith
  have e : 1/log 2 - (rate:ℝ)/2^100 = (1 - log 2*((rate:ℝ)/2^100))/log 2 := by field_simp
  have n1 : 1 - (ln2 + 1/2^99)*((rate:ℝ)/2^100) ≥ -(1/2^97*0.6931) := by
    unfold ln2 rate; norm_num
  have n2 : 1 - (ln2 - 1/2^99)*((rate:ℝ)/2^100) ≤ 1/2^97*0.6931 := by
    unfold ln2 rate; norm_num
  have q : (0:ℝ) ≤ (rate:ℝ)/2^100 := by positivity
  have m1 := mul_le_mul_of_nonneg_right (show log 2 ≤ ln2 + 1/2^99 by linarith) q
  have m2 := mul_le_mul_of_nonneg_right (show ln2 - 1/2^99 ≤ log 2 by linarith) q
  have m3 : (1:ℝ)/2^97*0.6931 ≤ 1/2^97*log 2 := by gcongr
  rw [e, abs_le, le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith

theorem real_bound {w : W} {e : ℕ} (h : (val w).natAbs ≤ 2^(149+e)) : |real w| ≤ 2^e := by
  have : |(val w : ℝ)| ≤ 2^(149+e) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
  unfold real
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity), ← pow_add,
    Nat.add_comm e]
  exact this

/-- **The core of the exponentials.** For an argument of at most `2^e ≤ 128`, `(v, k) =
asif_exp_df_scaled a` is a normalized pair and an exponent with
`v.hi + v.lo = exp(a.hi + a.lo) / 2^k * (1 + d)`, `|d| ≤ (17 + 5*2^e)/2^48`. The scaled value is
between 0.98 and 2.02. -/
theorem exp_core {a : DF} {e : ℕ} (h : Valid a e) :
    let (v, k) := asif_exp_df_scaled a
    Pair v.hi v.lo ∧ k.toInt.natAbs ≤ 512 ∧
      |realPair v - exp (realPair a)*(2:ℝ)^(-k.toInt)| ≤
        (17 + 5*2^e)/2^48*(exp (realPair a)*(2:ℝ)^(-k.toInt)) ∧
      0.98 ≤ exp (realPair a)*(2:ℝ)^(-k.toInt) ∧ exp (realPair a)*(2:ℝ)^(-k.toInt) ≤ 2.02 := by
  have p := core_words h
  generalize asif_exp_df_scaled a = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at p ⊢
  have pk : k.toInt.natAbs ≤ 512 := by
    obtain ⟨n, -, -, hn, hk, -⟩ := p.parts
    omega
  have top : (2:ℚ)^e ≤ 2^7 := by
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) h.top
  have size : |realPair a| ≤ 2^8 := by
    have h1 := real_bound h.size
    have h2 : |real a.lo| ≤ 2^e := by
      refine real_bound (Nat.le_trans ?_ h.size)
      have := h.ratio; omega
    have t : (2:ℝ)^e ≤ 2^7 := by exact_mod_cast top
    calc |realPair a| ≤ |real a.hi| + |real a.lo| := abs_add_le _ _
      _ ≤ 2^7 + 2^7 := by linarith
      _ = _ := by norm_num
  have near : |realPair a/log 2 - (((Real32.rv a.hi + Real32.rv a.lo)*((rate:ℚ)/2^100) : ℚ) : ℝ)| ≤
      1/2^80 := by
    push_cast
    rw [real_rv, real_rv, show realPair a/log 2 - (real a.hi + real a.lo)*((rate:ℝ)/2^100) =
      realPair a*(1/log 2 - (rate:ℝ)/2^100) by unfold realPair; ring, abs_mul]
    calc |realPair a| * |1/log 2 - (rate:ℝ)/2^100| ≤ 2^8*(1/2^97) := by
          gcongr; exact rate_near
      _ ≤ _ := by norm_num
  have two : (2:ℝ)^(realPair a/log 2) = exp (realPair a) := by
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    have := ln2_bounds.1
    field_simp
  have r := power_real p (by positivity) (by
    calc (7*2^e/2^48 : ℚ) ≤ 7*2^7/2^48 := by gcongr
      _ ≤ _ := by norm_num) near
  rw [two] at r
  refine ⟨p.pair, pk, ?_, r.2⟩
  have c : (17:ℝ)/2^48 + 5/7*((7*2^e/2^48 : ℚ) : ℝ) = (17 + 5*2^e)/2^48 := by push_cast; ring
  rw [c] at r
  exact r.1

/-! Rounding a scaled pair, and a real number near it. -/

/-- The last step of the math core rounds `(h + l) * 2^k`. -/
theorem nearest_scaled {h l k : W} (p : Pair h l) (lo : 2^147 ≤ val h + val l)
    (hi : val h + val l ≤ 2^151) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    Nearest (realPair ⟨h, l⟩*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 ⟨h, l⟩ k) := by
  have y := scale_near (p := k.toInt.toNat) (q := (-k.toInt).toNat) p.hi p.lo p.sum lo hi
    (by omega) k1 k2
  have N : (((val h + val l).natAbs : ℕ) : ℝ) = val h + val l := by
    have : (((val h + val l).natAbs : ℕ) : ℤ) = val h + val l := by omega
    have := congrArg (Int.cast (R := ℝ)) this
    rw [Int.cast_natCast, Int.cast_add] at this
    exact this
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [y, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1
  · rw [round_cut (g := 0) y hi, e]
    generalize k.toInt.toNat = p
    generalize (-k.toInt).toNat = q
    have S : (0:ℝ) < 2^200*2^q := by positivity
    have a : cut i = ((mid i*2^(q+50+8*0) : ℕ) : ℝ)/(2^200*2^q) := by
      unfold cut; push_cast
      rw [show q+50+8*0 = q+50 by omega, pow_add, show (2:ℝ)^200 = 2^150*2^50 by norm_num]
      field_simp
    have b : realPair ⟨h, l⟩*(2^p/2^q) = (((val h + val l).natAbs*2^(51+8*0)*2^p : ℕ) : ℝ)/(2^200*2^q) := by
      rw [Nat.cast_mul, Nat.cast_mul, N]
      unfold realPair real; push_cast
      rw [show (2:ℝ)^200 = 2^149*2251799813685248 by norm_num]
      field_simp
    rw [a, b, div_lt_div_iff_of_pos_right S, div_left_inj₀ S.ne', Nat.cast_lt, Nat.cast_inj]

/-- Half the spacing of the words between `2^K` and `2^(K+1)`, relative to `2^K`. -/
noncomputable def half (K : ℤ) : ℝ := (2:ℝ)^((gapOf K : ℤ) - 548)

/-- The midpoints near `2^K ≤ v ≤ 2^(K+1)` are the odd multiples of `half K`. -/
theorem cut_shape (K : ℤ) (i : ℕ) :
    (∃ z : ℤ, z % 2 = 1 ∧ (z % 4 = 3 ↔ i % 2 = 1) ∧ cut i = 2^K*(z*half K)) ∨
      cut i ≤ 2^K*(1 - 1/2^25) ∨ 2^K*(2*(1 + 1/2^24)) ≤ cut i := by
  obtain ⟨M, E, em, m24, par, m23⟩ := mid_spec i
  have c : cut i = ((2*M+1 : ℕ) : ℝ)*(2:ℝ)^((E:ℤ) - 150) := by
    unfold cut
    rw [em, zpow_sub₀ (by norm_num)]; push_cast; norm_num; ring
  have two : (1:ℝ) ≤ 2 := by norm_num
  have up {a b : ℤ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b := zpow_le_zpow_right₀ two h
  have g : K + ((gapOf K : ℤ) - 548) = max (K-24) (-150) := by unfold gapOf; omega
  rcases lt_trichotomy ((E:ℤ) - 150) (max (K-24) (-150)) with lt | eq | gt
  · right; left
    have : (E:ℤ) - 150 ≤ K - 25 := by omega
    have m : ((2*M+1 : ℕ) : ℝ) ≤ 2^25 - 1 := by
      have : 2*M+1+1 ≤ 2^25 := by omega
      have : ((2*M+1+1 : ℕ) : ℝ) ≤ ((2^25 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    calc cut i ≤ (2^25 - 1)*(2:ℝ)^(K-25) := by
          rw [c]; exact mul_le_mul m (up this) (by positivity) (by norm_num)
      _ = _ := by rw [zpow_sub₀ (by norm_num)]; norm_num; ring
  · left
    refine ⟨2*M+1, by omega, by omega, ?_⟩
    rw [c, eq, ← g, zpow_add₀ (by norm_num)]
    unfold half; push_cast; ring
  · right; right
    have : K - 23 ≤ (E:ℤ) - 150 := by omega
    have m : (2:ℝ)^24 + 1 ≤ ((2*M+1 : ℕ) : ℝ) := by
      have : 2^24+1 ≤ 2*M+1 := by rcases m23 with z | z <;> omega
      exact_mod_cast this
    calc _ = (2^24+1)*(2:ℝ)^(K-23) := by rw [zpow_sub₀ (by norm_num)]; norm_num; ring
      _ ≤ _ := by rw [c]; exact mul_le_mul m (up this) (by positivity) (by positivity)

/-- `w` and `U` lie on the same side of `m`. For a tie `U = m`, the even neighbor of the odd
multiple `z` decides. -/
def SameSide (U w m : ℝ) (z : ℤ) : Prop :=
  (m < U ∧ m < w) ∨ (U < m ∧ w < m) ∨ (U = m ∧ ((z % 4 = 3 ∧ m < w) ∨ (z % 4 = 1 ∧ w < m)))

/-- If the computed value and the exact one lie between the same midpoints, the computed result is
the correct one. -/
theorem nearest_of_sides {K : ℤ} {U w : ℝ} {y : BitVec 32} (h : Nearest (2^K*U) y)
    (u1 : 1 - 1/2^26 ≤ U) (u2 : U ≤ 2*(1 + 1/2^26)) (w1 : 1 - 1/2^26 ≤ w) (w2 : w ≤ 2*(1 + 1/2^26))
    (sides : ∀ z : ℤ, z % 2 = 1 → SameSide U w (z*half K) z) : Nearest (2^K*w) y := by
  refine ⟨h.1, fun i hi => (h.2 i hi).trans ?_⟩
  have P : (0:ℝ) < 2^K := by positivity
  have n1 : (1:ℝ) - 1/2^25 < 1 - 1/2^26 := by norm_num
  have n2 : (2:ℝ)*(1 + 1/2^26) < 2*(1 + 1/2^24) := by norm_num
  have lt {a b : ℝ} (h : a < b) : (2:ℝ)^K*a < 2^K*b := mul_lt_mul_of_pos_left h P
  rcases cut_shape K i with ⟨z, odd, tie, e⟩ | low | high
  · rw [e]
    rcases sides z odd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, ⟨m, b⟩ | ⟨m, b⟩⟩
    · exact ⟨fun _ => .inl (lt b), fun _ => .inl (lt a)⟩
    · have a := lt a
      have b := lt b
      constructor <;> rintro (c | c)
      · linarith
      · linarith [c.1]
      · linarith
      · linarith [c.1]
    · exact ⟨fun _ => .inl (lt b), fun _ => .inr ⟨by rw [a], tie.mp m⟩⟩
    · have b := lt b
      have o : ¬ i % 2 = 1 := fun o => by have := tie.mpr o; omega
      rw [a]
      constructor <;> rintro (c | c)
      · exact absurd c (lt_irrefl _)
      · exact absurd c.2 o
      · linarith
      · exact absurd c.2 o
  · have a := lt (n1.trans_le u1)
    have b := lt (n1.trans_le w1)
    exact ⟨fun _ => .inl (low.trans_lt b), fun _ => .inl (low.trans_lt a)⟩
  · have a := lt (u2.trans_lt n2)
    have b := lt (w2.trans_lt n2)
    constructor <;> rintro (c | c)
    · linarith
    · linarith [c.1]
    · linarith
    · linarith [c.1]

end AsIfReal
