import AsIfReal.Log2
import AsIf.MathCore.Log2p1Main

/-!
The polynomial of the main branch of `log2p1f` against `log2 (1 + x)`. The reduced argument of the pair `1 + x`
is at most `77/2^13 + 2^-24`, a little more than the one of `log2f`.
-/

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIfReal.Log
open AsIf.Log2p1 (inMain huge onePlus hiOf pairOf downWord mainTarget main_split)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace AsIfReal.Log2p1

/-- The first eleven terms of `log (1+z)`, for the reduced argument of a pair. -/
theorem log_series' {z : ℝ} (h : |z| ≤ 77/2^13 + 1/2^24) :
    |log (1+z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11)| ≤
      1/2^80*(3/5) := by
  have s := abs_log_sub_add_sum_range_le (show |-z| < 1 by
    rw [abs_neg]; exact h.trans_lt (by norm_num)) 11
  rw [abs_neg, sub_neg_eq_add] at s
  have t : |z|^(11+1)/(1-|z|) ≤ 1/2^80*(3/5) := by
    calc _ ≤ (77/2^13 + 1/2^24:ℝ)^(11+1)/(1-(77/2^13 + 1/2^24)) := by gcongr
      _ ≤ _ := by norm_num
  have e : ∑ i ∈ Finset.range 11, (-z)^(i+1)/((i:ℝ)+1) =
      -(z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  rw [show log (1+z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) =
    -(z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) + log (1+z) by ring]
  exact s.trans t

/-- The polynomial of `log2f` for the reduced argument of a pair. -/
theorem poly_near {z : ℝ} (h : |z| ≤ 77/2^13 + 1/2^24) :
    |log (1+z)*(1/log 2) - poly AsIf.Log2.coeffs z| ≤ 1/2^80*(9/10) := by
  have q := AsIfReal.Log2.inverse_near
  have pow (i : ℕ) : |z^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^96) : |c*z^i - d*z^i| ≤ 1/2^96 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |z^i| ≤ 1/2^96*1 := by gcongr; exact pow i
      _ = 1/2^96 := by ring
  have t1 := term 1 (c := (1/log 2)/1) (d := 1828833234529184422442202814989/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t2 := term 2 (c := -(1/log 2)/2) (d := -914416617264592211221101407495/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t3 := term 3 (c := (1/log 2)/3) (d := 609611078176394807480734271663/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t4 := term 4 (c := -(1/log 2)/4) (d := -457208308632296105610550703747/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t5 := term 5 (c := (1/log 2)/5) (d := 365766646905836884488440562998/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t6 := term 6 (c := -(1/log 2)/6) (d := -304805539088197403740367135832/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t7 := term 7 (c := (1/log 2)/7) (d := 261261890647026346063171830713/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t8 := term 8 (c := -(1/log 2)/8) (d := -228604154316148052805275351874/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t9 := term 9 (c := (1/log 2)/9) (d := 203203692725464935826911423888/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t10 := term 10 (c := -(1/log 2)/10) (d := -182883323452918442244220281499/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t11 := term 11 (c := (1/log 2)/11) (d := 166257566775380402040200255908/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have s := log_series' h
  have expand : poly AsIf.Log2.coeffs z = 1828833234529184422442202814989/2^100*z^1 +
      (-914416617264592211221101407495)/2^100*z^2 +
      609611078176394807480734271663/2^100*z^3 + (-457208308632296105610550703747)/2^100*z^4
      + 365766646905836884488440562998/2^100*z^5 +
      (-304805539088197403740367135832)/2^100*z^6 + 261261890647026346063171830713/2^100*z^7
      + (-228604154316148052805275351874)/2^100*z^8 +
      203203692725464935826911423888/2^100*z^9 +
      (-182883323452918442244220281499)/2^100*z^10 +
      166257566775380402040200255908/2^100*z^11 := by
    simp only [AsIf.Log2.coeffs, poly]; push_cast; ring
  have first : |log (1+z)*(1/log 2) - ((1/log 2)/1*z^1 + -(1/log 2)/2*z^2 + (1/log 2)/3*z^3 + -(1/log 2)/4*z^4 +
      (1/log 2)/5*z^5 + -(1/log 2)/6*z^6 + (1/log 2)/7*z^7 + -(1/log 2)/8*z^8 + (1/log 2)/9*z^9 +
      -(1/log 2)/10*z^10 + (1/log 2)/11*z^11)| ≤ 1/2^80*(3/5)*(1000/693) := by
    rw [show log (1+z)*(1/log 2) - ((1/log 2)/1*z^1 + -(1/log 2)/2*z^2 + (1/log 2)/3*z^3 + -(1/log 2)/4*z^4 +
      (1/log 2)/5*z^5 + -(1/log 2)/6*z^6 + (1/log 2)/7*z^7 + -(1/log 2)/8*z^8 + (1/log 2)/9*z^9 +
      -(1/log 2)/10*z^10 + (1/log 2)/11*z^11) =
      (log (1+z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11))*
        (1/log 2) by ring, abs_mul]
    gcongr
    have l := AsIfReal.Log2.log2_low
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [expand]
  have small : (1:ℝ)/2^80*(3/5)*(1000/693) + 11*(1/2^96) ≤ 1/2^80*(9/10) := by norm_num
  clear s expand h q
  rw [abs_le] at *
  constructor <;> linarith [first.1, first.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1,
    t6.2, t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2, t11.1, t11.2]

theorem series_real (l : List ℤ) (x : ℚ) : ((AsIf.LogTools.series l x : ℚ) : ℝ) = poly l x := by
  induction l with
  | nil => simp [AsIf.LogTools.series, poly]
  | cons c l ih => simp only [AsIf.LogTools.series, poly]; push_cast; rw [ih]

theorem ser_near (Z : ℤ) :
    |(AsIf.Log2p1.serInt Z : ℝ) - 2^448*poly AsIf.Log2.coeffs ((Z:ℝ)/2^157)| ≤ 1 := by
  obtain ⟨a, b⟩ := AsIf.Log2p1.serInt_near Z
  have a := (Rat.cast_le (K := ℝ)).mpr a
  have b := (Rat.cast_le (K := ℝ)).mpr b
  simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_sub, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, series_real, Rat.cast_div] at a b
  rw [abs_le]
  exact ⟨a, b⟩

/-- The exact polynomial of a significand `1 + m/2^23`, a low word `v/2^149` and an exponent `E`. -/
theorem poly_target {j m : ℕ} {v E : ℤ} (hj : j = (m+2^16)/2^17) (hm : m < 2^23) (hv : |(v:ℝ)| ≤ 2^125) :
    |(logb 2 ((((2^23+m : ℕ) : ℝ)*2^126 + v)/2^149) + E)*2^448 - (AsIf.Log2p1.target j m v E : ℝ)| ≤
      (1/2^80*(9/10) + 1/2^96)*2^448 + 1 := by
  have j65 : j < 65 := by omega
  have near := AsIf.Log2.near_center (m := m) j65 (by unfold AsIf.Log2.cellLo; omega)
    (by unfold AsIf.Log2.cellHi; omega)
  have tab := AsIfReal.Log2.table2_near j65
  obtain ⟨I1, I2⟩ := reciprocal_range j j65
  unfold AsIf.Log2p1.target AsIf.Log2p1.zArg
  generalize AsIf.Log2.table.getD j 0 = t at *
  generalize AsIf.Log2.reciprocals.getD j 0 = I at *
  generalize hZ : ((((2^23+m : ℕ) : ℤ)*2^126 + v)*((I : ℕ) : ℤ) - 2^157 : ℤ) = Z
  have ser := ser_near Z
  have I0 : (0:ℝ) < I := by exact_mod_cast (by omega : 0 < I)
  have I2' : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have I0' : (I:ℝ) ≠ 0 := I0.ne'
  have hz : (Z:ℝ) = (((2^23+m : ℕ) : ℝ)*2^126 + v)*I - 2^157 := by rw [← hZ]; push_cast; ring
  generalize hzz : (Z:ℝ)/2^157 = z at ser
  have zz : z = (((2^23+m : ℕ) : ℝ)*I - 2^31)/2^31 + v*I/2^157 := by
    rw [← hzz, hz]; field_simp; ring
  have near' : |((2^23+m : ℕ) : ℝ)*I - 2^31| ≤ 77*2^18 := by
    have h1 : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 := by rw [Int.abs_eq_natAbs]; exact_mod_cast near
    have h2 : |(((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ) : ℝ)| ≤ 77*2^18 := by exact_mod_cast h1
    push_cast at h2 ⊢
    rw [show (2:ℝ)^31 = 2147483648 by norm_num]
    exact h2
  have small : |z| ≤ 77/2^13 + 1/2^24 := by
    rw [zz]
    have a : |(((2^23+m : ℕ) : ℝ)*I - 2^31)/2^31| ≤ 77/2^13 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^31), div_le_iff₀ (by positivity)]
      exact near'.trans (by norm_num)
    have b : |(v:ℝ)*I/2^157| ≤ 1/2^24 := by
      rw [abs_div, abs_mul, abs_of_pos I0, abs_of_pos (by positivity : (0:ℝ) < 2^157), div_le_iff₀ (by positivity)]
      calc |(v:ℝ)| * I ≤ 2^125*256 := mul_le_mul hv I2' I0.le (by positivity)
        _ = 1/2^24*2^157 := by norm_num
    exact (abs_add_le _ _).trans (add_le_add a b)
  have z1 : 0 < 1 + z := by
    have := (abs_le.mp small).1
    have : (77/2^13 + 1/2^24 : ℝ) < 1 := by norm_num
    linarith
  have split : (((2^23+m : ℕ) : ℝ)*2^126 + v)/2^149 = (1+z)/((I:ℝ)/256) := by
    rw [← hzz, hz]; field_simp; ring
  have val : logb 2 ((((2^23+m : ℕ) : ℝ)*2^126 + v)/2^149) =
      log (1+z)*(1/log 2) + -log ((I:ℝ)/256)*(1/log 2) := by
    rw [split, logb, log_div z1.ne' (by positivity)]
    ring
  have p := poly_near small
  have c1 : ((t*2^348 : ℤ) : ℝ) = t*2^348 := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have c2 : ((E*2^448 : ℤ) : ℝ) = E*2^448 := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [val, Int.cast_add, Int.cast_add, c1, c2]
  generalize log (1+z)*(1/log 2) = A at *
  generalize -log ((I:ℝ)/256)*(1/log 2) = B at *
  generalize poly AsIf.Log2.coeffs z = S at *
  generalize ((AsIf.Log2p1.serInt Z : ℤ) : ℝ) = R at *
  have e1 : (A + B + E)*2^448 - (t*2^348 + R + E*2^448) = (A - S)*2^448 + (B - t/2^100)*2^448 + (2^448*S - R) := by
    ring
  rw [e1]
  have q1 : |(A - S)*2^448| ≤ 1/2^80*(9/10)*2^448 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^448)]; gcongr
  have q2 : |(B - t/2^100)*2^448| ≤ 1/2^96*2^448 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^448)]; gcongr
  have q3 : |2^448*S - R| ≤ 1 := by rw [abs_sub_comm]; exact ser
  have s1 := abs_add_le ((A - S)*2^448 + (B - t/2^100)*2^448) (2^448*S - R)
  have s2 := abs_add_le ((A - S)*2^448) ((B - t/2^100)*2^448)
  have e2 : (1/2^80*(9/10) + 1/2^96 : ℝ)*2^448 + 1 = 1/2^80*(9/10)*2^448 + 1/2^96*2^448 + 1 := by ring
  rw [e2]
  exact s1.trans (add_le_add (s2.trans (add_le_add q1 q2)) q3)

/-- The pair `1 + x` of the main branch: `y.hi = (1 + m/2^23)*2^E`, and the low word scaled by `2^-E`. -/
theorem pair_value {x : W} (hx : inMain x) :
    (onePlus x : ℝ)/2^149 = (((2^23 + (hiOf x).toNat % 2^23 : ℕ) : ℝ)*2^126 +
      val (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127))))/2^149*
        2^((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127) ∧
    |(val (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127))) : ℝ)| ≤ 2^125 ∧
    103 ≤ (hiOf x).toNat/2^23 ∧ (hiOf x).toNat/2^23 ≤ 254 ∧
    val (hiOf x) = ((2^23 + (hiOf x).toNat % 2^23 : ℕ) : ℤ)*2^((hiOf x).toNat/2^23 - 1) ∧
    |(2^149 + val x) - val (hiOf x)| ≤ 2^((hiOf x).toNat/2^23 - 2) := by
  have sp := main_split hx
  generalize fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127)) = l at sp ⊢
  have ex := sp.exact
  have sm := sp.small
  have c1 := sp.lo
  have c2 := sp.hi
  have vh := sp.vhi
  clear sp
  have hg : huge x = true → (hiOf x = x ∧ onePlus x = val x) := fun h => by
    unfold hiOf onePlus; rw [h]; exact ⟨rfl, rfl⟩
  have ng : huge x = false → onePlus x = 2^149 + val x := fun h => by unfold onePlus; rw [h]; rfl
  have hx' := hx
  unfold inMain at hx'
  have hb : huge x = true → x.toNat / 2^23 = 254 := fun h => by
    rw [AsIf.Log2p1.huge_iff] at h; simp only [decide_eq_true_eq] at h; omega
  generalize hc : (hiOf x).toNat = c at *
  generalize hk : c/2^23 = k at *
  generalize hm : c % 2^23 = m at *
  have k1 : 103 ≤ k := by omega
  have k2 : k ≤ 254 := by omega
  have m23 : m < 2^23 := by omega
  refine ⟨?_, ?_, k1, k2, vh, ?_⟩
  · have e1 : ((val l : ℤ) : ℝ)*2^149 = ((onePlus x : ℝ) - val (hiOf x))*2^(276-k) := by exact_mod_cast ex
    obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 2^(k-1) := ⟨_, rfl⟩
    have e2 : ((val (hiOf x) : ℤ) : ℝ) = ((2^23+m : ℕ) : ℝ)*K1 := by rw [vh, hK1]; push_cast; ring
    have p1 : (2:ℝ)^(276-k)*2^k = 2^276 := by rw [← pow_add]; congr 1; omega
    have p2 : K1*2 = 2^k := by rw [hK1, ← pow_succ]; congr 1; omega
    rw [e2] at e1
    have z : (2:ℝ)^(((k:ℕ):ℤ) - 127) = 2^k/2^127 := by rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
    rw [z]
    generalize (2:ℝ)^(276-k) = P at *
    generalize (2:ℝ)^k = K at *
    have e3 : ((onePlus x : ℝ) - ((2^23+m : ℕ) : ℝ)*K1)*2^276 = (val l : ℝ)*2^149*K := by
      rw [← p1]; linear_combination (-K)*e1
    linear_combination (1/2^425 : ℝ)*e3 + (((2^23+m : ℕ) : ℝ)/2^150)*p2
  · have : |val l| ≤ (2^125 : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast sm
    exact_mod_cast this
  · cases h : huge x
    · rw [ng h] at ex
      have q : (2:ℤ)^(276-k)*2^(k-2) = 2^274 := by rw [← pow_add]; congr 1; omega
      have p : (0:ℤ) < 2^(276-k) := by positivity
      have a : |val l * 2^149| ≤ 2^125*2^149 := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^149)]
        exact mul_le_mul_of_nonneg_right (by rw [Int.abs_eq_natAbs]; exact_mod_cast sm) (by positivity)
      rw [ex, abs_mul, abs_of_pos p] at a
      by_contra n
      have := mul_lt_mul_of_pos_right (not_le.mp n) p
      rw [mul_comm, q] at this
      have e : (2:ℤ)^125*2^149 = 2^274 := by norm_num
      linarith
    · obtain ⟨h1, h2⟩ := hg h
      have k' : k = 254 := by rw [← hk, ← hc, h1]; exact hb h
      rw [h1, k']
      have : (2:ℤ)^149 ≤ 2^(254-2) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [show 2^149 + val x - val x = (2:ℤ)^149 by ring, abs_of_pos (by positivity)]
      exact this

/-- `log2 (1 + x)` against the polynomial of the main branch, for `x` and not `1 + x` from `2^127` on. -/
theorem target_near {x : W} (hx : inMain x) :
    |logb 2 (1 + real x)*2^448 - (mainTarget x : ℝ)| ≤ 2^368 := by
  obtain ⟨pv, sm, k1, k2, -, -⟩ := pair_value hx
  have pt := poly_target (j := ((hiOf x).toNat % 2^23 + 2^16)/2^17) (E := ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127))
    rfl (Nat.mod_lt _ (by norm_num)) sm
  unfold mainTarget
  generalize ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127) = E at *
  generalize val (fmul (pairOf x).lo (downWord E)) = v at *
  generalize (hiOf x).toNat % 2^23 = m at *
  generalize (((2^23 + m : ℕ) : ℝ)*2^126 + v)/2^149 = y at *
  have hx' := hx
  unfold inMain at hx'
  obtain ⟨c1, c2, c3⟩ := val_code x
  -- The argument of the C function, `1 + x` or `x`.
  have o0 : (0:ℝ) < (onePlus x : ℝ)/2^149 := by
    have : 0 < onePlus x := by
      have s1 : value AsIf.EFT.Lane.F.n 0x3e000000 < value AsIf.EFT.Lane.F.n (x.toNat % 2^31) :=
        value_strict (by omega)
      rw [show value AsIf.EFT.Lane.F.n 0x3e000000 = 2^146 by decide +kernel] at s1
      rcases hx' with h | h
      · have v := c2 (by omega)
        unfold onePlus
        cases huge x
        · show 0 < 2^149 + val x; omega
        · show 0 < val x; omega
      · have s3 : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) ≤ value AsIf.EFT.Lane.F.n 0x3f7fffff :=
          value_le.mpr (by omega)
        rw [show value AsIf.EFT.Lane.F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel] at s3
        have v := c3 (by omega)
        have ng : huge x = false := by
          rw [AsIf.Log2p1.huge_iff]; simp only [decide_eq_false_iff_not]; omega
        unfold onePlus
        rw [ng]
        show 0 < 2^149 + val x
        omega
    exact div_pos (by exact_mod_cast this) (by positivity)
  have y0 : 0 < y := by
    rw [pv] at o0
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity : (0:ℝ) ≤ 2^E)
    linarith
  have l2 : log 2 ≠ 0 := by have := AsIfReal.Log2.log2_low; intro h; rw [h] at this; norm_num at this
  have lb : logb 2 ((onePlus x : ℝ)/2^149) = logb 2 y + E := by
    rw [pv, logb, log_mul y0.ne' (by positivity), log_zpow, logb, add_div, mul_div_assoc, div_self l2, mul_one]
  rw [← lb] at pt
  -- `1 + x` and the argument.
  have arg : |logb 2 (1 + real x) - logb 2 ((onePlus x : ℝ)/2^149)| ≤ 1/2^126 := by
    cases h : huge x
    · have : (onePlus x : ℝ)/2^149 = 1 + real x := by
        unfold onePlus real
        rw [h, Bool.cond_false, Int.cast_add, Int.cast_pow, Int.cast_ofNat, add_div, div_self (by positivity)]
      rw [this, _root_.sub_self, abs_zero]; positivity
    · have e : (onePlus x : ℝ)/2^149 = real x := by unfold onePlus real; rw [h, Bool.cond_true]
      rw [e]
      have big : (2:ℝ)^127 ≤ real x := by
        rw [AsIf.Log2p1.huge_iff] at h
        simp only [decide_eq_true_eq] at h
        have v1 : value AsIf.EFT.Lane.F.n 0x7f000000 ≤ value AsIf.EFT.Lane.F.n (x.toNat % 2^31) := value_le.mpr h
        rw [show value AsIf.EFT.Lane.F.n 0x7f000000 = 2^276 by decide +kernel] at v1
        have v2 := c2 (by omega)
        have : (2:ℤ)^276 ≤ val x := by omega
        have : (2:ℝ)^276 ≤ val x := by exact_mod_cast this
        unfold real
        rw [le_div_iff₀ (by positivity)]
        calc (2:ℝ)^127*2^149 = 2^276 := by norm_num
          _ ≤ _ := this
      have r0 : (0:ℝ) < real x := lt_of_lt_of_le (by positivity) big
      have d : logb 2 (1 + real x) - logb 2 (real x) = log (1 + 1/real x)/log 2 := by
        rw [logb, logb, ← sub_div, ← log_div (ne_of_gt (by linarith)) r0.ne']
        congr 2
        rw [add_div, div_self r0.ne', add_comm]
      rw [d]
      have ir : 0 < 1/real x := one_div_pos.mpr r0
      have u : 0 ≤ log (1 + 1/real x) := log_nonneg (by linarith)
      have u2 : log (1 + 1/real x) ≤ 1/2^127 := by
        have := log_le_sub_one_of_pos (show 0 < 1 + 1/real x by linarith)
        have : 1/real x ≤ 1/2^127 := one_div_le_one_div_of_le (by positivity) big
        linarith
      have l := AsIfReal.Log2.log2_low
      rw [abs_of_nonneg (div_nonneg u (by linarith)), div_le_iff₀ (by linarith)]
      calc log (1 + 1/real x) ≤ 1/2^127 := u2
        _ ≤ 1/2^126*(693/1000) := by norm_num
        _ ≤ _ := by gcongr
  have t1 : |(logb 2 (1 + real x) - logb 2 ((onePlus x : ℝ)/2^149))*2^448| ≤ 1/2^126*2^448 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^448)]; gcongr
  have s := abs_add_le ((logb 2 (1 + real x) - logb 2 ((onePlus x : ℝ)/2^149))*2^448)
    (logb 2 ((onePlus x : ℝ)/2^149)*2^448 - (AsIf.Log2p1.target ((m + 2^16)/2^17) m v E : ℝ))
  rw [show (logb 2 (1 + real x) - logb 2 ((onePlus x : ℝ)/2^149))*2^448 +
    (logb 2 ((onePlus x : ℝ)/2^149)*2^448 - (AsIf.Log2p1.target ((m + 2^16)/2^17) m v E : ℝ)) =
    logb 2 (1 + real x)*2^448 - (AsIf.Log2p1.target ((m + 2^16)/2^17) m v E : ℝ) by ring] at s
  have n : (1:ℝ)/2^126*2^448 + ((1/2^80*(9/10) + 1/2^96)*2^448 + 1) ≤ 2^368 := by norm_num
  linarith

end AsIfReal.Log2p1
