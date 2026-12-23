import AsIfReal.TrigSincNear
import AsIfReal.TrigRound

/-!
What `AsIf.TrigSinc.deepOk t M` proves: the main branch of `sincf` rounds `sin(πx)/(πx)`, `x = M/2^t`, correctly. The
check runs the C arithmetic (`codeF` is `mainOf`) and puts the exact value, from 44 terms of the sine series at
`aT/2^330 ≈ π|r|/2^t`, strictly between the two midpoints next to the result.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg
open AsIf.TrigSinc
open AsIf.Trig (taylor tscale pi330)
open AsIfReal.Trig (nearest_between taylor_eq tscale_pos piT pi_near)
open Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-! ### The C arithmetic -/

theorem finB_sound {w : W} (h : finB w = true) : finite w := by
  unfold finB at h; unfold finite; rw [F_sign, F_inf]; exact Nat.blt_eq.mp h

theorem signF_eq (flip : Bool) (h l : W) (f : DF → Bool) :
    signF flip h l f = f (cond flip ⟨fneg h, fneg l⟩ ⟨h, l⟩) := by
  cases flip
  · rfl
  · simp only [signF, Bool.cond_true, negF_eq]

theorem quotF_eq (fx : W) (k : W → Bool) (sv : DF) :
    quotF fx k sv = k (fadd (asif_df_div sv (asif_df_mul_f piDF fx)).hi (asif_df_div sv (asif_df_mul_f piDF fx)).lo) := by
  simp only [quotF, dfMulWordF_eq, dfDivF_eq, addF_eq]

/-- `codeF` runs the main branch. -/
theorem codeF_sound {t M : ℕ} {k : W → Bool}
    (h : codeF t M (nOf t M).toNat ((M:ℤ) - ((nOf t M).toNat:ℤ)*2^t) k = true) : k (mainOf t M) = true := by
  unfold codeF at h
  rw [forceWord_eq, forceWord_eq] at h
  unfold mainOf asif_lgamma_sinpi_half_df
  dsimp only
  generalize (nOf t M).toNat = n at h ⊢
  generalize (M:ℤ) - (n:ℤ)*2^t = r at h ⊢
  generalize BitVec.ofNat 32 (Sincos.codeOf 23 t r.natAbs) = ar at h ⊢
  generalize ((n % 2 == 1) != decide (r < 0)) = fl at h ⊢
  cases hc : fle ar 0x3e800000#32
  · rw [hc, Bool.cond_false, subF_eq, dfMulWordF_eq, Bool.and_eq_true] at h
    have a := coreAll_sound (finB_sound h.1) h.2
    simp only [signF_eq, quotF_eq] at a
    simp only [Bool.cond_false]
    exact a
  · rw [hc, Bool.cond_true, dfMulWordF_eq, Bool.and_eq_true] at h
    have a := coreAll_sound (finB_sound h.1) h.2
    simp only [signF_eq, quotF_eq] at a
    simp only [Bool.cond_true]
    exact a

/-! ### The exact sine -/

theorem pi_bounds : π*2^330 ≤ (pi330:ℝ) + 2^10 ∧ (pi330:ℝ) - 2^10 ≤ π*2^330 := by
  have p := abs_le.mp AsIfReal.Trig.pi_near
  have e : (piT:ℝ) = pi330/2^330 := by unfold piT; push_cast; rfl
  rw [e] at p
  have e1 : (π - (pi330:ℝ)/2^330)*2^330 = π*2^330 - pi330 := by field_simp
  have e2 : (1:ℝ)/2^320*2^330 = 2^10 := by norm_num
  have k1 := mul_le_mul_of_nonneg_right p.2 (by positivity : (0:ℝ) ≤ 2^330)
  have k2 := mul_le_mul_of_nonneg_right p.1 (by positivity : (0:ℝ) ≤ 2^330)
  rw [e1, e2] at k1
  rw [e1, neg_mul, e2] at k2
  constructor <;> linarith

/-- 44 terms of the series at `aT/2^330`, `aT = ⌊π_330*r/2^t⌋`, are within `2^-149` of `sin(πr/2^t)`. -/
theorem sine_taylor {t r : ℕ} (hr : 2*r ≤ 2^t) :
    |Real.sin (π*r/2^t) - (taylor ((pi330*r) >>> t) false 44 false 44 : ℝ)/tscale 44| ≤ 1/2^149 := by
  have sh : (pi330*r) >>> t = pi330*r/2^t := Nat.shiftRight_eq_div_pow _ _
  generalize hA : (pi330*r) >>> t = aT
  rw [sh] at hA
  have T0 : (0:ℝ) < tscale 44 := Nat.cast_pos.mpr (tscale_pos 44)
  have e : (taylor aT false 44 false 44 : ℝ) = tscale 44 * series false 44 ((aT:ℝ)/2^330) := by
    rw [taylor_eq aT false 44 false 44 le_rfl]
    unfold series
    simp only [Bool.false_eq_true, ↓reduceIte]
  have es : (taylor aT false 44 false 44 : ℝ)/tscale 44 = series false 44 ((aT:ℝ)/2^330) := by
    rw [e]; field_simp
  rw [es]
  have E : (0:ℝ) < 2^t := by positivity
  have a1 : (aT:ℝ)*2^t ≤ pi330*r := by
    rw [← hA]; exact_mod_cast Nat.div_mul_le_self _ _
  have a2 : (pi330:ℝ)*r < aT*2^t + 2^t := by
    rw [← hA]; exact_mod_cast Nat.lt_div_mul_add (Nat.two_pow_pos t)
  have hr' : (r:ℝ)*2 ≤ 2^t := by exact_mod_cast (by omega : r*2 ≤ 2^t)
  obtain ⟨p1, p2⟩ := pi_bounds
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  -- the angle
  have pr : π*r*2^330 ≤ ((pi330:ℝ) + 2^10)*r := by
    have := mul_le_mul_of_nonneg_left p1 r0; linarith
  have pr' : ((pi330:ℝ) - 2^10)*r ≤ π*r*2^330 := by
    have := mul_le_mul_of_nonneg_left p2 r0; linarith
  have d : |π*r/2^t - (aT:ℝ)/2^330| ≤ 1/2^320 := by
    have key : (π*r/2^t - (aT:ℝ)/2^330) * (2^t*2^330) = π*r*2^330 - aT*2^t := by field_simp
    have hD : |(π*r/2^t - (aT:ℝ)/2^330) * (2^t*2^330)| ≤ 2^10*2^t := by
      rw [key, abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^t*2^330 by positivity)] at hD
    calc |π*r/2^t - (aT:ℝ)/2^330| = |π*r/2^t - (aT:ℝ)/2^330| * (2^t*2^330)/(2^t*2^330) := by field_simp
      _ ≤ 2^10*2^t/(2^t*2^330) := by gcongr
      _ = 1/2^320 := by rw [show (2:ℝ)^330 = 2^10*2^320 by norm_num]; field_simp
  have y0 : (0:ℝ) ≤ (aT:ℝ)/2^330 := by positivity
  have y1 : (aT:ℝ)/2^330 ≤ 11/7 := by
    have q0 : (0:ℝ) ≤ pi330 := Nat.cast_nonneg _
    have q1 : (aT:ℝ)*2^t ≤ (pi330/2)*2^t := by
      have := mul_le_mul_of_nonneg_left hr' q0; nlinarith
    have q2 : (aT:ℝ) ≤ pi330/2 := le_of_mul_le_mul_right q1 E
    have pi4 := Real.pi_lt_d4
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have c1 : |Real.sin (π*r/2^t) - Real.sin ((aT:ℝ)/2^330)| ≤ 1/2^320 := (Real.abs_sin_sub_sin_le _ _).trans d
  have c2 : |Real.sin ((aT:ℝ)/2^330) - series false 44 ((aT:ℝ)/2^330)| ≤ 1/2^150 := by
    have b := AsIfReal.trig_near false (x := (aT:ℝ)/2^330) (n := 44) (by
      rw [abs_of_nonneg y0, div_le_iff₀ (by norm_num)]; push_cast; linarith)
    simp only [AsIfReal.trig, Bool.false_eq_true, ↓reduceIte] at b
    refine b.trans ?_
    rw [abs_of_nonneg y0]
    calc ((aT:ℝ)/2^330)^44/((Nat.factorial 44 : ℕ) : ℝ)*2 ≤ (11/7)^44/((Nat.factorial 44 : ℕ) : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have := abs_sub_le (Real.sin (π*r/2^t)) (Real.sin ((aT:ℝ)/2^330)) (series false 44 ((aT:ℝ)/2^330))
  have : (1:ℝ)/2^320 + 1/2^150 ≤ 1/2^149 := by norm_num
  linarith

/-! ### The midpoints -/

set_option exponentiation.threshold 20000 in
theorem tscale_div : ((tscale 44 / 2^149 : ℕ) : ℝ) = (tscale 44 : ℝ)/2^149 := by
  have d : 2^149 ∣ tscale 44 := by
    unfold tscale
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by norm_num)) _
  rw [Nat.cast_div d (by positivity), Nat.cast_pow, Nat.cast_ofNat]

/-- `inside` puts `±s*2^t/(πM)` strictly between the midpoints next to `w`, when `S/T` is within `2^-149` of `s`. -/
theorem inside_sound {t M S : ℕ} {neg : Bool} {w : W} {s : ℝ} (hM : 0 < M)
    (hs : |s - S/(tscale 44 : ℝ)| ≤ 1/2^149) (h : inside t M S neg w = true) :
    Rounds ((if neg then -1 else 1) * (s*2^t/(π*M))) w := by
  unfold inside at h
  have TD := tscale_div
  have T0 : (0:ℝ) < tscale 44 := Nat.cast_pos.mpr (tscale_pos 44)
  generalize tscale 44 = T at h hs TD T0
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨sg, a0⟩, a1⟩, lo⟩, hi⟩ := h
  obtain ⟨p1, p2⟩ := pi_bounds
  have P0n : 2^10 ≤ pi330 := by unfold pi330; norm_num
  have pp : (0:ℝ) < π := Real.pi_pos
  have Mp : (0:ℝ) < M := by exact_mod_cast hM
  have E : (0:ℝ) < 2^t := by positivity
  generalize ha : w.toNat % 2^31 = a at a0 a1 lo hi
  have SB : T/2^149 ≤ S := by
    by_contra c
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (not_le.mp c)), Nat.zero_mul] at lo
    exact Nat.not_lt_zero _ lo
  have lo' : (mid (a-1):ℝ)*T*((pi330:ℝ)+2^10)*M < ((S:ℝ) - T/2^149)*(2^t*2^480) := by
    have := (Nat.cast_lt (α := ℝ)).mpr lo
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub SB, TD, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, pow_add] at this
    exact this
  have hi' : ((S:ℝ) + T/2^149)*(2^t*2^480) < (mid a:ℝ)*T*((pi330:ℝ)-2^10)*M := by
    have := (Nat.cast_lt (α := ℝ)).mpr hi
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub P0n, TD, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, pow_add] at this
    exact this
  rw [abs_le] at hs
  have s1 : (S:ℝ) - T/2^149 ≤ s*T := by
    have k := mul_le_mul_of_nonneg_right hs.1 T0.le
    rw [sub_mul, div_mul_cancel₀ _ T0.ne'] at k
    linarith [show -(1:ℝ)/2^149*T = -(T/2^149) by ring]
  have s2 : s*T ≤ (S:ℝ) + T/2^149 := by
    have k := mul_le_mul_of_nonneg_right hs.2 T0.le
    rw [sub_mul, div_mul_cancel₀ _ T0.ne'] at k
    linarith [show (1:ℝ)/2^149*T = T/2^149 by ring]
  set u := s*2^t/(π*M)
  have m0 : (0:ℝ) ≤ mid (a-1) := Nat.cast_nonneg _
  have L : cut (a-1) < u := by
    unfold cut u
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have k1 : (mid (a-1):ℝ)*(π*M)*T*2^330 ≤ (mid (a-1):ℝ)*T*((pi330:ℝ)+2^10)*M := by
      have := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ mid (a-1)*M*T)
      linarith
    have k2 : ((S:ℝ) - T/2^149)*(2^t*2^480) ≤ s*T*(2^t*2^480) := mul_le_mul_of_nonneg_right s1 (by positivity)
    have k3 : (mid (a-1):ℝ)*(π*M)*(T*2^330) < s*2^t*2^150*(T*2^330) := by
      have : s*T*(2^t*2^480) = s*2^t*2^150*(T*2^330) := by ring
      have : (mid (a-1):ℝ)*(π*M)*(T*2^330) = (mid (a-1):ℝ)*(π*M)*T*2^330 := by ring
      linarith
    exact lt_of_mul_lt_mul_right k3 (by positivity)
  have R : u < cut a := by
    unfold cut u
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have k1 : (mid a:ℝ)*T*((pi330:ℝ)-2^10)*M ≤ (mid a:ℝ)*(π*M)*T*2^330 := by
      have := mul_le_mul_of_nonneg_left p2 (by positivity : (0:ℝ) ≤ mid a*M*T)
      linarith
    have k2 : s*T*(2^t*2^480) ≤ ((S:ℝ) + T/2^149)*(2^t*2^480) := mul_le_mul_of_nonneg_right s2 (by positivity)
    have k3 : s*2^t*2^150*(T*2^330) < (mid a:ℝ)*(π*M)*(T*2^330) := by
      have : s*T*(2^t*2^480) = s*2^t*2^150*(T*2^330) := by ring
      have : (mid a:ℝ)*(π*M)*(T*2^330) = (mid a:ℝ)*(π*M)*T*2^330 := by ring
      linarith
    exact lt_of_mul_lt_mul_right k3 (by positivity)
  have u0 : 0 < u := lt_of_le_of_lt (by unfold cut; positivity) L
  cases neg
  · have wl : w.toNat < 2^31 := by
      have : ¬ 2^31 ≤ w.toNat := by simpa using sg
      omega
    have ea : a = w.toNat := by rw [← ha]; exact Nat.mod_eq_of_lt wl
    rw [ea] at L R a0 a1
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact .inl ⟨u0, nearest_between (by omega) a0 L R⟩
  · have wl : 2^31 ≤ w.toNat := by simpa using sg
    have ea : (w &&& 0x7fffffff#32).toNat = a := by rw [mag_eq w, ha]
    rw [← ea] at L R a0 a1
    simp only [↓reduceIte, neg_mul, one_mul]
    exact .inr ⟨by linarith, wl, by rw [neg_neg]; exact nearest_between (by omega) a0 L R⟩

/-! ### One input -/

/-- `sin(πx)/(πx)` from the reduced argument: `x = n + r/2^t`. -/
theorem sinc_reduce {t n M : ℕ} {r : ℤ} {s : ℝ} (hM : (M:ℤ) = n*2^t + r) (M0 : 0 < M)
    (hs : s = Real.sin (π*r.natAbs/2^t)) :
    Real.sin (π*(M/2^t))/(π*(M/2^t)) = (if (n % 2 == 1) != decide (r < 0) then -1 else 1) * (s*2^t/(π*M)) := by
  have Mr : (M:ℝ) = (n:ℝ)*2^t + (r:ℝ) := by exact_mod_cast hM
  have M0' : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have E : (2:ℝ)^t ≠ 0 := by positivity
  have L : Real.sin (π*(M/2^t))/(π*(M/2^t)) = Real.sin (π*(M/2^t)) * 2^t/(π*M) := by field_simp
  have ang : π*((M:ℝ)/2^t) = π*r/2^t + n*π := by rw [Mr]; field_simp; ring
  have sr : Real.sin (π*r/2^t) = (if r < 0 then -1 else 1) * s := by
    rw [hs]
    by_cases c : r < 0
    · have e : (r.natAbs : ℝ) = -r := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast c)]
      rw [e, show π*(-(r:ℝ))/2^t = -(π*r/2^t) by ring, Real.sin_neg]
      simp only [c, ↓reduceIte]; ring
    · have e : (r.natAbs : ℝ) = r := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.mp c)]
      rw [e]
      simp only [c, ↓reduceIte, one_mul]
  have pw : ((-1:ℝ))^n = if n % 2 = 1 then -1 else 1 := by
    rcases Nat.even_or_odd n with e | o
    · rw [e.neg_one_pow]; simp only [Nat.even_iff.mp e, zero_ne_one, ↓reduceIte]
    · rw [o.neg_one_pow]; simp only [Nat.odd_iff.mp o, ↓reduceIte]
  rw [L, ang, Real.sin_add_nat_mul_pi, sr, pw]
  by_cases a : n % 2 = 1 <;> by_cases b : r < 0 <;> simp [a, b] <;> ring

theorem sine_big {t : ℕ} {r : ℤ} (t2 : t ≤ 28) (hrn : 2*r.natAbs ≤ 2^t) (r1 : 1 ≤ r.natAbs) :
    1/2^148 < Real.sin (π*r.natAbs/2^t) := by
  have E : (0:ℝ) < 2^t := by positivity
  have x0 : 0 ≤ π*r.natAbs/2^t := by positivity
  have x1 : π*r.natAbs/2^t ≤ π/2 := by
    have : (r.natAbs:ℝ)*2 ≤ 2^t := by exact_mod_cast (by omega : r.natAbs*2 ≤ 2^t)
    rw [div_le_div_iff₀ E (by norm_num)]
    nlinarith [Real.pi_pos]
  have sl := Real.mul_le_sin x0 x1
  have e : 2/π*(π*r.natAbs/2^t) = 2*r.natAbs/2^t := by field_simp
  rw [e] at sl
  have q : (1:ℝ)/2^148 < 2*r.natAbs/2^t := by
    rw [div_lt_div_iff₀ (by positivity) E]
    have : (2:ℝ)^t ≤ 2^28 := pow_le_pow_right₀ (by norm_num) t2
    have : (1:ℝ) ≤ r.natAbs := by exact_mod_cast r1
    nlinarith
  linarith

theorem pos_of_near {s S T : ℝ} (T0 : 0 < T) (big : 1/2^148 < s) (st : |s - S/T| ≤ 1/2^149) : 0 < S := by
  have a := (abs_le.mp st).2
  have : 0 < S/T := by
    have : (1:ℝ)/2^149 < 1/2^148 := by norm_num
    linarith
  have := mul_pos this T0
  rwa [div_mul_cancel₀ _ T0.ne'] at this

/-- A word that `inside` accepts against the exact value rounds `sin(πx)/(πx)`, `x = M/2^t`, correctly. -/
theorem exact_rounds {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) {w : W}
    (k : inside t M (taylor ((pi330 * ((M:ℤ) - ((nOf t M).toNat:ℤ)*2^t).natAbs) >>> t) false 44 false 44).toNat
      (((nOf t M).toNat % 2 == 1) != decide (((M:ℤ) - ((nOf t M).toNat:ℤ)*2^t) < 0)) w = true) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) w := by
  have R := reduced t1 t2 m1 m2
  have nn : (((nOf t M).toNat : ℕ) : ℤ) = nOf t M := Int.toNat_of_nonneg R.n0
  have hrn : 2*((M:ℤ) - ((nOf t M).toNat : ℤ)*2^t).natAbs ≤ 2^t := by rw [nn]; exact R.half
  have r1 : 1 ≤ ((M:ℤ) - ((nOf t M).toNat : ℤ)*2^t).natAbs := by rw [nn]; omega
  have st := sine_taylor hrn
  generalize hS : taylor ((pi330 * ((M:ℤ) - ((nOf t M).toNat : ℤ)*2^t).natAbs) >>> t) false 44 false 44 = S at k st
  have hM : (M:ℤ) = ((nOf t M).toNat : ℕ)*2^t + ((M:ℤ) - ((nOf t M).toNat : ℤ)*2^t) := by ring
  generalize (nOf t M).toNat = n at k hM hrn r1 st
  generalize (M:ℤ) - (n:ℤ)*2^t = r at k hM hrn r1 st
  have S0 : 0 ≤ S := by
    have := pos_of_near (Nat.cast_pos.mpr (tscale_pos 44)) (sine_big t2 hrn r1) st
    exact_mod_cast this.le
  have Sc : ((S.toNat : ℕ) : ℝ) = (S : ℝ) := by
    rw [show ((S.toNat : ℕ) : ℝ) = ((S.toNat : ℤ) : ℝ) from rfl, Int.toNat_of_nonneg S0]
  have I := inside_sound (t := t) (by omega : 0 < M) (by rw [Sc]; exact st) k
  rwa [sinc_reduce hM (by omega) rfl]

/-- **A passed `deepOk`**: the main branch rounds the input correctly. -/
theorem deep_sound {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) (h : deepOk t M = true) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) (mainOf t M) := by
  unfold deepOk exactF at h
  rw [Program.forceNat_eq, forceInt_eq, forceInt_eq] at h
  exact exact_rounds t1 t2 m1 m2 r0 (codeF_sound h)

/-- **A passed `hardOk`**: the word of the table rounds the input correctly. -/
theorem hard_sound {t M : ℕ} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (r0 : (M:ℤ) - nOf t M*2^t ≠ 0) {w : W} (h : hardOk t M w = true) :
    Rounds (Real.sin (π*(M/2^t))/(π*(M/2^t))) w := by
  unfold hardOk exactF at h
  rw [Program.forceNat_eq, forceInt_eq, forceInt_eq] at h
  exact exact_rounds t1 t2 m1 m2 r0 h

end AsIfReal.TrigSinc
