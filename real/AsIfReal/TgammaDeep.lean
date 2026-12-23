import AsIfReal.TgammaEnds

/-! Below -42, and the inputs without a value. -/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Overflow -/
/-! ### Underflow -/

theorem floor_all {w : W} (f : finite w) {j : ℕ} (hj : j ≤ 2^23) (lo : -(j:ℤ)*2^149 ≤ val w) (hi : val w < (-(j:ℤ)+1)*2^149) :
    finite (floorf w) ∧ val (floorf w) = -(j:Int)*2^149 ∧ ((toInt (floorf w) &&& 1#32) != 0) = decide (j % 2 = 1) := by
  have e : val w / 2^149 = -(j:Int) := by
    rw [Int.ediv_eq_iff_of_pos (by norm_num)]; constructor <;> linarith
  have s : floorf w = store (-(j:Int)*2^149) (decide (F.sign ≤ w.toNat)) := by
    unfold floorf integral ofInteger
    rw [ite_eq_left (show w.toNat % F.sign < F.inf from f)]
    dsimp only
    rw [e]
  have fit : Fits F (-(j:Int)*2^149) := fits_of j 149 (by rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_pow]; rfl) (by omega) (by omega)
  obtain ⟨g, v⟩ := (store_result (-(j:Int)*2^149) (decide (F.sign ≤ w.toNat))).exact fit
  rw [← s] at g v
  refine ⟨g, v, ?_⟩
  have t : toInt (floorf w) = BitVec.ofInt 32 (-(j:Int)) := by
    unfold toInt; rw [v, Int.mul_tdiv_cancel _ (by norm_num)]
  have n : (toInt (floorf w) &&& 1#32).toNat = j % 2 := by
    rw [and_low _ (k := 1) rfl, t, BitVec.toNat_ofInt]; omega
  by_cases p : j % 2 = 1
  · rw [decide_eq_true p, bne_iff_ne]; intro z; rw [z] at n; simp at n; omega
  · rw [decide_eq_false p, bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [n]; simp; omega

/-- Below -42 a number that is not an integer is `-j+f` with `2^-18 ≤ f ≤ 1-2^-18`. -/
theorem deep_parts {x : W} (hi : real x < -42) (np : ¬ (2:ℤ)^149 ∣ val x) : ∃ j : ℕ, 43 ≤ j ∧ j ≤ 2^23 ∧ -(j:ℤ)*2^149 < val x ∧ val x < (-(j:ℤ)+1)*2^149 ∧
    ∃ f : ℝ, real x = -(j:ℝ) + f ∧ 1/2^18 ≤ f ∧ f ≤ 1 - 1/2^18 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v0 : val x < -42*2^149 := by
    unfold real at hi; rw [div_lt_iff₀ T] at hi; exact_mod_cast hi
  obtain ⟨c, m, m1, m2, e⟩ := word_parts (x := x) (by omega)
  have big : 42*2^149 < m*2^c := by omega
  have c1 : 131 ≤ c := by
    by_contra h
    have : 2^c ≤ 2^130 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_lt_mul_of_lt_of_le m2 this (by positivity)
    omega
  have c2 : c < 149 := by
    by_contra h
    refine np (Int.dvd_natAbs.mp ?_)
    rw [e]; exact_mod_cast Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) m
  have top : m*2^c < 2^172 := by
    have : 2^c ≤ 2^148 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_lt_mul_of_lt_of_le m2 this (by positivity)
    omega
  have dv : (2:ℤ)^131 ∣ val x := by
    rw [← Int.dvd_natAbs, e]; exact_mod_cast Dvd.dvd.mul_left (pow_dvd_pow 2 c1) m
  obtain ⟨n, hn⟩ := dv
  have ne : val x % 2^149 ≠ 0 := fun z => np (Int.dvd_of_emod_eq_zero z)
  have ed := Int.emod_add_mul_ediv (val x) (2^149)
  have r0 := Int.emod_nonneg (val x) (show (2:ℤ)^149 ≠ 0 by norm_num)
  have r1 := Int.emod_lt_of_pos (val x) (show (0:ℤ) < 2^149 by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = val x % 2^149 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = val x / 2^149 := ⟨_, rfl⟩
  rw [← hr] at ne ed r0 r1
  rw [← ht] at ed
  obtain ⟨j, hj⟩ : ∃ j : ℕ, t = -(j:ℤ) := ⟨(-t).toNat, by omega⟩
  subst hj
  have r2 : 2^131 ≤ r ∧ r ≤ 2^149 - 2^131 := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, r = 2^131*s := ⟨n + (j:ℤ)*2^18, by rw [show r = val x + 2^149*j by linarith, hn]; ring⟩
    omega
  refine ⟨j, by omega, by omega, by omega, by omega, (r:ℝ)/2^149, ?_, ?_, ?_⟩
  · unfold real
    have : (val x : ℝ) = r + 2^149*(-(j:ℝ)) := by exact_mod_cast ed.symm
    rw [this]; field_simp; ring
  · rw [div_le_div_iff₀ (by positivity) T]
    have : (2:ℝ)^131 ≤ r := by exact_mod_cast r2.1
    norm_num at this ⊢; linarith
  · rw [div_le_iff₀ T]
    have : (r:ℝ) ≤ 2^149 - 2^131 := by exact_mod_cast r2.2
    norm_num at this ⊢; linarith

theorem gamma_deep {x f : ℝ} {j : ℕ} (hj : 43 ≤ j) (e : x = -(j:ℝ) + f) (f0 : 1/2^18 ≤ f) (f1 : f ≤ 1 - 1/2^18) :
    |Gamma x| < 1/2^150 ∧ cond (decide (j % 2 = 1)) (Gamma x < 0) (0 < Gamma x) := by
  have jr : (43:ℝ) ≤ j := by exact_mod_cast hj
  have p18 : (0:ℝ) < 1/2^18 := by positivity
  have sf : 2/2^18 ≤ Real.sin (π*f) := by
    have key {g : ℝ} (g0 : 1/2^18 ≤ g) (g1 : g ≤ 1/2) : 2/2^18 ≤ Real.sin (π*g) := by
      have := Real.mul_le_sin (x := π*g) (mul_nonneg pi_pos.le (p18.le.trans g0)) (by linarith [mul_le_mul_of_nonneg_left g1 pi_pos.le])
      rw [show 2/π*(π*g) = 2*g by field_simp] at this
      linarith
    rcases le_total f (1/2) with h | h
    · exact key f0 h
    · have := key (g := 1-f) (by linarith) (by linarith)
      rwa [show π*(1-f) = π - π*f by ring, Real.sin_pi_sub] at this
  have ss : Real.sin (π*x) = (-1)^j*Real.sin (π*f) := by
    rw [e, show π*(-(j:ℝ)+f) = π*f - j*π by ring, Real.sin_sub_nat_mul_pi]
  have big : (2:ℝ)^169 ≤ Gamma (1-x) := by
    have a : Gamma ((42:ℕ)+1) ≤ Gamma (1-x) := Gamma_strictMonoOn_Ici.monotoneOn (by simp only [Set.mem_Ici]; norm_num) (by
      simp only [Set.mem_Ici]; rw [e]; linarith) (by rw [e]; push_cast; linarith)
    rw [Gamma_nat_eq_factorial] at a
    refine le_trans ?_ a
    exact_mod_cast (show 2^169 ≤ Nat.factorial 42 by decide +kernel)
  have G0 : 0 < Gamma (1-x) := lt_of_lt_of_le (by positivity) big
  have mir := Gamma_mul_Gamma_one_sub x
  rw [ss] at mir
  have s0 : 0 < Real.sin (π*f) := lt_of_lt_of_le (by positivity) sf
  have val : Gamma x = (-1)^j*(π/(Real.sin (π*f)*Gamma (1-x))) := by
    have sq : ((-1:ℝ)^j)*(-1)^j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have ne : ((-1:ℝ)^j) ≠ 0 := by intro z; rw [z] at sq; simp at sq
    rw [eq_div_iff (mul_ne_zero ne s0.ne')] at mir
    rw [mul_div_assoc', eq_div_iff (by positivity)]
    calc Gamma x*(Real.sin (π*f)*Gamma (1-x)) = ((-1)^j*(-1)^j)*(Gamma x*(Real.sin (π*f)*Gamma (1-x))) := by rw [sq, one_mul]
      _ = (-1)^j*(Gamma x*Gamma (1-x)*((-1)^j*Real.sin (π*f))) := by ring
      _ = _ := by rw [mir]
  have q0 : 0 < π/(Real.sin (π*f)*Gamma (1-x)) := by positivity
  have q1 : π/(Real.sin (π*f)*Gamma (1-x)) < 1/2^150 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc π*2^150 < 4*2^150 := by have := Real.pi_lt_four; gcongr
      _ ≤ 2/2^18*2^169 := by norm_num
      _ ≤ _ := mul_le_mul sf big (by positivity) s0.le
  by_cases p : j % 2 = 1
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr p), neg_one_mul] at val
    rw [decide_eq_true p, val, abs_neg, abs_of_pos q0]
    exact ⟨q1, neg_neg_of_pos q0⟩
  · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), one_mul] at val
    rw [decide_eq_false p, val, abs_of_pos q0]
    exact ⟨q1, q0⟩

theorem nearest_zero {v : ℝ} (h : v < 1/2^150) {y : W} (e : y.toNat = 0) : Nearest v y := by
  refine ⟨by omega, fun i _ => ⟨fun q => by omega, fun q => ?_⟩⟩
  have a : cut 0 = 1/2^150 := by unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  have b : cut 0 ≤ cut i := cut_mono (Nat.zero_le i)
  rcases q with q | q
  · linarith
  · linarith [q.1]

/-- The branch below -42, and the integers. -/
theorem deep_code {x : W} (h : x ∉ hardInputs) (lo : 2^31 + 0x3f800000 ≤ x.toNat) (hi : x.toNat < 2^31 + 0x4b000000) : as_if_tgammaf_cr x =
    cond (feq (floorf x) x) 0x7fc00000#32 (cond (fle x (fneg 0x42280000#32)) (cond ((toInt (floorf x) &&& 1#32) != 0) 0x80000000#32 0#32) (body x)) := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat - 2^31 := by rw [mag_eq]; omega
  have t1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ule_no (m := 0x7f800000) rfl m (by omega)
  have t2 := mag_zero (x := x) (by omega)
  have t3 := minus_sign (x := x) (by omega)
  have t4 : BitVec.ule (x &&& 0x7fffffff#32) 0x200000#32 = false := ule_no (n := 0x200000) m rfl (by omega)
  have t5 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := ule_no (m := 0x4b000000) rfl m (by omega)
  have t6 : BitVec.ule 0x3f800000#32 (x &&& 0x7fffffff#32) = true := ule_yes (m := 0x3f800000) rfl m (by omega)
  have pick {A B C D E F G : W} {a b c d e f : Bool} (ha : a = false) (hb : b = false) (hc : c = true) (hd : d = false) (he : e = false) (hf : f = true) :
      cond a A (cond b B (cond (!c) C (cond d D (cond e E (cond f F G))))) = F := by rw [ha, hb, hc, hd, he, hf]; rfl
  exact (code h).trans (pick t1 t2 t3 t4 t5 t6)

theorem low_word : finite (fneg 0x42280000#32) ∧ val (fneg 0x42280000#32) = -42*2^149 := by unfold finite; decide +kernel

theorem value_whole : value F.n 0x4b000000 = 2^23*2^149 := by decide +kernel

theorem deep_rounds {x : W} (fx : finite x) (h : x ∉ hardInputs) (hi : real x < -42) (np : ¬ (2:ℤ)^149 ∣ val x) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  obtain ⟨j, j1, j2, l, r, f, e, f0, f1⟩ := deep_parts hi np
  obtain ⟨small, sg⟩ := gamma_deep j1 e f0 f1
  have x0 : real x < 0 := by linarith
  have T : (0:ℝ) < 2^149 := by positivity
  have c1 := (neg_le x0 _ value_one).mp (by rw [one_real]; linarith)
  have c2 : x.toNat < 2^31 + 0x4b000000 := by
    by_contra g
    have := (neg_le x0 _ value_whole).mpr (not_lt.mp g)
    rw [show ((2^23*2^149 : ℕ) : ℝ)/2^149 = 2^23 by push_cast; field_simp; norm_num, e] at this
    have : (j:ℝ) ≤ 2^23 := by exact_mod_cast j2
    have : (0:ℝ) < 1/2^18 := by positivity
    linarith
  obtain ⟨g1, v1, p⟩ := floor_all fx j2 l.le r
  have t1 : feq (floorf x) x = false := by rw [Bool.eq_false_iff, ne_eq, feq_iff g1 fx, v1]; omega
  have t2 : fle x (fneg 0x42280000#32) = true := by rw [fle_iff fx low_word.1, low_word.2]; omega
  rw [deep_code h c1 c2, t1, Bool.cond_false, t2, Bool.cond_true, p]
  cases hp : decide (j % 2 = 1)
  · rw [hp] at sg
    exact .inl ⟨sg, nearest_zero (by rw [← abs_of_pos sg]; exact small) rfl⟩
  · rw [hp] at sg
    exact .inr ⟨sg, by decide, nearest_zero (by rw [← abs_of_neg sg]; exact small) (by decide)⟩

/-! ### Special values -/

theorem whole_code {x : W} (fx : finite x) {n : ℕ} (n1 : 1 ≤ n) (h : real x = -(n:ℝ)) : as_if_tgammaf_cr x = 0x7fc00000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have nr : (1:ℝ) ≤ n := by exact_mod_cast n1
  have x0 : real x < 0 := by linarith
  have v : val x = -(n:ℤ)*2^149 := by
    unfold real at h; rw [div_eq_iff T.ne'] at h; exact_mod_cast h
  have hh : x ∉ hardInputs := fun m => (hard_inside x m).2.2 (by rw [v]; exact Dvd.intro_left _ rfl)
  have c1 := (neg_le x0 _ value_one).mp (by rw [one_real]; linarith)
  rcases Nat.lt_or_ge x.toNat (2^31 + 0x4b000000) with c2 | c2
  · have j2 : n ≤ 2^23 := by
      have : ¬ real x ≤ -(((2^23*2^149 : ℕ) : ℝ)/2^149) := fun q => absurd ((neg_le x0 _ value_whole).mp q) (not_le.mpr c2)
      rw [show ((2^23*2^149 : ℕ) : ℝ)/2^149 = 2^23 by push_cast; field_simp; norm_num, h, neg_le_neg_iff, not_le] at this
      exact_mod_cast this.le
    obtain ⟨g1, v1, -⟩ := floor_all fx j2 v.ge (by rw [v]; linarith [(by positivity : (0:ℤ) < 2^149)])
    have t1 : feq (floorf x) x = true := (feq_iff g1 fx).mpr (by rw [v1, v])
    rw [deep_code hh c1 c2, t1, Bool.cond_true]
  · have b := x.isLt
    have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
    have m : (x &&& 0x7fffffff#32).toNat = x.toNat - 2^31 := by rw [mag_eq]; omega
    have pick {A B C D E F : W} {a b c d e : Bool} (ha : a = false) (hb : b = false) (hc : c = true) (hd : d = false) (he : e = true) :
        cond a A (cond b B (cond (!c) C (cond d D (cond e E F)))) = E := by rw [ha, hb, hc, hd, he]; rfl
    exact (code hh).trans (pick (ule_no (m := 0x7f800000) rfl m (by omega)) (mag_zero (by omega)) (minus_sign (by omega))
      (ule_no (n := 0x200000) m rfl (by omega)) (ule_yes (m := 0x4b000000) rfl m (by omega)))

theorem nan_code {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_tgammaf_cr x = 0x7fc00000#32 := by
  have hh : x ∉ hardInputs := fun m => by have := (hard_inside x m).2.1; omega
  have pick {A B C : W} {a b c : Bool} (ha : a = true) (hb : b = true) : cond a (cond (b || c) A B) C = A := by rw [ha, hb]; rfl
  exact (code hh).trans (pick (ule_yes (m := 0x7f800000) rfl (mag_eq x) h.le) (ult_yes (m := 0x7f800000) rfl (mag_eq x) h))

end AsIfReal.Tgamma
