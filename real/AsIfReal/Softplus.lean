import AsIfReal.SoftplusTools
import AsIf.MathCore.SoftplusTable

/-! Correct rounding of `as_if_softplusf_cr`: `log(1 + e^x)`. -/

namespace AsIfReal.Softplus
open AsIf AsIf.Sigmoid1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Expm1
open AsIf.Softplus (logSeries pick softplusAt)
open AsIf.Exp2 (entry)
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-! ### The exponential of `-|x|`, scaled -/

section Parts
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIf.Softplus (negAbs scaled expPart tail step factor bySeries byLog)

variable {v e p c : DF} {k : W} {Y B E δ : ℝ}

theorem negAbs_code (x : W) : (negAbs x).toNat = 2^31 + x.toNat % 2^31 := by
  unfold negAbs
  rw [BitVec.or_comm, or_eq_add (k := 31) (by rw [mag_eq]; omega) (by decide), mag_eq]; rfl

theorem negAbs_real {x : W} (fx : finite x) : finite (negAbs x) ∧ real (negAbs x) = -|real x| := by
  have t := negAbs_code x
  have m : (negAbs x).toNat % 2^31 = x.toNat % 2^31 := by omega
  refine ⟨by unfold finite at fx ⊢; rw [F_sign] at fx ⊢; rw [m]; exact fx, ?_⟩
  have a := val_code (negAbs x)
  have b := (val_code x).1
  rw [m, ← b] at a
  have s := a.2.2 (by omega)
  have : val (negAbs x) = -((val x).natAbs : ℤ) := by omega
  unfold real
  rw [this, abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  rw [Int.cast_neg, Int.cast_natCast]; ring

/-- `v*2^k` keeps the relative error. -/
theorem scaled_near (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 2^20) (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 70) :
    Rel (scaled v k) Y (B + 1/2^10) := by
  obtain ⟨Y0, h1, h2, hl, -⟩ := I.sizes B0 B1
  obtain ⟨fw, vw⟩ := scale_word k1 k2
  have rw' := scale_real k1 k2
  have P : (0:ℝ) < 2^k.toInt := by positivity
  have P1 : (1:ℝ)/2^70 ≤ 2^k.toInt := by
    rw [show (1:ℝ)/2^70 = 2^(-70:ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) k1
  have P2 : (2:ℝ)^k.toInt ≤ 2^70 := by
    rw [show (2:ℝ)^70 = 2^(70:ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) k2
  have L := I.low
  have err := I.err
  have inv : (2:ℝ)^(-k.toInt)*2^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  generalize hQ : (2:ℝ)^k.toInt = Q at *
  generalize (2:ℝ)^(-k.toInt) = Z at *
  obtain ⟨f1, e1⟩ := mul_two (k := k.toInt) I.pair.hi fw vw (by rw [abs_of_pos (by linarith)]; exact le_trans (by norm_num) h1)
    (by rw [abs_of_pos (by linarith)]; exact h2.trans (by norm_num)) k1 k2
  rw [hQ] at e1
  have Yq : 0.98*Q ≤ Y := by
    have := mul_le_mul_of_nonneg_right L P.le
    rwa [mul_assoc, inv, mul_one] at this
  obtain ⟨f2, s2, e2⟩ : finite (fmul v.lo (scaleWord k)) ∧ |real (fmul v.lo (scaleWord k))| ≤ 1/2^24*(real v.hi*Q) ∧
      |real (fmul v.lo (scaleWord k)) - real v.lo*Q| ≤ 1/2^62*Q := by
    by_cases c : 1/2^40 ≤ |real v.lo|
    · obtain ⟨f, e⟩ := mul_two (k := k.toInt) I.pair.lo fw vw c (hl.trans (by linarith [show real v.hi/2^24 ≤ 2.03/2^24 by gcongr, show (2.03:ℝ)/2^24 ≤ 2^20 by norm_num])) k1 k2
      rw [hQ] at e
      refine ⟨f, ?_, by rw [e, _root_.sub_self, abs_zero]; positivity⟩
      rw [e, abs_mul, abs_of_pos P]
      calc |real v.lo| *Q ≤ real v.hi/2^24*Q := by gcongr
        _ = _ := by ring
    · have c := (not_le.mp c).le
      have t : |real v.lo*real (scaleWord k)| ≤ 1/2^40*Q := by rw [rw', abs_mul, abs_of_pos P]; gcongr
      obtain ⟨f, e⟩ := mul_real I.pair.lo fw (t.trans (by
        calc 1/2^40*Q ≤ 1/2^40*2^70 := by gcongr
          _ ≤ _ := by norm_num))
      rw [rw'] at e t
      have n := abs_near e
      have q1 : (1:ℝ)/2^149 ≤ 1/2^70*Q := by
        calc (1:ℝ)/2^149 ≤ 1/2^70*(1/2^70) := by norm_num
          _ ≤ _ := by gcongr
      have q2 : 0.97*Q ≤ real v.hi*Q := by gcongr
      refine ⟨f, ?_, ?_⟩ <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
  have hp : 0 < real v.hi*Q := mul_pos (by linarith) P
  refine ⟨⟨f1, f2, ?_⟩, ?_⟩
  · change |real (fmul v.lo (scaleWord k))| ≤ 1/2^24*|real (fmul v.hi (scaleWord k))|
    rw [e1, abs_of_pos hp]; exact s2
  · change |real (fmul v.hi (scaleWord k)) + real (fmul v.lo (scaleWord k)) - Y| ≤ _
    rw [e1, abs_of_pos Y0]
    have a := abs_add_le ((realPair v - Y*Z)*Q) (real (fmul v.lo (scaleWord k)) - real v.lo*Q)
    rw [show (realPair v - Y*Z)*Q + (real (fmul v.lo (scaleWord k)) - real v.lo*Q) =
      real v.hi*Q + real (fmul v.lo (scaleWord k)) - Y*(Z*Q) by unfold realPair; ring, inv, mul_one] at a
    have b : |(realPair v - Y*Z)*Q| ≤ B/2^48*Y := by
      rw [abs_mul, abs_of_pos P]
      calc _ ≤ B/2^48*(Y*Z)*Q := by gcongr
        _ = B/2^48*Y*(Z*Q) := by ring
        _ = _ := by rw [inv, mul_one]
    have c : 1/2^62*Q ≤ 1/2^10/2^48*Y := by
      have : 1/2^62*Q ≤ 1/2^62*(Y/0.98) := by gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
      refine this.trans ?_
      norm_num; linarith
    rw [add_div, add_mul]
    linarith

theorem exp_low : (1:ℝ)/2^55 ≤ exp (-38) := by
  have l := ln2_bounds
  have : (1:ℝ)/2^55 = exp (-(55*log 2)) := by
    rw [exp_neg, mul_comm, exp_mul, exp_log (by norm_num), one_div]; norm_num
  rw [this]
  exact exp_le_exp.mpr (by norm_num at *; linarith)

/-- **The exponential of `-|x|`.** -/
theorem exp_part {x : W} (fx : finite x) (h : |real x| ≤ 38) :
    Rel (expPart x) (exp (-|real x|)) (17.002 + 2.15*|real x|) := by
  have A := abs_nonneg (real x)
  obtain ⟨fn, rn⟩ := negAbs_real fx
  have I := core_word fn (by rw [rn, abs_neg, abs_abs]; linarith)
  rw [rn, abs_neg, abs_abs] at I
  have Y1 : exp (-|real x|) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have Y0 : (1:ℝ)/2^55 ≤ exp (-|real x|) := exp_low.trans (exp_le_exp.mpr (by linarith))
  have L := I.low
  have H := I.high
  have k2 : (asif_exp_df_scaled ⟨negAbs x, 0#32⟩).2.toInt ≤ 1 := by
    by_contra n
    have : (2:ℝ)^(-(asif_exp_df_scaled ⟨negAbs x, 0#32⟩).2.toInt) ≤ 2^(-2:ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul Y1 this (by positivity) (by norm_num)
    norm_num at this L; linarith
  have k1 : -60 ≤ (asif_exp_df_scaled ⟨negAbs x, 0#32⟩).2.toInt := by
    by_contra n
    have : (2:ℝ)^(61:ℤ) ≤ 2^(-(asif_exp_df_scaled ⟨negAbs x, 0#32⟩).2.toInt) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul Y0 this (by positivity) (exp_pos _).le
    norm_num at this H; linarith
  exact (scaled_near I (by linarith) (by norm_num; linarith) (by omega) (by omega)).mono (by norm_num; linarith)

/-! ### The series -/

/-- The nearest words to `1/n` for `8 < n < 16`. -/
theorem tail_words : ∀ p ∈ [(0xbd924925#32, -1/14), (0x3d9d89d9#32, 1/13), (0xbdaaaaab#32, -1/12), (0x3dba2e8c#32, 1/11),
    (0xbdcccccd#32, -1/10), (0x3de38e39#32, (1/9 : ℚ))], finite p.1 ∧ |Real32.rv p.1 - p.2| ≤ 1/2^28 := by
  unfold finite; decide +kernel

theorem tail_word {w : W} {q : ℚ} (h : (w, q) ∈ [(0xbd924925#32, -1/14), (0x3d9d89d9#32, 1/13), (0xbdaaaaab#32, -1/12),
    (0x3dba2e8c#32, 1/11), (0xbdcccccd#32, -1/10), (0x3de38e39#32, (1/9 : ℚ))]) :
    finite w ∧ |real w - (q:ℝ)| ≤ 1/2^28 := by
  obtain ⟨f, e⟩ := tail_words _ h
  refine ⟨f, ?_⟩
  have e := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at e
  rw [Softsign.real_rv]; exact e

theorem tail_step {h q w : W} {Q C : ℝ} (fh : finite h) (fq : finite q) (fw : finite w) (E0 : 0 ≤ E) (E1 : E ≤ 0.13534)
    (hE : |real h - E| ≤ 1.001/2^24*E) (hq : |real q - Q| ≤ 0.31/2^24) (Q1 : |Q| ≤ 0.13) (hw : |real w - C| ≤ 1/2^28)
    (C1 : |C| ≤ 0.1112) : finite (fmaf h q w) ∧ |real (fmaf h q w) - (C + E*Q)| ≤ 0.31/2^24 ∧ |C + E*Q| ≤ 0.13 := by
  have qb := abs_near hq
  have a1 : |E*(real q - Q)| ≤ 0.13534*(0.31/2^24) := by rw [abs_mul, abs_of_nonneg E0]; gcongr
  have a2 : |(real h - E)*real q| ≤ 1.001/2^24*0.13534*0.1301 := by
    rw [abs_mul]
    have : |real q| ≤ 0.1301 := by norm_num [-abs_nonneg] at *; linarith
    have : |real h - E| ≤ 1.001/2^24*0.13534 := hE.trans (by gcongr)
    gcongr
  have a3 : |E*Q| ≤ 0.13534*0.13 := by rw [abs_mul, abs_of_nonneg E0]; gcongr
  have s1 := abs_add_le C (E*Q)
  have s2 := abs_add_le (E*(real q - Q) + (real h - E)*real q) (real w - C)
  have s3 := abs_add_le (E*(real q - Q)) ((real h - E)*real q)
  have e : real h*real q + real w - (C + E*Q) = E*(real q - Q) + (real h - E)*real q + (real w - C) := by ring
  rw [← e] at s2
  have n := abs_near (s2.trans (add_le_add s3 le_rfl))
  obtain ⟨f, r⟩ := fma_real fh fq fw (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  refine ⟨f, ?_, by norm_num [-abs_nonneg, -abs_mul] at *; linarith⟩
  have t := abs_add_le (real (fmaf h q w) - (real h*real q + real w)) (real h*real q + real w - (C + E*Q))
  rw [sub_add_sub_cancel] at t
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-- `1/9 - E/10 + E^2/11 - ...`. -/
noncomputable def tailR (E : ℝ) : ℝ := 1/9 + E*(-1/10 + E*(1/11 + E*(-1/12 + E*(1/13 + E*(-1/14)))))

theorem tail_near {h : W} (fh : finite h) (E0 : 0 ≤ E) (E1 : E ≤ 0.13534) (hE : |real h - E| ≤ 1.001/2^24*E) :
    finite (tail h) ∧ |real (tail h) - tailR E| ≤ 0.31/2^24 ∧ |tailR E| ≤ 0.13 := by
  obtain ⟨f5, e5⟩ := tail_word (w := 0xbd924925#32) (q := -1/14) (by simp)
  obtain ⟨f4, e4⟩ := tail_word (w := 0x3d9d89d9#32) (q := 1/13) (by simp)
  obtain ⟨f3, e3⟩ := tail_word (w := 0xbdaaaaab#32) (q := -1/12) (by simp)
  obtain ⟨f2, e2⟩ := tail_word (w := 0x3dba2e8c#32) (q := 1/11) (by simp)
  obtain ⟨f1, e1⟩ := tail_word (w := 0xbdcccccd#32) (q := -1/10) (by simp)
  obtain ⟨f0, e0⟩ := tail_word (w := 0x3de38e39#32) (q := 1/9) (by simp)
  push_cast at e0 e1 e2 e3 e4 e5
  obtain ⟨g4, h4, b4⟩ := tail_step fh f5 f4 E0 E1 hE (e5.trans (by norm_num)) (by norm_num [abs_le]) e4 (by norm_num [abs_le])
  obtain ⟨g3, h3, b3⟩ := tail_step fh g4 f3 E0 E1 hE h4 b4 e3 (by norm_num [abs_le])
  obtain ⟨g2, h2, b2⟩ := tail_step fh g3 f2 E0 E1 hE h3 b3 e2 (by norm_num [abs_le])
  obtain ⟨g1, h1, b1⟩ := tail_step fh g2 f1 E0 E1 hE h2 b2 e1 (by norm_num [abs_le])
  exact tail_step fh g1 f0 E0 E1 hE h1 b1 e0 (by norm_num [abs_le])

/-- One step of Horner's scheme. `K`, `H` and `T` bound the constant, the factor and `E`. -/
theorem step_near {C P K H T γ ψ τ : ℝ} (hc : Rel c C γ) (hp : Rel p P ψ) (he : Rel e E δ) (E0 : 1/2^55 ≤ E) (E1 : E ≤ T)
    (P0 : 1/10 ≤ |P|) (P1 : |P| ≤ H) (hC : |C| = K) (gap : 1/10 ≤ K - H*T) (K1 : K ≤ 1/2) (_T1 : T ≤ 1)
    (_γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (ψ0 : 0 ≤ ψ) (ψ1 : ψ ≤ 1.3*10^7) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 100) (τ0 : 0 ≤ τ)
    (num : γ*K + (ψ + δ + 6.002)*(H*T) + 1.01*(3*(K + H*T)) ≤ τ*(K - H*T)) :
    Rel (step c p e) (C + P*E) τ ∧ 1/10 ≤ |C + P*E| ∧ |C + P*E| ≤ K + H*T := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans P1
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  have T0 : 0 ≤ T := Ep.le.trans E1
  have PE : |P*E| ≤ H*T := by rw [abs_mul, abs_of_pos Ep]; gcongr
  have PE0 : 1/2^59 ≤ |P*E| := by
    rw [abs_mul, abs_of_pos Ep]
    calc (1:ℝ)/2^59 ≤ 1/10*(1/2^55) := by norm_num
      _ ≤ _ := by gcongr
  have HT : 0 ≤ H*T := by positivity
  have m := hp.mul (τ := ψ + δ + 6.002) he (ψ1.trans (by norm_num)) (δ1.trans (by norm_num))
    (by calc ψ*δ ≤ 1.3*10^7*100 := by gcongr
          _ ≤ _ := by norm_num)
    PE0 (PE.trans (by linarith [show K ≤ (2:ℝ)^89 by linarith [show (1:ℝ)/2 ≤ 2^89 by norm_num]])) le_rfl
  have up := abs_add_le C (P*E)
  have dn := abs_sub_abs_le_abs_sub C (-(P*E))
  rw [abs_neg, sub_neg_eq_add] at dn
  rw [hC] at up dn
  have lo : K - H*T ≤ |C + P*E| := by linarith
  refine ⟨hc.add m (γ1.trans (by norm_num)) (by norm_num at ψ1 δ1 ⊢; linarith) ?_ ?_ ?_, by linarith, by linarith⟩
  · rw [hC]; norm_num [-abs_nonneg] at *; linarith
  · rw [hC]; norm_num [-abs_nonneg] at *; linarith
  · rw [hC]
    have a : (ψ + δ + 6.002)*|P*E| ≤ (ψ + δ + 6.002)*(H*T) := by gcongr
    have b : τ*(K - H*T) ≤ τ*|C + P*E| := by gcongr
    linarith

theorem const_words : ∀ p ∈ [((⟨0x3e124925#32, 0xb1db6db7#32⟩ : DF), (1/7 : ℚ), (1/8 : ℚ)),
    (⟨0xbe2aaaab#32, 0x31aaaaab#32⟩, -1/6, 1/4), (⟨0x3e4ccccd#32, 0xb14ccccd#32⟩, 1/5, 1/16),
    (⟨0xbe800000#32, 0x00000000#32⟩, -1/4, 0), (⟨0x3eaaaaab#32, 0xb22aaaab#32⟩, 1/3, 1/4),
    (⟨fneg 0x3f000000#32, 0x00000000#32⟩, -1/2, 0), (⟨0xbe000000#32, 0x00000000#32⟩, -1/8, 0)],
    finite p.1.hi ∧ finite p.1.lo ∧ |Real32.rv p.1.lo| ≤ 1/2^24*|Real32.rv p.1.hi| ∧
      |Real32.rv p.1.hi + Real32.rv p.1.lo - p.2.1| ≤ p.2.2/2^48*|p.2.1| := by
  unfold finite; decide +kernel

theorem const_near {c : DF} {q g : ℚ} (h : (c, q, g) ∈ [((⟨0x3e124925#32, 0xb1db6db7#32⟩ : DF), (1/7 : ℚ), (1/8 : ℚ)),
    (⟨0xbe2aaaab#32, 0x31aaaaab#32⟩, -1/6, 1/4), (⟨0x3e4ccccd#32, 0xb14ccccd#32⟩, 1/5, 1/16),
    (⟨0xbe800000#32, 0x00000000#32⟩, -1/4, 0), (⟨0x3eaaaaab#32, 0xb22aaaab#32⟩, 1/3, 1/4),
    (⟨fneg 0x3f000000#32, 0x00000000#32⟩, -1/2, 0), (⟨0xbe000000#32, 0x00000000#32⟩, -1/8, 0)]) : Rel c (q:ℝ) (g:ℝ) := by
  obtain ⟨f1, f2, s, e⟩ := const_words _ h
  dsimp only at f1 f2 s e
  have s := (Rat.cast_le (K := ℝ)).mpr s
  have e := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at s e
  refine ⟨⟨f1, f2, ?_⟩, ?_⟩
  · rw [Softsign.real_rv, Softsign.real_rv]; exact s
  · unfold dv
    rw [Softsign.real_rv, Softsign.real_rv]; exact e

/-- `-1/2 + E/3 - E^2/4 + ...`. -/
noncomputable def factorR (E : ℝ) : ℝ :=
  -1/2 + (1/3 + (-1/4 + (1/5 + (-1/6 + (1/7 + (-1/8 + tailR E*E)*E)*E)*E)*E)*E)*E

theorem Rel.high_near (h : Rel e E δ) (E0 : 0 < E) (δ1 : δ ≤ 1000) : |real e.hi - E| ≤ 1.001/2^24*E := by
  have a := h.err
  have b := h.lo (δ1.trans (by norm_num))
  rw [abs_of_pos E0] at a b
  have c := abs_add_le (dv e - E) (-real e.lo)
  rw [abs_neg, show dv e - E + -real e.lo = real e.hi - E by unfold dv; ring] at c
  have : δ/2^48*E ≤ 1000/2^48*E := by gcongr
  norm_num [-abs_nonneg] at *; linarith

/-- The first step, with a single precision tail. -/
theorem start_near (he : Rel e E δ) (E0 : 1/2^55 ≤ E) (E1 : E ≤ 0.13534) (δ1 : δ ≤ 100) :
    Rel (asif_df_add_f ⟨0xbe000000#32, 0x00000000#32⟩ (fmul e.hi (tail e.hi))) (-1/8 + tailR E*E) (1.3*10^7) ∧
      1/10 ≤ |-1/8 + tailR E*E| ∧ |-1/8 + tailR E*E| ≤ 0.1426 := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  have hh := he.high_near Ep (δ1.trans (by norm_num))
  obtain ⟨ft, et, bt⟩ := tail_near he.ok.hi Ep.le E1 hh
  have c := const_near (c := ⟨0xbe000000#32, 0x00000000#32⟩) (q := -1/8) (g := 0) (by simp)
  push_cast at c
  generalize tail e.hi = t at *
  have tb := abs_near et
  have hb := abs_near hh
  rw [abs_of_pos Ep] at hb
  have a1 : |E*(real t - tailR E)| ≤ E*(0.31/2^24) := by rw [abs_mul, abs_of_pos Ep]; gcongr
  have a2 : |(real e.hi - E)*real t| ≤ 1.001/2^24*E*0.1301 := by
    rw [abs_mul]
    have : |real t| ≤ 0.1301 := by norm_num [-abs_nonneg] at *; linarith
    gcongr
  have a3 : |tailR E*E| ≤ 0.13*E := by rw [abs_mul, abs_of_pos Ep]; gcongr
  have s := abs_add_le (E*(real t - tailR E)) ((real e.hi - E)*real t)
  rw [show E*(real t - tailR E) + (real e.hi - E)*real t = real e.hi*real t - tailR E*E by ring] at s
  have m0 := abs_near s
  obtain ⟨fm, em⟩ := mul_real he.ok.hi ft (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  generalize fmul e.hi t = m at *
  have a4 := abs_add_le (real m - real e.hi*real t) (real e.hi*real t - tailR E*E)
  rw [sub_add_sub_cancel] at a4
  have E2 : (1:ℝ)/2^149 ≤ 1/2^80*E := by
    calc (1:ℝ)/2^149 ≤ 1/2^80*(1/2^55) := by norm_num
      _ ≤ _ := by gcongr
  have near : |real m - tailR E*E| ≤ 0.6/2^24*E := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have mb := abs_near near
  have mb' := abs_le.mp mb
  have tb' := abs_le.mp a3
  have near' := abs_le.mp near
  have big : 0.1 ≤ |-1/8 + real m| ∧ |-1/8 + real m| ≤ 0.15 := by
    constructor
    · refine le_trans ?_ (neg_le_abs _)
      norm_num at *; linarith
    · rw [abs_le]; norm_num at *; constructor <;> linarith
  have eight : |(-1/8:ℝ)| = 1/8 := by rw [neg_div, abs_neg, abs_of_pos (by norm_num)]
  have r := c.addf (q := m) (τ := 4) fm (by norm_num) (by rw [eight]; norm_num at big ⊢; linarith [big.1])
    (by rw [eight]; norm_num [-abs_nonneg] at *; linarith) (by rw [eight]; norm_num at big ⊢; linarith [big.1])
  have lo : 0.107 ≤ |-1/8 + tailR E*E| := by
    refine le_trans ?_ (neg_le_abs _)
    norm_num at *; linarith
  refine ⟨⟨r.ok, ?_⟩, by linarith, ?_⟩
  · have e1 := r.err
    have a := abs_add_le (dv (asif_df_add_f ⟨0xbe000000#32, 0x00000000#32⟩ m) - (-1/8 + real m)) (real m - tailR E*E)
    rw [show dv (asif_df_add_f ⟨0xbe000000#32, 0x00000000#32⟩ m) - (-1/8 + real m) + (real m - tailR E*E) =
      dv (asif_df_add_f ⟨0xbe000000#32, 0x00000000#32⟩ m) - (-1/8 + tailR E*E) by ring] at a
    have big := big.2
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  · have := abs_add_le (-1/8) (tailR E*E)
    rw [eight] at this
    norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-- **The polynomial** `-1/2 + E/3 - ...`, for `|x| ≥ 2` and for `|x| ≥ 4`. -/
theorem factor_near (he : Rel e E δ) (E0 : 1/2^55 ≤ E) (δ0 : 0 ≤ δ) :
    (E ≤ 0.13534 → δ ≤ 26 → Rel (factor e) (factorR E) 98.8) ∧ (E ≤ 0.0184 → δ ≤ 100 → Rel (factor e) (factorR E) 4.61) := by
  have c7 := const_near (c := ⟨0x3e124925#32, 0xb1db6db7#32⟩) (q := 1/7) (g := 1/8) (by simp)
  have c6 := const_near (c := ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩) (q := -1/6) (g := 1/4) (by simp)
  have c5 := const_near (c := ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩) (q := 1/5) (g := 1/16) (by simp)
  have c4 := const_near (c := ⟨0xbe800000#32, 0x00000000#32⟩) (q := -1/4) (g := 0) (by simp)
  have c3 := const_near (c := ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩) (q := 1/3) (g := 1/4) (by simp)
  have c2 := const_near (c := ⟨fneg 0x3f000000#32, 0x00000000#32⟩) (q := -1/2) (g := 0) (by simp)
  push_cast at c2 c3 c4 c5 c6 c7
  have ab (n : ℝ) (hn : 0 < n) : |-1/n| = 1/n ∧ |1/n| = 1/n := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]; exact ⟨rfl, rfl⟩
  constructor
  · intro E1 δ1
    have δ2 : δ ≤ 100 := by linarith
    obtain ⟨r8, l8, h8⟩ := start_near he E0 E1 δ2
    obtain ⟨r7, l7, h7⟩ := step_near (T := 0.13534) (τ := 2031000) c7 r8 he E0 E1 l8 h8 (ab 7 (by norm_num)).2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r6, l6, h6⟩ := step_near (T := 0.13534) (H := 0.1622) (τ := 308300) c6 r7 he E0 E1 l7 (h7.trans (by norm_num))
      (ab 6 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r5, l5, h5⟩ := step_near (T := 0.13534) (H := 0.1887) (τ := 45170) c5 r6 he E0 E1 l6 (h6.trans (by norm_num))
      (ab 5 (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r4, l4, h4⟩ := step_near (T := 0.13534) (H := 0.2256) (τ := 6294) c4 r5 he E0 E1 l5 (h5.trans (by norm_num))
      (ab 4 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r3, l3, h3⟩ := step_near (T := 0.13534) (H := 0.2806) (τ := 817.6) c3 r4 he E0 E1 l4 (h4.trans (by norm_num))
      (ab 3 (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    exact ((step_near (T := 0.13534) (H := 0.3714) (τ := 98.8) c2 r3 he E0 E1 l3 (h3.trans (by norm_num))
      (ab 2 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)).1)
  · intro E1 δ2
    obtain ⟨r8, l8, -⟩ := start_near he E0 (E1.trans (by norm_num)) δ2
    have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
    have h8 : |-1/8 + tailR E*E| ≤ 0.1274 := by
      have t := (tail_near he.ok.hi Ep.le (E1.trans (by norm_num)) (he.high_near Ep (δ2.trans (by norm_num)))).2.2
      have a := abs_add_le (-1/8) (tailR E*E)
      have b : |tailR E*E| ≤ 0.13*0.0184 := by rw [abs_mul, abs_of_pos Ep]; gcongr
      rw [(ab 8 (by norm_num)).1] at a
      norm_num [-abs_nonneg, -abs_mul] at a b ⊢; linarith
    obtain ⟨r7, l7, h7⟩ := step_near (T := 0.0184) (τ := 217000) c7 r8 he E0 E1 l8 h8 (ab 7 (by norm_num)).2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r6, l6, h6⟩ := step_near (T := 0.0184) (H := 0.1453) (τ := 3546) c6 r7 he E0 E1 l7 (h7.trans (by norm_num))
      (ab 6 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r5, l5, h5⟩ := step_near (T := 0.0184) (H := 0.1694) (τ := 61.2) c5 r6 he E0 E1 l6 (h6.trans (by norm_num))
      (ab 5 (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r4, l4, h4⟩ := step_near (T := 0.0184) (H := 0.2032) (τ := 5.8) c4 r5 he E0 E1 l5 (h5.trans (by norm_num))
      (ab 4 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    obtain ⟨r3, l3, h3⟩ := step_near (T := 0.0184) (H := 0.2538) (τ := 4.96) c3 r4 he E0 E1 l4 (h4.trans (by norm_num))
      (ab 3 (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)
    exact ((step_near (T := 0.0184) (H := 0.3381) (τ := 4.61) c2 r3 he E0 E1 l3 (h3.trans (by norm_num))
      (ab 2 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      δ0 δ2 (by norm_num) (by norm_num; linarith)).1)

theorem link {C Q q : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 0.13534) (h : |Q| ≤ q) : |C + Q*E| ≤ |C| + q*0.13534 := by
  have q0 := (abs_nonneg _).trans h
  refine (abs_add_le _ _).trans ?_
  have : |Q*E| ≤ q*0.13534 := by rw [abs_mul, abs_of_nonneg E0]; gcongr
  linarith

theorem factorR_range (E0 : 0 ≤ E) (E1 : E ≤ 0.13534) : 0.44 ≤ |factorR E| ∧ |factorR E| ≤ 1/2 := by
  have ab (n : ℝ) (hn : 0 < n) : |-1/n| = 1/n ∧ |1/n| = 1/n := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]; exact ⟨rfl, rfl⟩
  have t13 : |1/13 + (-1/14)*E| ≤ 0.0867 :=
    (link E0 E1 (ab 14 (by norm_num)).1.le).trans (by rw [(ab 13 (by norm_num)).2]; norm_num)
  have t12 : |-1/12 + (1/13 + (-1/14)*E)*E| ≤ 0.0952 :=
    (link E0 E1 t13).trans (by rw [(ab 12 (by norm_num)).1]; norm_num)
  have t11 : |1/11 + (-1/12 + (1/13 + (-1/14)*E)*E)*E| ≤ 0.1038 :=
    (link E0 E1 t12).trans (by rw [(ab 11 (by norm_num)).2]; norm_num)
  have t10 : |-1/10 + (1/11 + (-1/12 + (1/13 + (-1/14)*E)*E)*E)*E| ≤ 0.1141 :=
    (link E0 E1 t11).trans (by rw [(ab 10 (by norm_num)).1]; norm_num)
  have t9 : |tailR E| ≤ 0.1266 := by
    rw [show tailR E = 1/9 + (-1/10 + (1/11 + (-1/12 + (1/13 + (-1/14)*E)*E)*E)*E)*E by unfold tailR; ring]
    exact (link E0 E1 t10).trans (by rw [(ab 9 (by norm_num)).2]; norm_num)
  have t8 : |-1/8 + tailR E*E| ≤ 0.1422 := (link E0 E1 t9).trans (by rw [(ab 8 (by norm_num)).1]; norm_num)
  have t7 : |1/7 + (-1/8 + tailR E*E)*E| ≤ 0.1622 := (link E0 E1 t8).trans (by rw [(ab 7 (by norm_num)).2]; norm_num)
  have t6 : |-1/6 + (1/7 + (-1/8 + tailR E*E)*E)*E| ≤ 0.1887 :=
    (link E0 E1 t7).trans (by rw [(ab 6 (by norm_num)).1]; norm_num)
  have t5 : |1/5 + (-1/6 + (1/7 + (-1/8 + tailR E*E)*E)*E)*E| ≤ 0.2256 :=
    (link E0 E1 t6).trans (by rw [(ab 5 (by norm_num)).2]; norm_num)
  have t4 : |-1/4 + (1/5 + (-1/6 + (1/7 + (-1/8 + tailR E*E)*E)*E)*E)*E| ≤ 0.2806 :=
    (link E0 E1 t5).trans (by rw [(ab 4 (by norm_num)).1]; norm_num)
  unfold factorR
  generalize -1/4 + (1/5 + (-1/6 + (1/7 + (-1/8 + tailR E*E)*E)*E)*E)*E = Q at *
  have q := abs_le.mp t4
  have a : |Q*E| ≤ 0.2806*0.13534 := by rw [abs_mul, abs_of_nonneg E0]; gcongr
  have a := abs_le.mp a
  have lo : 0 ≤ 1/3 + Q*E := by norm_num at a ⊢; linarith [a.1]
  have hi : 1/3 + Q*E ≤ 0.372 := by norm_num at a ⊢; linarith [a.2]
  have m1 : 0 ≤ (1/3 + Q*E)*E := by positivity
  have m2 : (1/3 + Q*E)*E ≤ 0.372*0.13534 := by gcongr
  rw [abs_of_nonpos (by norm_num at m2 ⊢; linarith)]
  constructor <;> norm_num at m2 ⊢ <;> linarith

/-- The polynomial is the start of the series of `log(1 + E)`. -/
theorem truncation (E0 : 0 < E) (E1 : E ≤ 0.13534) : |log (1 + E) - (E + E*E*factorR E)| ≤ (E^14/15 + 1.2*E^17)*E := by
  have b := abs_log_sub_add_sum_range_le (x := -E) (by rw [abs_neg, abs_of_pos E0]; norm_num at E1 ⊢; linarith) 17
  rw [abs_neg, abs_of_pos E0, sub_neg_eq_add] at b
  have S : ∑ i ∈ Finset.range 17, (-E)^(i+1)/((i:ℝ)+1) = -(E - E^2/2 + E^3/3 - E^4/4 + E^5/5 - E^6/6 + E^7/7 - E^8/8 +
      E^9/9 - E^10/10 + E^11/11 - E^12/12 + E^13/13 - E^14/14 + E^15/15 - E^16/16 + E^17/17) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [S] at b
  have r : E^(17+1)/(1 - E) ≤ 1.17*(E^17*E) := by
    rw [div_le_iff₀ (by norm_num at E1 ⊢; linarith), show E^(17+1) = E^17*E by ring]
    have : 1 ≤ 1.17*(1 - E) := by norm_num at E1 ⊢; linarith
    have P : 0 ≤ E^17*E := by positivity
    calc E^17*E = E^17*E*1 := by ring
      _ ≤ E^17*E*(1.17*(1 - E)) := by gcongr
      _ = _ := by ring
  have b := abs_le.mp (b.trans r)
  have e : E + E*E*factorR E = E - E^2/2 + E^3/3 - E^4/4 + E^5/5 - E^6/6 + E^7/7 - E^8/8 + E^9/9 - E^10/10 + E^11/11 -
      E^12/12 + E^13/13 - E^14/14 := by unfold factorR tailR; ring
  rw [e, show (E^14/15 + 1.2*E^17)*E = E^15/15 + 1.2*(E^17*E) by ring]
  have one : E ≤ 1 := by norm_num at E1; linarith
  have q1 : 0 ≤ E^17*E := by positivity
  have q2 : E^17 ≤ E^16 := pow_le_pow_of_le_one E0.le one (by norm_num)
  have q3 : E^16 ≤ E^15 := pow_le_pow_of_le_one E0.le one (by norm_num)
  have q4 : 0 ≤ E^17 := by positivity
  have q5 : 0 ≤ E^16 := by positivity
  generalize E^17*E = Z at *
  obtain ⟨b1, b2⟩ := b
  rw [abs_le]
  constructor <;> norm_num at b1 b2 ⊢ <;> linarith

/-- From the polynomial to the logarithm. -/
theorem to_log {r : DF} {G L η ρ σ τ : ℝ} (hr : Rel r G σ) (_E0 : 0 < E) (L0 : 0 < L) (near : |L - G| ≤ η/2^48*E) (hρ : E ≤ ρ*L)
    (η0 : 0 ≤ η) (σ0 : 0 ≤ σ) (num : σ*(1 + η*ρ/2^48) + η*ρ ≤ τ) : Rel r L τ := by
  refine ⟨hr.ok, ?_⟩
  have G1 : |G| ≤ (1 + η*ρ/2^48)*L := by
    have a := abs_near (x := G) (y := L) (le_of_eq_of_le (abs_sub_comm _ _) near)
    rw [abs_of_pos L0] at a
    have : η/2^48*E ≤ η/2^48*(ρ*L) := by gcongr
    calc |G| ≤ L + η/2^48*(ρ*L) := by linarith
      _ = _ := by ring
  have a := abs_add_le (dv r - G) (G - L)
  rw [sub_add_sub_cancel, abs_sub_comm G L] at a
  rw [abs_of_pos L0]
  calc |dv r - L| ≤ σ/2^48*|G| + η/2^48*E := by linarith [hr.err]
    _ ≤ σ/2^48*((1 + η*ρ/2^48)*L) + η/2^48*(ρ*L) := by gcongr
    _ = (σ*(1 + η*ρ/2^48) + η*ρ)/2^48*L := by ring
    _ ≤ τ/2^48*L := by gcongr

/-- The last two operations, for an `E` that is not tiny. `H` bounds the polynomial, and `T` bounds `E`. -/
theorem sum_near {ψ T τ : ℝ} (he : Rel e E δ) (hf : Rel (factor e) (factorR E) ψ) (E0 : 1/2^28 ≤ E) (E1 : E ≤ T)
    (T1 : T ≤ 0.13534) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 100) (ψ0 : 0 ≤ ψ) (ψ1 : ψ ≤ 100) (τ0 : 0 ≤ τ)
    (num : δ + (2*δ + ψ + 12.004)*(T/2) + 1.01*(3 + 3*(T/2)) ≤ τ*(1 - T/2)) :
    Rel (bySeries e) (E + E*E*factorR E) τ := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  obtain ⟨F0, F1⟩ := factorR_range Ep.le (E1.trans T1)
  have E2 : |E*E| = E*E := abs_of_pos (by positivity)
  have sq : (1:ℝ)/2^56 ≤ E*E := by
    calc (1:ℝ)/2^56 = 1/2^28*(1/2^28) := by norm_num
      _ ≤ _ := by gcongr
  have T1' : T ≤ 1 := T1.trans (by norm_num)
  have E3 : E ≤ 1 := E1.trans T1'
  have sq1 : E*E ≤ 1 := by
    calc E*E ≤ 1*1 := by gcongr
      _ = 1 := by norm_num
  have m := he.mul (τ := 2*δ + 6.002) he (δ1.trans (by norm_num)) (δ1.trans (by norm_num))
    (by calc δ*δ ≤ 100*100 := by gcongr
          _ ≤ _ := by norm_num) (by rw [E2]; exact le_trans (by norm_num) sq) (by rw [E2]; exact sq1.trans (by norm_num)) (by linarith)
  have PF : |E*E*factorR E| = E*E*|factorR E| := by rw [abs_mul, E2]
  have m2 := m.mul (τ := 2*δ + ψ + 12.004) hf (by norm_num at δ1 ⊢; linarith) (ψ1.trans (by norm_num))
    (by calc (2*δ + 6.002)*ψ ≤ (2*100 + 6.002)*100 := by gcongr
          _ ≤ _ := by norm_num)
    (by rw [PF]
        calc (1:ℝ)/2^59 ≤ 1/2^56*0.44 := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [PF]
        calc E*E*|factorR E| ≤ 1*(1/2) := by gcongr
          _ ≤ _ := by norm_num) (by linarith)
  have T0 : 0 ≤ T := Ep.le.trans E1
  have small : |E*E*factorR E| ≤ T/2*E := by
    rw [PF]
    calc E*E*|factorR E| ≤ T*E*(1/2) := by gcongr
      _ = _ := by ring
  have up := abs_add_le E (E*E*factorR E)
  have dn := abs_sub_abs_le_abs_sub E (-(E*E*factorR E))
  rw [abs_neg, sub_neg_eq_add] at dn
  rw [abs_of_pos Ep] at up dn
  have lo : (1 - T/2)*E ≤ |E + E*E*factorR E| := by linarith
  have TE : T/2*E ≤ 0.13534/2*E := by gcongr
  refine he.add m2 (δ1.trans (by norm_num)) (by norm_num at δ1 ψ1 ⊢; linarith) ?_ ?_ ?_
  · rw [abs_of_pos Ep]; norm_num [-abs_nonneg] at *; linarith
  · rw [abs_of_pos Ep]; norm_num [-abs_nonneg] at *; linarith
  · rw [abs_of_pos Ep]
    have a : (2*δ + ψ + 12.004)*|E*E*factorR E| ≤ (2*δ + ψ + 12.004)*(T/2*E) := by gcongr
    have b : τ*((1 - T/2)*E) ≤ τ*|E + E*E*factorR E| := by gcongr
    have c := mul_le_mul_of_nonneg_right num Ep.le
    have d : (δ + (2*δ + ψ + 12.004)*(T/2) + 1.01*(3 + 3*(T/2)))*E = δ*E + (2*δ + ψ + 12.004)*(T/2*E) + 1.01*(3*E + 3*(T/2*E)) := by
      ring
    rw [d, mul_assoc] at c
    linarith

/-- The same for a tiny `E`, where the second word of the square may be lost. -/
theorem sum_tiny (he : Rel e E δ) (hf : Rel (factor e) (factorR E) 100) (E0 : 1/2^55 ≤ E) (E1 : E ≤ 1/2^28)
    (δ1 : δ ≤ 100) : Rel (bySeries e) (E + E*E*factorR E) (δ + 4) := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  obtain ⟨F0, F1⟩ := factorR_range Ep.le (E1.trans (by norm_num))
  have e1 := (he.hi (δ1.trans (by norm_num))).2
  have e2 := he.lo (δ1.trans (by norm_num))
  have p1 := (hf.hi (by norm_num)).2
  have p2 := hf.lo (by norm_num)
  have err := he.err
  have perr := hf.err
  rw [abs_of_pos Ep] at e1 e2 err
  obtain ⟨S, hS⟩ : ∃ S, S = E*E := ⟨_, rfl⟩
  have S0 : (1:ℝ)/2^110 ≤ S := by
    rw [hS]
    calc (1:ℝ)/2^110 = 1/2^55*(1/2^55) := by norm_num
      _ ≤ _ := by gcongr
  have S1 : S ≤ 1/2^28*E := by rw [hS]; gcongr
  have S2 : S ≤ 1/2^56 := S1.trans (by
    calc 1/2^28*E ≤ 1/2^28*(1/2^28) := by gcongr
      _ = _ := by norm_num)
  have δE : δ/2^48*E ≤ 100/2^48*E := by gcongr
  obtain ⟨g1, g2, g3, g4, g5⟩ := mul_crude (A := 1.001*E) (B := 1.001*E) (M := 1.01*S) he.ok.hi he.ok.lo he.ok.hi he.ok.lo
    (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by rw [hS, show 1.001*E*(1.001*E) = 1.001^2*(E*E) by ring]; gcongr; norm_num) (by norm_num at *; linarith)
  have q1 := product_near (a := dv e) (b := dv e) (V := E) (U := E) (δ := 100) (ε := 100) (by rw [abs_of_pos Ep]; linarith)
    (by rw [abs_of_pos Ep]; linarith) (by norm_num)
  rw [← hS, abs_of_pos (by linarith [show (0:ℝ) < 1/2^110 by positivity] : 0 < S)] at q1
  generalize factorR E = F at *
  have f1 : |real (factor e).hi| ≤ 0.51 := by norm_num [-abs_nonneg] at *; linarith
  have f2 : |real (factor e).lo| ≤ 1/2^16*1 := by norm_num [-abs_nonneg] at *; linarith
  have f3 : |dv (factor e)| ≤ 0.52 := by
    have := abs_add_le (real (factor e).hi) (real (factor e).lo)
    change |dv (factor e)| ≤ _ at this
    norm_num [-abs_nonneg] at *; linarith
  have r1 : |dv (asif_df_mul e e) - S| ≤ 1/2^29*S := by
    have a := abs_add_le (dv (asif_df_mul e e) - dv e*dv e) (dv e*dv e - S)
    rw [sub_add_sub_cancel] at a
    norm_num [-abs_nonneg, -abs_mul, -abs_mul_abs_self] at *; linarith
  unfold bySeries
  generalize factor e = f at *
  generalize asif_df_mul e e = r at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := mul_crude (A := 16*S) (B := 1) (M := 16*S) g1 g2 hf.ok.hi hf.ok.lo
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith) (by linarith) f2 (by linarith)
    (by norm_num at *; linarith)
  generalize asif_df_mul r f = t at *
  have S0' : 0 < S := lt_of_lt_of_le (by positivity) S0
  have a1 : |(dv r - S)*dv f| ≤ 1/2^29*S*0.52 := by rw [abs_mul]; gcongr
  have a2 : |S*(dv f - F)| ≤ S*(100/2^48*(1/2)) := by
    rw [abs_mul, abs_of_pos S0']
    have : |dv f - F| ≤ 100/2^48*(1/2) := perr.trans (by gcongr)
    gcongr
  have near : |dv t - S*F| ≤ 1/2^53*E := by
    have b := abs_add_le (dv t - dv r*dv f) ((dv r - S)*dv f + S*(dv f - F))
    have c := abs_add_le ((dv r - S)*dv f) (S*(dv f - F))
    rw [show dv t - dv r*dv f + ((dv r - S)*dv f + S*(dv f - F)) = dv t - S*F by ring] at b
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have SF : |S*F| ≤ 1/2^28*E := by
    rw [abs_mul, abs_of_pos S0']
    calc S*|F| ≤ S*1 := by gcongr; linarith
      _ ≤ _ := by linarith
  have hh := abs_add_le (real e.hi) (real t.hi)
  have hl := (he.hi (δ1.trans (by norm_num))).1
  rw [abs_of_pos Ep] at hl
  have hd := abs_sub_abs_le_abs_sub (real e.hi) (-real t.hi)
  rw [abs_neg, sub_neg_eq_add] at hd
  obtain ⟨o, g⟩ := Asin.df_add_real (L := 1/2^24*1.0001*E + 1/2^8*S) he.ok.hi he.ok.lo h1 h2
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  have b1 := abs_add_le (dv (asif_df_add e t) - (dv e + dv t)) ((dv e - E) + (dv t - S*F))
  have b2 := abs_add_le (dv e - E) (dv t - S*F)
  rw [show dv (asif_df_add e t) - (dv e + dv t) + ((dv e - E) + (dv t - S*F)) = dv (asif_df_add e t) - (E + S*F) by ring] at b1
  have big := abs_sub_abs_le_abs_sub E (-(S*F))
  rw [abs_neg, sub_neg_eq_add, abs_of_pos Ep] at big
  have total : |dv (asif_df_add e t) - (E + S*F)| ≤ δ/2^48*E + 3.1/2^48*E := by
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  rw [← hS]
  refine total.trans ?_
  have : (δ + 4)/2^48*((1 - 1/2^28)*E) ≤ (δ + 4)/2^48*|E + S*F| := by
    have δ0 : 0 ≤ δ := by
      by_contra n
      have : δ/2^48*E < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (not_le.mp n) (by positivity)) Ep
      linarith [abs_nonneg (dv e - E)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans ?_ this
  have e : (δ + 4)/2^48*((1 - 1/2^28)*E) = δ/2^48*E + (4 - (δ + 4)/2^28)/2^48*E := by ring
  rw [e]
  have : 3.1 ≤ 4 - (δ + 4)/2^28 := by norm_num at δ1 ⊢; linarith
  gcongr

/-- **The logarithm by its series**, for `|x| ≥ 2` and for `|x| ≥ 4`. -/
theorem series_near (he : Rel e E δ) (E0 : 1/2^55 ≤ E) (δ0 : 0 ≤ δ) :
    (E ≤ 0.13534 → δ ≤ 26 → Rel (bySeries e) (log (1 + E)) (δ + 34)) ∧
      (E ≤ 0.0184 → δ ≤ 100 → Rel (bySeries e) (log (1 + E)) (δ + 6.5)) := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  have L0 : 0 < log (1 + E) := log_pos (by linarith)
  obtain ⟨fA, fB⟩ := factor_near he E0 δ0
  -- The logarithm is not much smaller than `E`.
  have large {T η : ℝ} (E1 : E ≤ T) (T1 : T ≤ 0.13534) (η0 : 0 ≤ η) (hη : E^14/15 + 1.2*E^17 ≤ η/2^48) :
      |log (1 + E) - (E + E*E*factorR E)| ≤ η/2^48*E ∧ (1 - T/2 - η/2^48)*E ≤ log (1 + E) := by
    have t := (truncation Ep (E1.trans T1)).trans (mul_le_mul_of_nonneg_right hη Ep.le)
    refine ⟨t, ?_⟩
    obtain ⟨-, F1⟩ := factorR_range Ep.le (E1.trans T1)
    have T0 : 0 ≤ T := Ep.le.trans E1
    have a : |E*E*factorR E| ≤ T/2*E := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < E*E)]
      calc E*E*|factorR E| ≤ T*E*(1/2) := by gcongr
        _ = _ := by ring
    have a := abs_le.mp a
    have b := abs_le.mp t
    rw [show (1 - T/2 - η/2^48)*E = E - T/2*E - η/2^48*E by ring]
    linarith [a.1, b.1]
  constructor
  · intro E1 δ1
    have δ2 : δ ≤ 100 := by linarith
    obtain ⟨near, low⟩ := large (η := 13.7) E1 le_rfl (by norm_num) (by
      calc E^14/15 + 1.2*E^17 ≤ 0.13534^14/15 + 1.2*0.13534^17 := by gcongr
        _ ≤ _ := by norm_num)
    have ρ : E ≤ 1.0727*log (1 + E) := by norm_num at low ⊢; linarith
    rcases le_total (1/2^28) E with big | tiny
    · have s := sum_near (T := 0.13534) (τ := δ + 17.4) he (fA E1 δ1) big E1 le_rfl δ0 δ2 (by norm_num) (by norm_num) (by linarith)
        (by norm_num; linarith)
      exact to_log s Ep L0 near ρ (by norm_num) (by linarith) (by norm_num; linarith)
    · have s := sum_tiny he ((fA E1 δ1).mono (by norm_num)) E0 tiny δ2
      exact to_log s Ep L0 near ρ (by norm_num) (by linarith) (by norm_num; linarith)
  · intro E1 δ1
    obtain ⟨near, low⟩ := large (T := 0.0184) (η := 1/2^10) E1 (by norm_num) (by norm_num) (by
      calc E^14/15 + 1.2*E^17 ≤ 0.0184^14/15 + 1.2*0.0184^17 := by gcongr
        _ ≤ _ := by norm_num)
    have ρ : E ≤ 1.01*log (1 + E) := by norm_num at low ⊢; linarith
    rcases le_total (1/2^28) E with big | tiny
    · have s := sum_near (T := 0.0184) (τ := δ + 6.2) he (fB E1 δ1) big E1 (by norm_num) δ0 δ1 (by norm_num) (by norm_num) (by linarith)
        (by norm_num; linarith)
      exact to_log s Ep L0 near ρ (by norm_num) (by linarith) (by norm_num; linarith)
    · have s := sum_tiny he ((fB E1 δ1).mono (by norm_num)) E0 tiny δ1
      exact to_log s Ep L0 near ρ (by norm_num) (by linarith) (by norm_num; linarith)

/-! ### The logarithm by the table -/

theorem ln2_words : Rel ⟨0x3f317218#32, 0xb102e308#32⟩ (log 2) (1/10) := by
  have w : finite 0x3f317218#32 ∧ finite 0xb102e308#32 ∧ |Real32.rv 0xb102e308#32| ≤ 1/2^24*|Real32.rv 0x3f317218#32| ∧
      |Real32.rv 0x3f317218#32 + Real32.rv 0xb102e308#32 - 878668439483319573618263538048/2^100| ≤ 1/2^52 := by
    unfold finite; decide +kernel
  obtain ⟨f1, f2, s, e⟩ := w
  have L := ln2_near
  have l := ln2_bounds
  have s := (Rat.cast_le (K := ℝ)).mpr s
  have e := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at s e
  refine ⟨⟨f1, f2, by rw [Softsign.real_rv, Softsign.real_rv]; exact s⟩, ?_⟩
  have e : |dv ⟨0x3f317218#32, 0xb102e308#32⟩ - 878668439483319573618263538048/2^100| ≤ 1/2^52 := by
    unfold dv; rw [Softsign.real_rv, Softsign.real_rv]; exact e
  rw [abs_of_pos (by linarith : 0 < log 2)]
  unfold ln2 at L
  have L := abs_le.mp L
  have e := abs_le.mp e
  norm_num at L e l ⊢
  rw [abs_le]; constructor <;> linarith [L.1, L.2, e.1, e.2, l.1, l.2]

/-- From `log2` to the natural logarithm, with the error of the argument. `A` is the absolute error of `log2`. -/
theorem to_natural {r : DF} {Y' Y A τ : ℝ} (o : Ok r) (A0 : 0 ≤ A) (A1 : A ≤ 100)
    (h : |dv r - log Y'*(1/log 2)| ≤ A/2^48) (Y1 : 1.13 ≤ Y) (Y2 : Y ≤ 2) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1000)
    (hY : |Y' - Y| ≤ τ/2^48*Y) :
    Rel (asif_df_mul r ⟨0x3f317218#32, 0xb102e308#32⟩) (log Y) ((A*0.6932 + 1.001*τ)/log Y + 6.11) := by
  have l := ln2_bounds
  have Yp : 0 < Y := by linarith
  have L0 : 0.11 ≤ log Y := by
    have a := one_sub_inv_le_log_of_pos Yp
    have : Y⁻¹ ≤ (1.13)⁻¹ := inv_anti₀ (by norm_num) Y1
    norm_num at *; linarith
  have L1 : log Y ≤ 1 := (log_le_sub_one_of_pos Yp).trans (by linarith)
  -- The error of the argument.
  obtain ⟨t, ht⟩ : ∃ t, t = τ/2^48 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1/2^38 := by rw [ht, div_le_iff₀ (by positivity)]; norm_num; linarith
  rw [← ht] at hY
  have near : |log Y' - log Y| ≤ 1.0001*t := by
    have b := abs_le.mp hY
    have ρ1 : (1 - t)*Y ≤ Y' := by linarith [b.1]
    have ρ2 : Y' ≤ (1 + t)*Y := by linarith [b.2]
    have P : 0 < Y' := lt_of_lt_of_le (mul_pos (by norm_num at t1; linarith) Yp) ρ1
    have q1 : Y'/Y ≤ 1 + t := by rwa [div_le_iff₀ Yp]
    have q2 : Y/Y' ≤ 1 + 1.0001*t := by
      rw [div_le_iff₀ P]
      have : 1 ≤ (1 + 1.0001*t)*(1 - t) := by
        have : t*t ≤ 1/2^38*t := by gcongr
        norm_num at this ⊢; linarith
      calc Y = 1*Y := (one_mul _).symm
        _ ≤ (1 + 1.0001*t)*(1 - t)*Y := by gcongr
        _ = (1 + 1.0001*t)*((1 - t)*Y) := by ring
        _ ≤ _ := by gcongr
    have a1 := log_le_sub_one_of_pos (div_pos P Yp)
    have a2 := log_le_sub_one_of_pos (div_pos Yp P)
    rw [log_div P.ne' Yp.ne'] at a1
    rw [log_div Yp.ne' P.ne'] at a2
    rw [abs_le]; constructor <;> linarith
  -- The binary logarithm.
  obtain ⟨T, hT⟩ : ∃ T, T = log Y/log 2 := ⟨_, rfl⟩
  have l0 : 0 < log 2 := by linarith
  have TL : T*log 2 = log Y := by rw [hT]; field_simp
  have T0 : 0 < T := by rw [hT]; positivity
  have i1 : 1/log 2 ≤ 1.4429 := by rw [div_le_iff₀ l0]; norm_num at l ⊢; linarith [l.1]
  have err : |dv r - T| ≤ (A + 1.4431*τ)/2^48 := by
    have a := abs_add_le (dv r - log Y'*(1/log 2)) ((log Y' - log Y)*(1/log 2))
    rw [show dv r - log Y'*(1/log 2) + (log Y' - log Y)*(1/log 2) = dv r - T by rw [hT]; ring] at a
    have b : |(log Y' - log Y)*(1/log 2)| ≤ 1.0001*t*1.4429 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1/log 2)]; gcongr
    have c : 1.0001*t*1.4429 ≤ 1.4431*t := by norm_num; linarith
    rw [add_div, mul_div_assoc, ← ht]; linarith
  have R : Rel r T ((A + 1.4431*τ)/T) := by
    refine ⟨o, err.trans (le_of_eq ?_)⟩
    rw [abs_of_pos T0]; field_simp
  have T1 : 0.15 ≤ T := by rw [hT, le_div_iff₀ l0]; norm_num at l L0 ⊢; linarith [l.2]
  have num : A + 1.4431*τ ≤ 2000 := by norm_num at *; linarith
  have big : (A + 1.4431*τ)/T ≤ 2^14 := by rw [div_le_iff₀ T0]; norm_num at T1 ⊢; linarith
  have m := R.mul (τ := (A*0.6932 + 1.001*τ)/log Y + 6.11) ln2_words (big.trans (by norm_num)) (by norm_num)
    (by calc (A + 1.4431*τ)/T*(1/10) ≤ 2^14*(1/10) := by gcongr
          _ ≤ _ := by norm_num)
    (by rw [TL, abs_of_pos (by linarith)]; exact le_trans (by norm_num) L0)
    (by rw [TL, abs_of_pos (by linarith)]; exact L1.trans (by norm_num)) (by
      have e : (A + 1.4431*τ)/T = (A + 1.4431*τ)*log 2/log Y := by rw [hT]; field_simp
      have : (A + 1.4431*τ)*log 2/log Y ≤ (A*0.6932 + 1.001*τ)/log Y := by
        have : (A + 1.4431*τ)*log 2 ≤ (A + 1.4431*τ)*0.6932 := by gcongr; linarith [l.2]
        gcongr; norm_num at this ⊢; linarith
      rw [e]; linarith)
  rwa [TL] at m

/-- A word below `2 + 2^-22` is at most 2. -/
theorem below_two {w : W} (_fw : finite w) (h : real w < 2 + 1/2^22) : real w ≤ 2 := by
  by_contra n
  have n := not_le.mp n
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨c1, c2, c3⟩ := val_code w
  unfold real at n h
  rw [lt_div_iff₀ T] at n
  rw [div_lt_iff₀ T] at h
  have n : 2^150 < val w := by
    have : ((2^150 : ℤ) : ℝ) < val w := by push_cast; norm_num at n ⊢; linarith
    exact_mod_cast this
  have h : val w < 2^150 + 2^127 := by
    have : (val w : ℝ) < ((2^150 + 2^127 : ℤ) : ℝ) := by push_cast; norm_num at h ⊢; linarith
    exact_mod_cast this
  have v1 : value F.n 0x40000000 = 2^150 := by decide +kernel
  have v2 : value F.n 0x40000001 = 2^150 + 2^127 := by decide +kernel
  have a : 0x40000001 ≤ w.toNat % 2^31 := by
    by_contra m
    have : value F.n (w.toNat % 2^31) ≤ value F.n 0x40000000 := value_le.mpr (by omega)
    rw [v1, ← c1] at this
    omega
  have b : value F.n 0x40000001 ≤ value F.n (w.toNat % 2^31) := value_le.mpr a
  rw [v2, ← c1] at b
  omega

/-- **The logarithm by the table**, for `E = 1` and for a smaller `E`. -/
theorem log_near {τ : ℝ} (he : Rel e E δ) (E0 : 0.135 ≤ E) (E1 : E ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 100)
    (num : δ*E + 1.01*(1 + 2*E) ≤ τ*(1 + E)) (τ1 : τ ≤ 100) :
    Rel (byLog e) (log (1 + E)) ((41*0.6932 + 1.001*τ)/log (1 + E) + 6.11) ∧
    (E ≤ 1 - 1/2^22 → Rel (byLog e) (log (1 + E)) ((25*0.6932 + 1.001*τ)/log (1 + E) + 6.11)) := by
  have Ep : 0 < E := by linarith
  have aE : |E| = E := abs_of_pos Ep
  obtain ⟨f1, r1⟩ := one_word
  have aS : |E + 1| = E + 1 := abs_of_pos (by linarith)
  have τ0 : 0 ≤ τ := by
    by_contra n
    have : τ*(1 + E) < 0 := mul_neg_of_neg_of_pos (not_le.mp n) (by linarith)
    have : 0 ≤ δ*E := by positivity
    linarith
  have y := he.addf (q := 0x3f800000#32) (τ := τ) f1 (δ1.trans (by norm_num)) (by rw [r1, aE, aS]; linarith)
    (by rw [r1, aE, abs_one]; exact le_trans (by linarith : E + 1 ≤ 2) (by norm_num))
    (by rw [r1, aE, aS]; linarith)
  rw [r1] at y
  unfold byLog
  generalize asif_df_add_f e 0x3f800000#32 = y' at *
  have err := y.err
  rw [aS] at err
  have small : |real y'.lo| ≤ 1/2^24*|real y'.hi| := y.ok.small
  have H := (y.hi (τ1.trans (by norm_num))).2
  have H1 := (y.hi (τ1.trans (by norm_num))).1
  rw [aS] at H H1
  have dy : dv y' = real y'.hi + real y'.lo := rfl
  have e1 : |dv y' - (E + 1)| ≤ 100/2^48*(E + 1) := err.trans (by gcongr)
  have pos : 0 < real y'.hi := by
    by_contra n
    have n := not_lt.mp n
    have b := (abs_le.mp e1).1
    have c := (abs_le.mp small).2
    rw [abs_of_nonpos n] at c
    rw [dy] at b
    norm_num at b c; linarith
  rw [abs_of_pos pos] at small H H1
  have upper : real y'.hi ≤ E + 1 + 1/2^23 + 1/2^38 := by
    have b := (abs_le.mp e1).2
    have c := (abs_le.mp small).1
    rw [dy] at b
    norm_num at b c H ⊢; linarith
  have two : real y'.hi ≤ 2 := below_two y.ok.hi (by norm_num at upper ⊢; linarith)
  obtain ⟨o, n1, n2⟩ := log2_real y.ok (by norm_num at H1 E0 ⊢; linarith) two
  rw [add_comm 1 E]
  have go {A : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 100) (n : |dv (asif_mc_log2_df y') - log (dv y')*(1/log 2)| ≤ A/2^48) :=
    to_natural o A0 A1 n (Y := E + 1) (by norm_num at E0 ⊢; linarith) (by linarith) τ0 (τ1.trans (by norm_num)) err
  exact ⟨go (by norm_num) (by norm_num) n1, fun h => go (by norm_num) (by norm_num) (n2 (by norm_num at upper h ⊢; linarith))⟩

end Parts

/-! ### The branches -/

section Main
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIf.Softplus (negAbs scaled expPart factor bySeries byLog logPart finish ordinary ordinaryF ordinaryF_sound rateOf
  expAt sameAt low0 low1 lowWords)
open AsIf.Sigmoid1 (Span of_pointRange coverOk_sound pointIs pointOk)

/-- Numerical bounds of the exponential. -/
theorem exp_table : (0.36787 ≤ exp (-1) ∧ exp (-1) ≤ 0.36788) ∧ (0.1353 ≤ exp (-2) ∧ exp (-2) ≤ 0.13534) ∧ exp (-4) ≤ 0.0184 ∧
    (0.606 ≤ exp (-(1/2)) ∧ exp (-(1/2)) ≤ 0.607) ∧ (0.778 ≤ exp (-(1/4)) ∧ exp (-(1/4)) ≤ 0.78) := by
  have a1 := exp_neg_one_gt_d9
  have a2 := exp_neg_one_lt_d9
  have p1 := exp_pos (-1)
  have e2 : exp (-2) = exp (-1)*exp (-1) := by rw [← exp_add]; norm_num
  have e4 : exp (-4) = exp (-2)*exp (-2) := by rw [← exp_add]; norm_num
  have h2 : exp (-1) = exp (-(1/2))*exp (-(1/2)) := by rw [← exp_add]; norm_num
  have h4 : exp (-(1/2)) = exp (-(1/4))*exp (-(1/4)) := by rw [← exp_add]; norm_num
  have p2 := exp_pos (-(1/2))
  have p4 := exp_pos (-(1/4))
  have b1 : 0.36787 ≤ exp (-1) := by norm_num at a1 ⊢; linarith
  have b2 : exp (-1) ≤ 0.36788 := by norm_num at a2 ⊢; linarith
  have c1 : 0.1353 ≤ exp (-2) := by
    rw [e2]; calc (0.1353:ℝ) ≤ 0.36787*0.36787 := by norm_num
      _ ≤ _ := by gcongr
  have c2 : exp (-2) ≤ 0.13534 := by
    rw [e2]; calc exp (-1)*exp (-1) ≤ 0.36788*0.36788 := by gcongr
      _ ≤ _ := by norm_num
  have root {y a : ℝ} (hy : 0 < y) (a0 : 0 ≤ a) : (y*y ≤ a*a → y ≤ a) ∧ (a*a ≤ y*y → a ≤ y) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra n
      have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) a0 a0
      linarith
    · by_contra n
      have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) hy.le hy.le
      linarith
  have d1 : 0.606 ≤ exp (-(1/2)) := (root p2 (by norm_num)).2 (by rw [← h2]; norm_num at b1 ⊢; linarith)
  have d2 : exp (-(1/2)) ≤ 0.607 := (root p2 (by norm_num)).1 (by rw [← h2]; norm_num at b2 ⊢; linarith)
  refine ⟨⟨b1, b2⟩, ⟨c1, c2⟩, ?_, ⟨d1, d2⟩, ?_, ?_⟩
  · rw [e4]
    calc exp (-2)*exp (-2) ≤ 0.13534*0.13534 := by gcongr
      _ ≤ _ := by norm_num
  · exact (root p4 (by norm_num)).2 (by rw [← h4]; norm_num at d1 ⊢; linarith)
  · exact (root p4 (by norm_num)).1 (by rw [← h4]; norm_num at d2 ⊢; linarith)

/-- The computed logarithm is within `T*2^-48` of `log(1 + e^-|x|)`. -/
def Close (x : W) (T : ℝ) : Prop :=
  Ok (logPart x (expPart x)) ∧ |dv (logPart x (expPart x)) - log (1 + exp (-|real x|))| ≤ T/2^48

theorem series_test {x : W} (_fx : finite x) :
    BitVec.ule 0x40000000#32 (x &&& 0x7fffffff#32) = decide (2 ≤ |real x|) := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [BitVec.ule, mag_eq, decide_eq_decide]
  change 0x40000000 ≤ _ ↔ _
  rw [← value_le, ← (val_code x).1, show value F.n 0x40000000 = 2^150 by decide +kernel]
  unfold real
  rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T, show (2:ℝ)*2^149 = ((2^150 : ℕ) : ℝ) by push_cast; norm_num, Nat.cast_le]

theorem close_of_rel {x : W} {δ T : ℝ} (r : Rel (logPart x (expPart x)) (log (1 + exp (-|real x|))) δ)
    (h : δ*log (1 + exp (-|real x|)) ≤ T) : Close x T := by
  refine ⟨r.ok, r.err.trans ?_⟩
  rw [abs_of_pos (log_pos (by linarith [exp_pos (-|real x|)])), div_mul_eq_mul_div]
  gcongr

/-- `|x| ≥ 4`, and `|x| ≥ 2`. -/
theorem close_large {x : W} (fx : finite x) (hi : |real x| ≤ 38) :
    (4 ≤ |real x| → Close x ((23.502 + 2.15*|real x|)*log (1 + exp (-|real x|)))) ∧
    (2 ≤ |real x| → |real x| ≤ 4 → Close x (59.602*log (1 + exp (-|real x|)))) := by
  have e := exp_part fx hi
  have E0 : (1:ℝ)/2^55 ≤ exp (-|real x|) := exp_low.trans (exp_le_exp.mpr (by linarith))
  have L0 : 0 < log (1 + exp (-|real x|)) := log_pos (by linarith [exp_pos (-|real x|)])
  obtain ⟨-, ⟨-, x2⟩, x4, -, -⟩ := exp_table
  obtain ⟨s1, s2⟩ := series_near e E0 (by linarith [abs_nonneg (real x)])
  constructor
  · intro h
    have E1 : exp (-|real x|) ≤ 0.0184 := (exp_le_exp.mpr (by linarith)).trans x4
    have r := s2 E1 (by norm_num; linarith)
    refine close_of_rel (δ := 23.502 + 2.15*|real x|) ?_ le_rfl
    unfold logPart
    rw [series_test fx, decide_eq_true (by linarith), cond_t]
    exact r.mono (by norm_num; linarith)
  · intro h h'
    have E1 : exp (-|real x|) ≤ 0.13534 := (exp_le_exp.mpr (by linarith)).trans x2
    have r := s1 E1 (by norm_num; linarith)
    refine close_of_rel (δ := 59.602) ?_ le_rfl
    unfold logPart
    rw [series_test fx, decide_eq_true h, cond_t]
    exact r.mono (by norm_num; linarith)

/-- `|x| < 2`. `d` bounds the error of the exponential, `e1` the exponential, and `τ` the error of `1 + E`. -/
theorem close_small {x : W} (fx : finite x) (h2 : |real x| < 2) {d e1 τ : ℝ} (hd : 17.002 + 2.15*|real x| ≤ d) (d1 : d ≤ 22)
    (E1 : exp (-|real x|) ≤ e1) (top : e1 ≤ 1) (num : d*e1 + 1.01*(1 + 2*e1) ≤ τ*(1 + e1)) (τ1 : τ ≤ 15) :
    Close x (41*0.6932 + 1.001*τ + 6.11*log (1 + exp (-|real x|))) ∧
    (1/2^21 ≤ |real x| → Close x (25*0.6932 + 1.001*τ + 6.11*log (1 + exp (-|real x|)))) := by
  have A := abs_nonneg (real x)
  have e := (exp_part fx (h2.le.trans (by norm_num))).mono hd
  obtain ⟨-, ⟨x2, -⟩, -, -, -⟩ := exp_table
  have E0 : 0.1353 ≤ exp (-|real x|) := x2.trans (exp_le_exp.mpr (by linarith))
  have L0 : 0 < log (1 + exp (-|real x|)) := log_pos (by linarith [exp_pos (-|real x|)])
  have d0 : 17 ≤ d := by norm_num at hd; linarith
  have key : d*exp (-|real x|) + 1.01*(1 + 2*exp (-|real x|)) ≤ τ*(1 + exp (-|real x|)) := by
    have := mul_le_mul_of_nonneg_left E1 (show 0 ≤ d + 2.02 - τ by norm_num; linarith)
    norm_num at this num ⊢; linarith
  obtain ⟨n1, n2⟩ := log_near e (by norm_num at E0 ⊢; linarith) (E1.trans top) (by linarith) (by linarith) key (by linarith)
  have shape : logPart x (expPart x) = byLog (expPart x) := by
    unfold logPart; rw [series_test fx, decide_eq_false (not_le.mpr h2), cond_f]
  have join {K : ℝ} (r : Rel (byLog (expPart x)) (log (1 + exp (-|real x|))) ((K + 1.001*τ)/log (1 + exp (-|real x|)) + 6.11)) :
      Close x (K + 1.001*τ + 6.11*log (1 + exp (-|real x|))) := by
    rw [← shape] at r
    refine close_of_rel r (le_of_eq ?_)
    field_simp
  refine ⟨join n1, fun h => join (n2 ?_)⟩
  have b : 1 + |real x| ≤ exp |real x| := by linarith [add_one_le_exp |real x|]
  rw [exp_neg]
  have : (exp |real x|)⁻¹ ≤ (1 + 1/2^21)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  exact this.trans (by norm_num)

/-- From `log(1 + e^-|x|)` to the function. -/
theorem softplus_split (X : ℝ) : (X < 0 → softplus X = log (1 + exp (-|X|))) ∧
    (0 ≤ X → softplus X = |X| + log (1 + exp (-|X|)) ∧ log 2 ≤ softplus X) := by
  constructor
  · intro h; rw [abs_of_neg h, neg_neg]; rfl
  · intro h
    refine ⟨by rw [softplus_flip, abs_of_nonneg h]; rfl, ?_⟩
    unfold softplus
    have := one_le_exp h
    exact log_le_log (by norm_num) (by linarith)

theorem log_lower {E e : ℝ} (e0 : 0 ≤ e) (h : e ≤ E) : 2*e/(e + 2) ≤ log (1 + E) :=
  (le_log_one_add_of_nonneg e0).trans (log_le_log (by linarith) (by linarith))

/-- **The error of every branch**, relative to the function. -/
theorem rate_value {x : W} (fx : finite x) (hi : |real x| ≤ 38) {g : ℕ} (Z1 : 2^23/2^g ≤ |real x|) (Z2 : |real x| ≤ 2^24/2^g)
    (g18 : 18 ≤ g) (pos : 0 ≤ real x → 19 ≤ g ∧ real x ≤ 17.5) :
    ∃ T, Close x T ∧ T ≤ rateOf (decide (real x < 0)) g*softplus (real x) := by
  obtain ⟨⟨e1, e1'⟩, ⟨e2, e2'⟩, e4, ⟨eh, eh'⟩, ⟨eq, eq'⟩⟩ := exp_table
  have A := abs_nonneg (real x)
  have l := ln2_bounds
  have E := exp_pos (-|real x|)
  have L1 : log (1 + exp (-|real x|)) ≤ exp (-|real x|) := by
    have := log_le_sub_one_of_pos (show 0 < 1 + exp (-|real x|) by linarith); linarith
  have L0 : 0 < log (1 + exp (-|real x|)) := log_pos (by linarith)
  have E1 : exp (-|real x|) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have L2 : log (1 + exp (-|real x|)) ≤ log 2 := log_le_log (by linarith) (by linarith)
  obtain ⟨sn, sp⟩ := softplus_split (real x)
  obtain ⟨cl4, cl2⟩ := close_large fx hi
  have mono {a : ℝ} (h : a ≤ |real x|) : exp (-|real x|) ≤ exp (-a) := exp_le_exp.mpr (by linarith)
  have anti {a : ℝ} (h : |real x| ≤ a) : exp (-a) ≤ exp (-|real x|) := exp_le_exp.mpr (by linarith)
  -- Both signs, from an absolute error `T`.
  have both {T : ℝ} {r1 r2 : ℕ} (c : Close x T) (ra : rateOf true g = r1) (rb : rateOf false g = r2)
      (n1 : T ≤ r1*log (1 + exp (-|real x|)))
      (n2 : 0 ≤ real x → T ≤ r2*(|real x| + log (1 + exp (-|real x|))) ∨ T ≤ r2*log 2) :
      ∃ T, Close x T ∧ T ≤ rateOf (decide (real x < 0)) g*softplus (real x) := by
    refine ⟨T, c, ?_⟩
    rcases lt_or_ge (real x) 0 with h | h
    · rw [decide_eq_true h, ra, sn h]; exact n1
    · rw [decide_eq_false (not_lt.mpr h), rb]
      obtain ⟨s1, s2⟩ := sp h
      rcases n2 h with n | n
      · rw [s1]; exact n
      · exact n.trans (by gcongr)
  have big (h4 : 4 ≤ |real x|) {r1 : ℕ} (ra : rateOf true g = r1) (rb : 19 ≤ g → rateOf false g = 1)
      (h : 23.502 + 2.15*|real x| ≤ r1) : ∃ T, Close x T ∧ T ≤ rateOf (decide (real x < 0)) g*softplus (real x) := by
    refine ⟨_, cl4 h4, ?_⟩
    rcases lt_or_ge (real x) 0 with s | s
    · rw [decide_eq_true s, ra, sn s]; gcongr
    · obtain ⟨g19, top⟩ := pos s
      rw [decide_eq_false (not_lt.mpr s), rb g19, (sp s).1, Nat.cast_one, one_mul]
      rw [← abs_of_nonneg s] at top
      have a : exp (-|real x|) ≤ 0.0184 := (mono h4).trans e4
      calc (23.502 + 2.15*|real x|)*log (1 + exp (-|real x|)) ≤ (23.502 + 2.15*17.5)*0.0184 := by gcongr; exact L1.trans a
        _ ≤ 4 := by norm_num
        _ ≤ _ := by linarith
  rcases Nat.lt_or_ge g 26 with lt | ge
  · have cases : g = 18 ∨ g = 19 ∨ g = 20 ∨ g = 21 ∨ g = 22 ∨ g = 23 ∨ g = 24 ∨ g = 25 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [-abs_nonneg] at Z1 Z2
    · exact big (by linarith) (r1 := 106) (by decide) (by decide) (by norm_num at hi ⊢; linarith)
    · exact big (by linarith) (r1 := 93) (by decide) (by decide) (by norm_num; linarith)
    · exact big (by linarith) (r1 := 58) (by decide) (by decide) (by norm_num; linarith)
    · exact big Z1 (r1 := 41) (by decide) (by decide) (by norm_num; linarith)
    · refine both (cl2 Z1 Z2) (r1 := 60) (r2 := 5) (by decide) (by decide) ?_ fun _ => .inl ?_
      · norm_num; linarith
      · have := (mono Z1).trans e2'
        norm_num at this ⊢; linarith
    · have u := (mono Z1).trans e1'
      rcases lt_or_eq_of_le Z2 with lt | eq2
      · obtain ⟨-, c⟩ := close_small fx lt (d := 21.302) (τ := 7.02) (by norm_num; linarith) (by norm_num) u (by norm_num)
          (by norm_num) (by norm_num)
        have b := log_lower (by norm_num) (e2.trans (anti Z2))
        refine both (c (le_trans (by norm_num) Z1)) (r1 := 200) (r2 := 24) (by decide) (by decide) ?_ fun _ => .inl ?_ <;>
          norm_num at b u ⊢ <;> linarith
      · have u' := (mono (le_of_eq eq2.symm)).trans e2'
        refine both (cl2 eq2.ge (by rw [eq2]; norm_num)) (r1 := 200) (r2 := 24) (by decide) (by decide) ?_ fun _ => .inl ?_
        · norm_num; linarith
        · norm_num at u' ⊢; linarith
    · have u := (mono Z1).trans eh'
      obtain ⟨-, c⟩ := close_small fx (lt_of_le_of_lt Z2 (by norm_num)) (d := 19.152) (τ := 8.63) (by norm_num; linarith)
        (by norm_num) u (by norm_num) (by norm_num) (by norm_num)
      have b := log_lower (by norm_num) (e1.trans (anti Z2))
      refine both (c (le_trans (by norm_num) Z1)) (r1 := 91) (r2 := 37) (by decide) (by decide) ?_ fun _ => .inl ?_ <;>
        norm_num at b u ⊢ <;> linarith
    · have u := (mono Z1).trans eq'
      obtain ⟨-, c⟩ := close_small fx (lt_of_le_of_lt Z2 (by norm_num)) (d := 18.077) (τ := 9.38) (by norm_num; linarith)
        (by norm_num) u (by norm_num) (by norm_num) (by norm_num)
      have b := log_lower (by norm_num) (eh.trans (anti Z2))
      refine both (c (le_trans (by norm_num) Z1)) (r1 := 65) (r2 := 45) (by decide) (by decide) ?_ fun _ => .inl ?_ <;>
        norm_num at b u ⊢ <;> linarith
  · have G : (0:ℝ) < 2^g := by positivity
    have h4 : |real x| ≤ 1/4 := by
      refine Z2.trans ?_
      rw [div_le_iff₀ G]
      calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    obtain ⟨c1, c2⟩ := close_small fx (lt_of_le_of_lt h4 (by norm_num)) (d := 17.5395) (τ := 10.285) (by norm_num at h4 ⊢; linarith)
      (by norm_num) E1 le_rfl (by norm_num) (by norm_num)
    have b := log_lower (by norm_num) (eq.trans (anti h4))
    rcases Nat.lt_or_ge g 45 with lt | ge'
    · have h21 : 1/2^21 ≤ |real x| := by
        refine le_trans ?_ Z1
        rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have ra (n : Bool) : rateOf n g = cond n 57 48 := by
        unfold rateOf
        rw [show Nat.ble 45 g = false by rw [Bool.eq_false_iff]; intro c; have := Nat.le_of_ble_eq_true c; omega, cond_f,
          Nat.ble_eq_true_of_le ge, cond_t]
      refine both (c2 h21) (ra true) (ra false) ?_ fun _ => .inr ?_ <;> simp only [Bool.cond_true, Bool.cond_false] <;> norm_num at b l ⊢ <;> linarith [l.1, l.2]
    · have ra (n : Bool) : rateOf n g = 80 := by unfold rateOf; rw [Nat.ble_eq_true_of_le ge', cond_t]
      refine both c1 (ra true) (ra false) ?_ fun _ => .inr ?_ <;> norm_num at b l ⊢ <;> linarith [l.1, l.2]

/-- `asif_mc_rto_add3` rounds the sum once. -/
theorem rto_value {a b c : W} (fa : finite a) (fb : finite b) (fc : finite c) (a0 : 0 < real a) (a1 : real a ≤ 2^60)
    (small : 32*(|real b| + |real c|) ≤ real a) : Nearest (real a + real b + real c) (asif_mc_rto_add3 a b c) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have size (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  have r := AsIf.LogTools.rto_sum fa fb fc (by
      rw [← abs_of_pos a0, size, size, size, ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at small
      exact_mod_cast small)
    (by intro z; unfold real at a0; rw [z] at a0; simp at a0)
    (by
      rw [← abs_of_pos a0, size, div_le_iff₀ T] at a1
      have : ((val a).natAbs : ℝ) ≤ ((2^240 : ℕ) : ℝ) := a1.trans (by norm_num)
      exact_mod_cast this)
  dsimp only at r
  obtain ⟨ne, code, -⟩ := r
  have N := rounds_code (p := 0) (q := 0) ne (by rw [pow_zero, mul_one]; exact code)
  have V : ((val a + val b + val c : ℤ) : ℝ)/2^149*(2^0/2^0) = real a + real b + real c := by
    unfold real; push_cast; ring
  rw [V] at N
  have b1 := neg_abs_le (real b)
  have c1 := neg_abs_le (real c)
  have := abs_nonneg (real b)
  have := abs_nonneg (real c)
  rcases N with N | N
  · exact N.2
  · linarith [N.1]

theorem positive_test {x : W} (fx : finite x) : flt 0x00000000#32 x = decide (0 < real x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [Bool.eq_iff_iff, AsIf.Exp.flt_iff zero_word.1 fx, zero_word.2, decide_eq_true_eq]
  unfold real
  rw [lt_div_iff₀ T, zero_mul, Int.cast_pos]

/-- **The last sum is rounded once.** -/
theorem finish_value {x : W} (fx : finite x) {l : DF} (o : Ok l) (d0 : 0 < dv l) (d1 : dv l ≤ 2) (top : real x ≤ 2^10) :
    Nearest ((if 0 < real x then real x else 0) + dv l) (finish x l) := by
  have dl : dv l = real l.hi + real l.lo := rfl
  have s := o.small
  have hp : 0 < real l.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at s
    have := (abs_le.mp s).2
    norm_num at this; linarith
  rw [abs_of_pos hp] at s
  have s' := abs_le.mp s
  unfold AsIf.Softplus.finish
  rw [positive_test fx]
  by_cases p : 0 < real x
  · rw [decide_eq_true p, cond_t, ite_eq_left p]
    obtain ⟨q, e⟩ := two_real fx o.hi (by
      rw [abs_of_pos p, abs_of_pos hp]
      have : real l.hi ≤ 3 := by norm_num at s' ⊢; linarith [s'.1]
      exact (add_le_add top this).trans (by norm_num))
    generalize asif_df_2sum x l.hi = r at *
    have t := q.small
    have dr : dv r = real r.hi + real r.lo := rfl
    rw [dr] at e
    have rp : 0 < real r.hi := by
      by_contra n
      rw [abs_of_nonpos (not_lt.mp n)] at t
      have := (abs_le.mp t).2
      norm_num at this; linarith
    rw [abs_of_pos rp] at t
    have t' := abs_le.mp t
    have N := rto_value q.hi q.lo o.lo rp (by norm_num at s' t' top ⊢; linarith [s'.1, t'.1]) (by
      norm_num [-abs_nonneg] at s s' t t' ⊢; linarith [s'.1, t'.2])
    rwa [e, add_assoc, ← dl] at N
  · rw [decide_eq_false p, cond_f, ite_eq_right p, zero_add]
    rcases Softsign.nearest_sum o.hi o.lo (by rw [← dl]; exact d0.ne') with N | N
    · exact N.2
    · rw [← dl] at N; linarith [N.1]

/-- The result of the ordinary branch. -/
theorem ordinary_value {x : W} (fx : finite x) (top : real x ≤ 2^10) {T : ℝ} (c : Close x T)
    (small : T/2^48 ≤ 1/2*log (1 + exp (-|real x|))) : ∃ V, Nearest V (ordinary x) ∧ |V - softplus (real x)| ≤ T/2^48 := by
  obtain ⟨o, e⟩ := c
  have E := exp_pos (-|real x|)
  have E1 : exp (-|real x|) ≤ 1 := by rw [exp_le_one_iff]; linarith [abs_nonneg (real x)]
  have L0 : 0 < log (1 + exp (-|real x|)) := log_pos (by linarith)
  have L1 : log (1 + exp (-|real x|)) ≤ 1 := by
    have := log_le_sub_one_of_pos (show 0 < 1 + exp (-|real x|) by linarith); linarith
  have b := abs_le.mp (e.trans small)
  have N := finish_value fx o (by linarith [b.1]) (by linarith [b.2]) top
  refine ⟨_, N, ?_⟩
  obtain ⟨sn, sp⟩ := softplus_split (real x)
  rcases lt_trichotomy (real x) 0 with h | h | h
  · rw [ite_eq_right (by linarith), zero_add, sn h]; exact e
  · rw [ite_eq_right (by linarith), zero_add, (sp h.ge).1]
    rw [show |real x| + log (1 + exp (-|real x|)) = log (1 + exp (-|real x|)) by rw [h]; simp]
    exact e
  · rw [ite_eq_left h, (sp h.le).1]
    nth_rewrite 1 [abs_of_pos h]
    rw [show real x + dv (logPart x (expPart x)) - (real x + log (1 + exp (-|real x|))) =
      dv (logPart x (expPart x)) - log (1 + exp (-|real x|)) by ring]
    exact e

theorem ends_real : finite 0x418c0000#32 ∧ real 0x418c0000#32 = 17.5 ∧ finite (fneg 0x42d00000#32) ∧
    real (fneg 0x42d00000#32) = -104 ∧ finite (fneg 0x42180000#32) ∧ real (fneg 0x42180000#32) = -38 :=
  ⟨by unfold finite; decide, (real_const (q := 35/2) (by decide +kernel)).trans (by norm_num),
    by unfold finite; decide, (real_const (q := -104) (by decide +kernel)).trans (by norm_num),
    by unfold finite; decide, (real_const (q := -38) (by decide +kernel)).trans (by norm_num)⟩

/-- The code of a word from the size of its value. -/
theorem code_below {x : W} {c n : ℕ} (hc : value F.n c = n) (h : (n:ℝ)/2^149 > |real x|) : x.toNat % 2^31 < c := by
  have T : (0:ℝ) < 2^149 := by positivity
  by_contra m
  have a : value F.n c ≤ (val x).natAbs := by rw [(val_code x).1]; exact value_le.mpr (not_lt.mp m)
  rw [hc] at a
  unfold real at h
  rw [abs_div, abs_of_pos T, abs_int, gt_iff_lt, div_lt_div_iff_of_pos_right T, Nat.cast_lt] at h
  omega

theorem getD_small {b : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a ≤ b) (i : ℕ) : l.getD i 0 ≤ b := by
  change (l[i]?).getD 0 ≤ b
  cases e : l[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? e)

theorem rate_small {neg : Bool} {g : ℕ} : rateOf neg g ≤ 200 := by
  unfold rateOf
  cases Nat.ble 45 g
  · cases Nat.ble 26 g
    · rw [cond_f, cond_f]
      have all : ∀ n : Bool, ∀ a ∈ AsIf.Softplus.rates n, a ≤ 200 := by decide
      exact getD_small _ (all neg) _
    · rw [cond_f, cond_t]; cases neg <;> decide
  · rw [cond_t]; decide

/-- **`2^-27 ≤ |x|` up to the ends of the range**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x32000000 ≤ x.toNat % 2^31) (top : real x < 17.5) (low : -38 < real x)
    (soft : x ∉ AsIf.Softplus.hardWords) : Nearest (softplus (real x)) (ordinary x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have hi : |real x| < 38 := by rw [abs_lt]; constructor <;> linarith
  have h2 : x.toNat % 2^31 < 0x42180000 := code_below (n := 38*2^149) (by decide +kernel) (by
    rw [show ((38*2^149 : ℕ) : ℝ)/2^149 = 38 by norm_num]; exact hi)
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have sr := AsIfReal.Expm1.sign_word hX
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ AsIf.Softplus.spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · exact coverOk_sound AsIf.Softplus.spans_cover.2 h1 h2 hg (by rw [cond_t]; omega)
    · have p : 0 ≤ real x := by by_contra c; have := sr.mp (not_le.mp c); omega
      have h3 : x.toNat % 2^31 < 0x418c0000 := code_below (n := 35*2^148) (by decide +kernel) (by
        rw [abs_of_nonneg p]; refine lt_of_lt_of_eq top ?_; push_cast; norm_num)
      exact coverOk_sound AsIf.Softplus.spans_cover.1 h1 h3 hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := AsIf.Softplus.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.Softplus.spans_fit r mem
  simp only [AsIf.Softplus.spanFits, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at fit
  obtain ⟨⟨⟨⟨sound, g18⟩, g19⟩, hrel⟩, sides⟩ := fit
  subst rg
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    exact point_nearest one_makes (ordinaryF_sound ok) hX trivial
  obtain ⟨F0, far⟩ := span_far (softplus_makes r.n 6 8) sound swept rlo rhi sk hX trivial
  have neg : (r.lo < 0) = (real x < 0) := by
    rw [sr, eq_iff_iff]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  obtain ⟨T', c, hT⟩ := rate_value fx hi.le Z1 Z2 g18 (fun p => ⟨by
    rcases g19 with h | h
    · exact h
    · rw [neg] at h; exact absurd p (not_le.mpr h), top.le⟩)
  have E := exp_pos (-|real x|)
  have L0 : 0 < log (1 + exp (-|real x|)) := log_pos (by linarith)
  have L1 : log (1 + exp (-|real x|)) ≤ 1 := by
    have : exp (-|real x|) ≤ 1 := by rw [exp_le_one_iff]; linarith [abs_nonneg (real x)]
    have := log_le_sub_one_of_pos (show 0 < 1 + exp (-|real x|) by linarith); linarith
  have R : ((rateOf (decide (real x < 0)) r.g : ℕ) : ℝ) ≤ 200 := by exact_mod_cast rate_small
  have hT' : T' ≤ 200*softplus (real x) := hT.trans (by gcongr)
  have small : T'/2^48 ≤ 1/2*log (1 + exp (-|real x|)) := by
    rw [div_le_iff₀ (by positivity)]
    obtain ⟨sn, sp⟩ := softplus_split (real x)
    rcases lt_or_ge (real x) 0 with h | h
    · rw [sn h] at hT'; norm_num; linarith
    · rw [(sp h).1] at hT'
      have a : |real x| ≤ 17.5 := by rw [abs_of_nonneg h]; exact top.le
      have l := ln2_bounds
      have : (1:ℝ)/2^26 ≤ exp (-|real x|) := by
        have : (1:ℝ)/2^26 = exp (-(log 2*(26:ℕ))) := by
          rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
        rw [this]; apply exp_le_exp.mpr; push_cast; norm_num at a l ⊢; linarith [l.1]
      have b := log_lower (by positivity) this
      norm_num at a b ⊢; linarith
  obtain ⟨V, N, near⟩ := ordinary_value fx (top.le.trans (by norm_num)) c small
  refine nearest_of_far N (near.trans ?_) far
  have dn : decide (r.lo < 0) = decide (real x < 0) := by rw [decide_eq_decide, neg]
  rw [hrel, dn, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have pw : (2:ℝ)^80 = 2^32*2^48 := by norm_num
  push_cast
  rw [pw]
  calc T'*(2^32*2^48) ≤ (rateOf (decide (real x < 0)) r.g*softplus (real x))*(2^32*2^48) := by gcongr
    _ = _ := by ring

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.Softplus.hardWords) : Nearest (softplus (real x)) (as_if_softplusf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Softplus.entries_ok x h
  unfold AsIf.Sigmoid1.hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  exact point_nearest one_makes ok.2 (word_real ok.1.2 ok.1.1) trivial

/-- `|x| < 2^-27`: both the function and the computed sum round to the word next to `ln 2`. -/
theorem tiny_rounds {x : W} (fx : finite x) (h : |real x| ≤ 1/2^27) : Nearest (softplus (real x)) (ordinary x) := by
  have A := abs_nonneg (real x)
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have E := exp_pos (-|real x|)
  have E1 : exp (-|real x|) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have L2 : log (1 + exp (-|real x|)) ≤ log 2 := log_le_log (by linarith) (by linarith)
  -- The function is close to `ln 2`.
  have flip : log 2 ≤ |real x| + log (1 + exp (-|real x|)) := by
    have := ((softplus_split |real x|).2 A)
    rw [abs_abs] at this
    rw [← this.1]; exact this.2
  have near : |softplus (real x) - log 2| ≤ 1/2^27 := by
    obtain ⟨sn, sp⟩ := softplus_split (real x)
    rcases lt_or_ge (real x) 0 with s | s
    · rw [sn s, abs_le]; constructor <;> linarith
    · rw [(sp s).1, abs_le]; constructor <;> linarith
  obtain ⟨c, -⟩ := close_small fx (h.trans_lt (by norm_num)) (d := 17.5395) (τ := 10.285) (by norm_num at h ⊢; linarith)
    (by norm_num) E1 le_rfl (by norm_num) (by norm_num)
  obtain ⟨V, N, e⟩ := ordinary_value fx ((le_abs_self _).trans (h.trans (by norm_num))) c (by
    rw [div_le_iff₀ (by positivity)]; norm_num at h l1 ⊢; linarith)
  -- The word next to `ln 2`.
  have w : real 0x3f317218#32 = 11629080/2^24 := (real_const (q := 11629080/2^24) (by decide +kernel)).trans (by norm_num)
  have key {Y : ℝ} (hY : |Y - log 2| ≤ 1/2^26) : Nearest Y 0x3f317218#32 := by
    have hY := abs_le.mp hY
    have r := rounds_self (y := Y) (x := 0x3f317218#32) (by decide) (by decide) (by
      rw [w, abs_lt, abs_of_pos (by norm_num)]
      norm_num at l1 l2 hY ⊢; constructor <;> linarith [hY.1, hY.2])
    rcases r with r | r
    · exact r.2
    · norm_num at l1 hY; linarith [r.1, hY.1]
  have hV : |V - log 2| ≤ 1/2^26 := by
    have a := abs_add_le (V - softplus (real x)) (softplus (real x) - log 2)
    rw [sub_add_sub_cancel] at a
    norm_num [-abs_nonneg] at a e near L2 l2 ⊢; linarith
  rw [N.unique (key hV)]
  exact key (near.trans (by norm_num))

theorem high_rounds {x : W} (h1 : x.toNat % 2^31 < 0x7f800000) (h : 17.5 ≤ real x) : Nearest (softplus (real x)) x := by
  have l := ln2_bounds
  have pos : 0 < real x := by norm_num at h; linarith
  have E := exp_pos (-real x)
  have e : exp (-real x) ≤ 1/2^25 := by
    have : (1:ℝ)/2^25 = exp (-(log 2*(25:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; norm_num at h l ⊢; linarith [l.2]
  have s := ((softplus_split (real x)).2 pos.le).1
  rw [abs_of_pos pos] at s
  have L0 : 0 < log (1 + exp (-real x)) := log_pos (by linarith)
  have L1 := log_le_sub_one_of_pos (show 0 < 1 + exp (-real x) by linarith)
  have r := rounds_self (y := softplus (real x)) (x := x) (by
    by_contra n
    have z : val x = 0 := by
      have := (val_code x).1
      rw [show x.toNat % 2^31 = 0 by omega, show value F.n 0 = 0 by decide +kernel] at this
      omega
    unfold real at pos; rw [z] at pos; simp at pos) h1 (by
    rw [s, abs_of_pos pos, abs_of_pos (by linarith)]
    norm_num at h e ⊢; linarith)
  rcases r with r | r
  · exact r.2
  · rw [s] at r; linarith [r.1]

/-- `log(1 + u)` is a little smaller than `u`. -/
theorem softplus_exp (X : ℝ) : softplus X ≤ exp X ∧ exp X - softplus X ≤ exp X/2*softplus X := by
  have E := exp_pos X
  have a := log_le_sub_one_of_pos (show 0 < 1 + exp X by linarith)
  have b := le_log_one_add_of_nonneg E.le
  unfold softplus
  refine ⟨by linarith, ?_⟩
  have : exp X ≤ (1 + exp X/2)*log (1 + exp X) := by
    calc exp X = (1 + exp X/2)*(2*exp X/(exp X + 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  linarith

theorem low_rounds {X : ℝ} (h : X ≤ -104) : Nearest (softplus X) 0#32 := by
  have l := ln2_bounds
  have e : exp X ≤ 1/2^150 := by
    have : (1:ℝ)/2^150 = exp (-(log 2*(150:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
  exact AsIfReal.nearest_zero ((softplus_exp X).1.trans e)

theorem exp_makes (n d : ℕ) : Makes (expAt n d) (fun _ => True) exp := by
  intro R z f hR h y hy _
  exact exp_is hy hR (argument_is z y) h

/-- **`-104 < x ≤ -38`**: no midpoint lies between the function and `e^x`. -/
theorem exp_rounds {x : W} (fx : finite x) (top : real x ≤ -38) (low : -104 < real x) :
    Nearest (softplus (real x)) (as_if_expf_cr x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have N := expf_correct fx
  have a : |real x| = -real x := abs_of_nonpos (by linarith)
  have h2 : x.toNat % 2^31 < 0x42d00000 := code_below (n := 104*2^149) (by decide +kernel) (by
    rw [show ((104*2^149 : ℕ) : ℝ)/2^149 = 104 by norm_num, a]; linarith)
  have h1 : 0x42180000 ≤ x.toNat % 2^31 := by
    have : value F.n 0x42180000 ≤ (val x).natAbs := by
      have b : 38 ≤ |real x| := by rw [a]; linarith
      unfold real at b
      rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T] at b
      rw [show value F.n 0x42180000 = 38*2^149 by decide +kernel]
      exact_mod_cast b
    rw [(val_code x).1] at this; exact value_le.mp this
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  -- One of the two spans.
  have go {r : Span} (rg : r.g = g) (sound : r.sound = true) (swept : r.part (softplusAt r.n 6 8) 0 r.count = true)
      (points : (r.skip.all fun j => sameAt r.g (r.lo + (j : ℤ)) ((lowWords.lookup j).getD 0#32)) = true)
      (rel : r.rel = 2^32) (rlo : r.lo ≤ s) (rhi : s < r.hi) : Nearest (softplus (real x)) (as_if_expf_cr x) := by
    subst rg
    by_cases sk : (s - r.lo).toNat ∈ r.skip
    · have ok := List.all_eq_true.mp points _ sk
      rw [sameAt, Bool.and_eq_true, show r.lo + ((s - r.lo).toNat : ℤ) = s by omega] at ok
      rw [N.unique (point_nearest (exp_makes 1 12) ok.1 hX trivial)]
      exact point_nearest (softplus_makes 1 12 14) ok.2 hX trivial
    · obtain ⟨F0, far⟩ := span_far (softplus_makes r.n 6 8) sound swept rlo rhi sk hX trivial
      refine nearest_of_far N ?_ far
      obtain ⟨b1, b2⟩ := softplus_exp (real x)
      rw [abs_of_nonneg (by linarith), rel]
      refine b2.trans ?_
      have : exp (real x) ≤ 1/2^50 := by
        have l := ln2_bounds
        have : (1:ℝ)/2^50 = exp (-(log 2*(50:ℕ))) := by
          rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
        rw [this]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
      refine mul_le_mul_of_nonneg_right ?_ F0.le
      push_cast
      norm_num at this ⊢; linarith
  have cases : g = 17 ∨ g = 18 := by omega
  have up : s ≤ -38*2^g := by
    have : (s:ℝ) ≤ ((-38*2^g : ℤ) : ℝ) := by rw [← hX]; push_cast; gcongr
    exact_mod_cast this
  have dn : -104*2^g < s := by
    have : ((-104*2^g : ℤ) : ℝ) < s := by rw [← hX]; push_cast; gcongr
    exact_mod_cast this
  rcases cases with rfl | rfl
  · exact go (r := low0) rfl AsIf.Softplus.low_sound.1 AsIf.Softplus.low0_clear AsIf.Softplus.low0_points rfl
      (by change (-13631487 : ℤ) ≤ s; omega) (by change s < (-8388607 : ℤ); omega)
  · exact go (r := low1) rfl AsIf.Softplus.low_sound.2 AsIf.Softplus.low1_clear AsIf.Softplus.low1_points rfl
      (by change (-16777215 : ℤ) ≤ s; omega) (by change s < (-9961471 : ℤ); omega)

end Main
end AsIfReal.Softplus

namespace AsIfReal
open AsIf AsIf.Softplus AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000

/-- **`as_if_softplusf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the result is
the binary32 number nearest to `log(1 + e^x)`, ties to even, with gradual underflow to zero. -/
theorem softplusf_correct {x : BitVec 32} (fx : finite x) : Nearest (log (1 + exp (real x))) (as_if_softplusf_cr x) := by
  have f := AsIf.Exp.fields fx
  obtain ⟨f1, r1, f2, r2, f3, r3⟩ := Softplus.ends_real
  change Nearest (Softplus.softplus (real x)) _
  by_cases hard : x ∈ hardWords
  · exact Softplus.hard_rounds hard
  by_cases hi : 17.5 ≤ real x
  · rw [unfolded, of_high (by omega) (by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_true hi)]
    exact Softplus.high_rounds (by omega) hi
  have hi' : fle 0x418c0000#32 x = false := by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_false hi
  by_cases lo : real x ≤ -104
  · rw [unfolded, of_low (by omega) hi' (by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_true lo)]
    exact Softplus.low_rounds lo
  have lo' : fle x (fneg 0x42d00000#32) = false := by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_false lo
  by_cases ex : real x ≤ -38
  · rw [unfolded, of_exp (by omega) hi' lo' (by rw [Sigmoid1.fle_real fx f3, r3]; exact decide_eq_true ex)]
    exact Softplus.exp_rounds fx ex (not_le.mp lo)
  have ex' : fle x (fneg 0x42180000#32) = false := by rw [Sigmoid1.fle_real fx f3, r3]; exact decide_eq_false ex
  rw [unfolded, of_ordinary (by omega) hi' lo' ex' hard]
  by_cases tiny : x.toNat % 2^31 < 0x32000000
  · refine Softplus.tiny_rounds fx ?_
    have T : (0:ℝ) < 2^149 := by positivity
    have a : (val x).natAbs ≤ value F.n 0x32000000 := by rw [(val_code x).1]; exact value_le.mpr (by omega)
    rw [show value F.n 0x32000000 = 2^122 by decide +kernel] at a
    unfold real
    rw [abs_div, abs_of_pos T, Softsign.abs_int, div_le_iff₀ T]
    have : ((val x).natAbs : ℝ) ≤ ((2^122 : ℕ) : ℝ) := by exact_mod_cast a
    refine this.trans ?_
    norm_num
  · exact Softplus.ordinary_rounds fx (by omega) (not_le.mp hi) (not_le.mp ex) hard

/-- The remaining inputs: `+inf` gives `+inf`, `-inf` gives `+0`, and a NaN gives a NaN. -/
theorem softplusf_special : as_if_softplusf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_softplusf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_softplusf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
