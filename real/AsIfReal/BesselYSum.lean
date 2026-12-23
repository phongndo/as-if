import AsIfReal.BesselJNearCode
import AsIfReal.BesselYConst
import AsIfReal.E1Log
import AsIfReal.Logcosh
import AsIfReal.StirlingPairs
import AsIf.MathCore.BesselYLog

/-!
The errors of the C code of `y0f` and `y1f` near zero, where it adds a logarithm: `2/π*log x*J_n x` and, for the order 1, `-2/(π*x)`.
-/

namespace AsIfReal.BesselY
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselJ Softsign AsIfReal.Erf
open AsIfReal.BesselI (fit_ok fit_mono fit_dv ok_word rat_le)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The logarithm -/

/-- The order of the words is that of the numbers. -/
theorem code_ge {a : BitVec 32} (small : a.toNat < 2^31) {c k : ℕ} (hv : value AsIf.EFT.Lane.F.n c = k) :
    c ≤ a.toNat ↔ (k:ℝ)/2^149 ≤ real a := by
  rw [Atan.real_of_code small, div_le_div_iff_of_pos_right (by positivity), ← value_le, hv]
  exact Nat.cast_le.symm

theorem code_fin {a : BitVec 32} (h : a.toNat < 0x7f800000) : finite a := by unfold finite; rw [F_sign, F_inf]; omega

theorem lnOf_near {x : W} (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fc00000) {M : ℝ} (hM : |log (real x)| ≤ M) (M1 : 77/100 ≤ M) (_ : M ≤ 200) :
    Fit (M*(1+1/2^20)+1/8) (lnOf x) ∧ |dv (lnOf x) - log (real x)| ≤ (73/10*M+73/10)/2^48 := by
  by_cases c : x.toNat ≤ 0x3fa00000
  · obtain ⟨g1, g2, g3, g4⟩ := E1.log_near x0 c
    change |dv (lnOf x) - _| ≤ _ at g3
    change |real (lnOf x).lo| ≤ _ at g4
    have n := abs_near g3
    have t := abs_add_le (dv (lnOf x)) (-real (lnOf x).lo)
    rw [abs_neg, show dv (lnOf x) + -real (lnOf x).lo = real (lnOf x).hi by unfold dv; ring] at t
    have l0 := abs_nonneg (log (real x))
    refine ⟨⟨g1, g2, ?_, ?_⟩, g3.trans ?_⟩
    · norm_num [-abs_nonneg] at *; linarith
    · refine g4.trans ?_
      norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
  · have h1 := (code_ge (a := x) (by omega) (c := 0x3fa00000) (k := 5*2^147) (by decide +kernel)).mp (by omega)
    have h2 := (code_ge (a := x) (by omega) (c := 0x3fc00001) (k := 12582913*2^126) (by decide +kernel)).not.mp (by omega)
    push_cast at h1 h2
    have h1 : 5/4 ≤ real x := le_trans (by norm_num) h1
    have h2 : real x < 2 := (not_le.mp h2).trans (by norm_num)
    obtain ⟨o, d⟩ := ok_word (code_fin (a := x) (by omega))
    have big : 1/2^7 ≤ log (real x) := by
      have := Real.le_log_one_add_of_nonneg (x := 1/4) (by norm_num)
      have := this.trans (log_le_log (by norm_num) (show (1:ℝ)+1/4 ≤ real x by linarith))
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨o', e⟩ := Logcosh.table_value o (show 1 ≤ real x by linarith) h2 (by rw [d]; exact big)
    rw [d] at e
    change Ok (lnOf x) at o'
    change |dv (lnOf x) - _| ≤ _ at e
    have p := (parts_of o').1
    have n := abs_near e
    refine ⟨fit_mono (fit_ok o') ?_, e.trans ?_⟩
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num; linarith

/-! ### `2/π` -/

theorem two_pi_words : |2/π - (real 0x3f22f983#32 + real 0x32dc9c88#32 + real 0x25a94fe1#32)| ≤ 1/2^70 := by
  have h : |(ratioN:ℚ)/2^140 - ((val 0x3f22f983#32 : ℚ)/2^149 + (val 0x32dc9c88#32 : ℚ)/2^149 + (val 0x25a94fe1#32 : ℚ)/2^149)| ≤ 1/2^71 := by
    decide +kernel
  have h : |(ratioN:ℝ)/2^140 - (real 0x3f22f983#32 + real 0x32dc9c88#32 + real 0x25a94fe1#32)| ≤ 1/2^71 := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this
    exact this
  have t := abs_sub_le (2/π) ((ratioN:ℝ)/2^140) (real 0x3f22f983#32 + real 0x32dc9c88#32 + real 0x25a94fe1#32)
  refine t.trans ((add_le_add ratio_fine h).trans (by norm_num))

theorem two_pi_sizes : finite 0x25a94fe1#32 ∧ Fit (63662/100000) (DF.mk 0x3f22f983#32 0x32dc9c88#32) ∧ |real 0x25a94fe1#32| ≤ 3/10^16 := by
  have h : ∀ w : W, ∀ q : ℚ, |(val w : ℚ)|/2^149 ≤ q → |real w| ≤ (q:ℝ) := fun w q h => by
    have := rat_le h
    push_cast at this
    unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; exact this
  refine ⟨by unfold finite; decide +kernel, ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_, ?_⟩, ?_⟩
  · refine (h _ (63662/100000) (by decide +kernel)).trans (by norm_num)
  · refine (h _ (3/10^8) (by decide +kernel)).trans (by norm_num)
  · refine (h _ (3/10^16) (by decide +kernel)).trans (by norm_num)

theorem ratio_size : 0 < 2/π ∧ 2/π ≤ 6367/10000 := by
  have := Real.pi_gt_d4
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; norm_num [-abs_nonneg] at *; linarith

theorem timesTwoPi_near {v : DF} {w : W} {P : ℝ} (F : Fit P v) (P0 : 1/2^40 ≤ P) (P1 : P ≤ 2^50) (fw : finite w)
    (hw : |real w - dv v| ≤ 1/2^20*P) :
    Fit (6368/10000*P) (timesTwoPi v w) ∧ |dv (timesTwoPi v w) - 2/π*dv v| ≤ 6367/10000*(72/10*P)/2^48 := by
  obtain ⟨f3, C, c3⟩ := two_pi_sizes
  have near := two_pi_words
  obtain ⟨G, g⟩ := mul_fit C F (by linarith) (by linarith)
  have dc : dv (DF.mk 0x3f22f983#32 0x32dc9c88#32) = real 0x3f22f983#32 + real 0x32dc9c88#32 := rfl
  rw [dc] at g
  have vb := fit_dv F
  have wb := abs_near hw
  have z1 := mul_le_abs (wb.trans (show |dv v| + 1/2^20*P ≤ (1+1/2^19)*P by norm_num [-abs_nonneg] at *; linarith)) c3
  have l := G.small
  have hi := G.big
  have s := abs_add_le (real w*real 0x25a94fe1#32) (real (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).lo)
  obtain ⟨f, e⟩ := fma_real fw f3 G.lo (by norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  have z2 := mul_le_abs hw c3
  have z3 := mul_le_abs near vb
  have dt : dv (timesTwoPi v w) = real (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).hi +
    real (fmaf w 0x25a94fe1#32 (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).lo) := rfl
  have dq : dv (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v) = real (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).hi +
    real (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).lo := rfl
  have fh := G.hi
  rw [dq] at g
  rw [dt]
  have fit : |real (fmaf w 0x25a94fe1#32 (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).lo)| ≤ (1+1/2^9)/2^24*(6368/10000*P) := by
    have := abs_near e
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  refine ⟨⟨fh, f, hi.trans (by linarith), fit⟩, ?_⟩
  clear fit fh f dt dq
  generalize real (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).hi = H at *
  generalize real (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).lo = L at *
  generalize real (fmaf w 0x25a94fe1#32 (asif_df_mul (DF.mk 0x3f22f983#32 0x32dc9c88#32) v).lo) = N at *
  generalize real 0x3f22f983#32 = a at *
  generalize real 0x32dc9c88#32 = b at *
  generalize real 0x25a94fe1#32 = c at *
  generalize real w = y at *
  generalize dv v = V at *
  have t1 := abs_add_le (H + L - (a+b)*V + (N - (y*c + L)) + (y - V)*c) (-((2/π - (a+b+c))*V))
  have t2 := abs_add_le (H + L - (a+b)*V + (N - (y*c + L))) ((y - V)*c)
  have t3 := abs_add_le (H + L - (a+b)*V) (N - (y*c + L))
  rw [abs_neg, show H + L - (a+b)*V + (N - (y*c + L)) + (y - V)*c + -((2/π - (a+b+c))*V) = H + N - 2/π*V by ring] at t1
  clear hi wb vb C F G near hw c3
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! ### Order 0 -/

theorem logSum_near {L J R : DF} {m A B lE e f lam j r : ℝ} (FL : Fit m L) (eL : |dv L - lam| ≤ lE/2^48) (FJ : Fit A J)
    (eJ : |dv J - j| ≤ e/2^48) (FR : Fit B R) (eR : |dv R - r| ≤ f/2^48) (m0 : 1/8 ≤ m) (m1 : m ≤ 2^10) (A0 : 1/2^10 ≤ A) (A1 : A ≤ 2^10)
    (B1 : B ≤ 2^10) (e1 : e ≤ 2^20) :
    finite (logSum L J R).hi ∧ finite (logSum L J R).lo ∧ |dv (logSum L J R) - (2/π*(lam*j) + r)| ≤
      (6367/10000*(lE*(1001/1000*A) + 1001/1000*m*e + 607/100*(m*A) + 721/100*(m*A)) + f + 303/100*(6368/10000*(m*A) + B))/2^48 := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans FR.big
  have lE0 : 0 ≤ lE := by have := (abs_nonneg _).trans eL; rw [le_div_iff₀ (by positivity)] at this; linarith
  have e0 : 0 ≤ e := by have := (abs_nonneg _).trans eJ; rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = m*A := ⟨_, rfl⟩
  have Y0 : 1/2^13 ≤ Y := by rw [hY]; calc (1:ℝ)/2^13 = 1/8*(1/2^10) := by norm_num
                                      _ ≤ _ := by gcongr
  have Y1 : Y ≤ 2^20 := by rw [hY]; calc m*A ≤ (2:ℝ)^10*2^10 := by gcongr
                                      _ = _ := by norm_num
  obtain ⟨G, g⟩ := mul_fit FL FJ (by rw [← hY]; linarith) (by rw [← hY]; linarith)
  rw [← hY] at G g
  -- The word that the third part of `2/π` multiplies.
  have h1 := mul_le_abs FL.big FJ.big
  have h2 := mul_le_abs FL.big FJ.small
  have h3 := mul_le_abs FL.small (fit_dv FJ)
  rw [← hY] at h1
  rw [show m*((1+1/2^9)/2^24*A) = (1+1/2^9)/2^24*Y by rw [hY]; ring] at h2
  rw [show (1+1/2^9)/2^24*m*((1+1/2^23)*A) = (1+1/2^9)/2^24*(1+1/2^23)*Y by rw [hY]; ring] at h3
  obtain ⟨fw, w1⟩ := mul_real FL.hi FJ.hi (h1.trans (by linarith))
  have w2 : |real (fmul L.hi J.hi) - dv (asif_df_mul L J)| ≤ 1/2^20*(Y*(1+1/2^19)) := by
    have t1 := abs_add_le (real (fmul L.hi J.hi) - real L.hi*real J.hi - real L.hi*real J.lo - real L.lo*dv J) (-(dv (asif_df_mul L J) - dv L*dv J))
    have t2 := abs_sub (real (fmul L.hi J.hi) - real L.hi*real J.hi - real L.hi*real J.lo) (real L.lo*dv J)
    have t3 := abs_sub (real (fmul L.hi J.hi) - real L.hi*real J.hi) (real L.hi*real J.lo)
    rw [abs_neg, show real (fmul L.hi J.hi) - real L.hi*real J.hi - real L.hi*real J.lo - real L.lo*dv J + -(dv (asif_df_mul L J) - dv L*dv J) =
      real (fmul L.hi J.hi) - dv (asif_df_mul L J) by unfold dv; ring] at t1
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  obtain ⟨T, t⟩ := timesTwoPi_near G (by linarith) (by linarith) fw w2
  obtain ⟨S, s⟩ := add_fit T FR (by linarith) (by linarith)
  refine ⟨S.hi, S.lo, ?_⟩
  change |dv (logSum L J R) - _| ≤ _ at s
  -- The product.
  have jb : |j| ≤ 1001/1000*A := by
    have n := abs_near (x := j) (y := dv J) ((abs_sub_comm _ _).trans_le eJ)
    have := fit_dv FJ
    norm_num [-abs_nonneg] at *; linarith
  have p1 := mul_le_abs (fit_dv FL) eJ
  have p2 := mul_le_abs eL jb
  obtain ⟨r0, r1⟩ := ratio_size
  have p : |dv (asif_df_mul L J) - lam*j| ≤ (lE*(1001/1000*A) + 1001/1000*m*e + 607/100*Y)/2^48 := by
    have t1 := abs_add_le (dv (asif_df_mul L J) - dv L*dv J + dv L*(dv J - j)) ((dv L - lam)*j)
    have t2 := abs_add_le (dv (asif_df_mul L J) - dv L*dv J) (dv L*(dv J - j))
    rw [show dv (asif_df_mul L J) - dv L*dv J + dv L*(dv J - j) + (dv L - lam)*j = dv (asif_df_mul L J) - lam*j by ring] at t1
    have me : 0 ≤ m*e := by positivity
    rw [show lE/2^48*(1001/1000*A) = lE*(1001/1000*A)/2^48 by ring] at p2
    rw [show (1+1/2^23)*m*(e/2^48) = (1+1/2^23)*(m*e)/2^48 by ring] at p1
    rw [show (lE*(1001/1000*A) + 1001/1000*m*e + 607/100*Y)/2^48 = lE*(1001/1000*A)/2^48 + 1001/1000*(m*e)/2^48 + 607/100*Y/2^48 by ring]
    have q1 : (1+1/2^23)*(m*e)/2^48 ≤ 1001/1000*(m*e)/2^48 := by gcongr; norm_num
    have q2 : (6+1/2^4)/2^48*Y ≤ 607/100*Y/2^48 := by norm_num; linarith
    linarith
  have q := mul_le_mul r1 p (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos r0, ← abs_mul] at q
  rw [← hY]
  generalize dv (logSum L J R) = o at *
  generalize dv (timesTwoPi (asif_df_mul L J) (fmul L.hi J.hi)) = u at *
  generalize dv (asif_df_mul L J) = v at *
  have t1 := abs_add_le (o - (u + dv R) + (u - 2/π*v) + 2/π*(v - lam*j)) (dv R - r)
  have t2 := abs_add_le (o - (u + dv R) + (u - 2/π*v)) (2/π*(v - lam*j))
  have t3 := abs_add_le (o - (u + dv R)) (u - 2/π*v)
  rw [show o - (u + dv R) + (u - 2/π*v) + 2/π*(v - lam*j) + (dv R - r) = o - (2/π*(lam*j) + r) by ring] at t1
  refine t1.trans ?_
  have lA : 0 ≤ lE*(1001/1000*A) := by positivity
  generalize lE*(1001/1000*A) = z1 at *
  generalize 1001/1000*m*e = z2 at *
  clear T S G FL FJ FR jb p p1 p2 w1 w2 h1 h2 h3 g eL eJ
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! ### Order 1 -/

theorem recipOf_near {x : W} (fx : finite x) (lo : 1/2^46 ≤ real x) (hi : real x ≤ 2^58) :
    Ok (recipOf x) ∧ |real x*dv (recipOf x) - 1| ≤ 705/100/2^48 := by
  obtain ⟨f1, one⟩ := Hypot1.real_one
  obtain ⟨o1, d1⟩ := ok_word f1
  obtain ⟨o2, d2⟩ := ok_word fx
  obtain ⟨o, -, e⟩ := Stirling.df_div_low o1 o2 lo hi (by change 1/2^4 ≤ |real 0x3f800000#32|; rw [one, abs_one]; norm_num)
    (by change |real 0x3f800000#32| ≤ 4; rw [one, abs_one]; norm_num)
  rw [d1, d2] at e
  change |real x*dv (recipOf x) - real 0x3f800000#32| ≤ (7/2^48+1/2^53)*|real 0x3f800000#32| at e
  rw [one, abs_one, mul_one] at e
  exact ⟨o, e.trans (by norm_num)⟩

/-- `log x*J - 1/x`, with all errors multiplied by `x`. -/
theorem innerOf_near {T : List DF} {x : W} {m A lE b lam j : ℝ} (fx : finite x) (x0 : 1/2^30 ≤ real x) (x1 : real x ≤ 2) (FL : Fit m (lnOf x))
    (eL : |dv (lnOf x) - lam| ≤ lE/2^48) (FJ : Fit (A*real x*(1+1/2^19)) (oddOf T x)) (eJ : |dv (oddOf T x) - j| ≤ b*real x/2^48)
    (m0 : 1/8 ≤ m) (m1 : m ≤ 2^10) (A0 : 1/2^10 ≤ A) (A1 : A ≤ 2^10) (b1 : b ≤ 2^20) :
    Fit ((m*A*real x + 1/real x)*(1+1/2^17)) (innerOf T x) ∧ real x * |dv (innerOf T x) - (lam*j - 1/real x)| ≤
      (lE*(1001/1000*A)*real x^2 + 1001/1000*m*b*real x^2 + 607/100*(m*A*real x^2) + 705/100 + 303/100*(m*A*real x^2 + 1))/2^48 := by
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact lt_of_lt_of_le (by positivity) x0
  obtain ⟨i, hi⟩ : ∃ i, i = 1/X := ⟨_, rfl⟩
  have Xi : X*i = 1 := by rw [hi]; field_simp
  have i0 : 0 < i := by rw [hi]; positivity
  have lE0 : 0 ≤ lE := by have := (abs_nonneg _).trans eL; rw [le_div_iff₀ (by positivity)] at this; linarith
  have b0 : 0 ≤ b := by
    have := (abs_nonneg _).trans eJ
    rw [← hX, le_div_iff₀ (by positivity), zero_mul] at this
    exact nonneg_of_mul_nonneg_left this X0
  obtain ⟨or, er⟩ := recipOf_near fx (le_trans (by norm_num) x0) (x1.trans (by norm_num))
  rw [← hX] at x0 x1 FJ eJ er
  rw [← hX, ← hi]
  have i1 : 1/2 ≤ i := by
    have := mul_le_mul_of_nonneg_right x1 i0.le
    rw [Xi] at this; linarith
  have i2 : i ≤ 2^30 := by rw [hi, div_le_iff₀ X0]; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = m*A*X := ⟨_, rfl⟩
  have mA : m*A ≤ 2^20 := by calc m*A ≤ (2:ℝ)^10*2^10 := by gcongr
                                  _ = _ := by norm_num
  have mA0 : 1/2^13 ≤ m*A := by calc (1:ℝ)/2^13 = 1/8*(1/2^10) := by norm_num
                                     _ ≤ _ := by gcongr
  have Y0 : 1/2^43 ≤ Y := by rw [hY]; calc (1:ℝ)/2^43 = 1/2^13*(1/2^30) := by norm_num
                                          _ ≤ _ := by gcongr
  have Y1 : Y ≤ 2^21 := by rw [hY]; calc m*A*X ≤ (2:ℝ)^20*2 := by gcongr
                                        _ = _ := by norm_num
  have eY : m*(A*X*(1+1/2^19)) = Y*(1+1/2^19) := by rw [hY]; ring
  obtain ⟨G, g⟩ := mul_fit FL FJ (by rw [eY]; norm_num [-abs_nonneg] at *; linarith) (by rw [eY]; norm_num [-abs_nonneg] at *; linarith)
  rw [eY] at G g
  -- The quotient.
  have dr : |dv (recipOf x)| ≤ (1+1/2^40)*i := by
    have n := abs_near er
    rw [abs_one, abs_mul, abs_of_pos X0] at n
    have := mul_le_mul_of_nonneg_left n i0.le
    rw [← mul_assoc, mul_comm i X, Xi, one_mul] at this
    refine this.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) i0.le
  have FR : Fit ((1+1/2^20)*i) ⟨fneg (recipOf x).hi, fneg (recipOf x).lo⟩ := by
    have p := parts_of or
    refine ⟨finite_neg or.hi, finite_neg or.lo, ?_, ?_⟩
    · dsimp only; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith
    · dsimp only; rw [real_neg, abs_neg]; refine (or.small.trans ?_); norm_num [-abs_nonneg] at *; linarith
  have dn : dv ⟨fneg (recipOf x).hi, fneg (recipOf x).lo⟩ = -dv (recipOf x) := by unfold dv; dsimp only; rw [real_neg, real_neg]; ring
  obtain ⟨S, s⟩ := add_fit G FR (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  rw [dn] at s
  change Fit _ (innerOf T x) at S
  change |dv (innerOf T x) - _| ≤ _ at s
  refine ⟨fit_mono S (by rw [← hY]; norm_num [-abs_nonneg] at *; linarith), ?_⟩
  -- The product.
  have jb : |j| ≤ 1001/1000*(A*X) := by
    have n := abs_near (x := j) (y := dv (oddOf T x)) ((abs_sub_comm _ _).trans_le eJ)
    have f := fit_dv FJ
    have AX : 1/2^10*X ≤ A*X := by gcongr
    have bX : b*X/2^48 ≤ 1/2^18*(1/2^10*X) := by
      calc b*X/2^48 ≤ 2^20*X/2^48 := by gcongr
        _ = _ := by ring
    generalize b*X/2^48 = z at *
    norm_num [-abs_nonneg] at *; linarith
  have p1 := mul_le_abs (fit_dv FL) eJ
  have p2 := mul_le_abs eL jb
  generalize dv (innerOf T x) = o at *
  generalize dv (asif_df_mul (lnOf x) (oddOf T x)) = v at *
  generalize dv (lnOf x) = l at *
  generalize dv (oddOf T x) = u at *
  generalize dv (recipOf x) = q at *
  have t1 := abs_add_le (o - (v + -q) + (v - l*u) + l*(u - j) + (l - lam)*j) (-(q - i))
  have t2 := abs_add_le (o - (v + -q) + (v - l*u) + l*(u - j)) ((l - lam)*j)
  have t3 := abs_add_le (o - (v + -q) + (v - l*u)) (l*(u - j))
  have t4 := abs_add_le (o - (v + -q)) (v - l*u)
  rw [abs_neg, show o - (v + -q) + (v - l*u) + l*(u - j) + (l - lam)*j + -(q - i) = o - (lam*j - i) by ring] at t1
  have hq : X * |q - i| ≤ 705/100/2^48 := by
    have : |X| * |q - i| = |X*q - 1| := by rw [← abs_mul, mul_sub, Xi]
    rw [abs_of_pos X0] at this; rw [this]; exact er
  have all : |o - (lam*j - i)| ≤ (3+1/2^6)/2^48*(Y*(1+1/2^19)*(1+1/2^19) + (1+1/2^20)*i) + (6+1/2^4)/2^48*(Y*(1+1/2^19)) +
      (1+1/2^23)*m*(b*X/2^48) + lE/2^48*(1001/1000*(A*X)) + |q - i| := by linarith
  have all := mul_le_mul_of_nonneg_left all X0.le
  refine all.trans ?_
  have YX : X*Y = m*A*X^2 := by rw [hY]; ring
  have P0 : 0 ≤ m*A*X^2 := by positivity
  have mb : 0 ≤ m*b*X^2 := by positivity
  have e1 : X*((3+1/2^6)/2^48*(Y*(1+1/2^19)*(1+1/2^19) + (1+1/2^20)*i) + (6+1/2^4)/2^48*(Y*(1+1/2^19)) +
      (1+1/2^23)*m*(b*X/2^48) + lE/2^48*(1001/1000*(A*X)) + |q - i|) = (3+1/2^6)/2^48*(m*A*X^2*(1+1/2^19)*(1+1/2^19) + (1+1/2^20)) +
      (6+1/2^4)/2^48*(m*A*X^2*(1+1/2^19)) + (1+1/2^23)*(m*b*X^2)/2^48 + lE*(1001/1000*A)*X^2/2^48 + X * |q - i| := by
    rw [← YX]; linear_combination ((3+1/2^6)/2^48*(1+1/2^20))*Xi
  rw [e1, show 1001/1000*m*b*X^2 = 1001/1000*(m*b*X^2) by ring]
  generalize m*b*X^2 = z1 at *
  generalize m*A*X^2 = z2 at *
  generalize lE*(1001/1000*A)*X^2 = z3 at *
  generalize X * |q - i| = z4 at *
  clear all t1 t2 t3 t4 p1 p2 jb s S G FR FL FJ g eL eJ er dr YX e1
  norm_num [-abs_nonneg] at *; linarith

/-- `y1f` from `2^-26` to `3/2`, with the error multiplied by `x`. -/
theorem y1Low_near {T R : List DF} {x : W} {m A B lE b f lam j r : ℝ} (fx : finite x) (x0 : 1/2^30 ≤ real x) (x1 : real x ≤ 2)
    (FL : Fit m (lnOf x)) (eL : |dv (lnOf x) - lam| ≤ lE/2^48) (FJ : Fit (A*real x*(1+1/2^19)) (oddOf T x))
    (eJ : |dv (oddOf T x) - j| ≤ b*real x/2^48) (FR : Fit (B*real x*(1+1/2^19)) (oddOf R x)) (eR : |dv (oddOf R x) - real x*r| ≤ f*real x/2^48)
    (m0 : 1/8 ≤ m) (m1 : m ≤ 2^10) (A0 : 1/2^10 ≤ A) (A1 : A ≤ 2^10) (b1 : b ≤ 2^20) (B0 : 0 ≤ B) (B1 : B ≤ 2^10) :
    finite (y1Low T R x).hi ∧ finite (y1Low T R x).lo ∧ real x * |dv (y1Low T R x) - (2/π*(lam*j - 1/real x) + real x*r)| ≤
      (6367/10000*(lE*(1001/1000*A)*real x^2 + 1001/1000*m*b*real x^2 + 607/100*(m*A*real x^2) + 705/100 + 303/100*(m*A*real x^2 + 1) +
        721/100*(m*A*real x^2 + 1)) + f*real x^2 + 303/100*(6368/10000*(m*A*real x^2 + 1) + B*real x^2))/2^48 := by
  obtain ⟨I, inn⟩ := innerOf_near fx x0 x1 FL eL FJ eJ m0 m1 A0 A1 b1
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact lt_of_lt_of_le (by positivity) x0
  obtain ⟨i, hi⟩ : ∃ i, i = 1/X := ⟨_, rfl⟩
  have Xi : X*i = 1 := by rw [hi]; field_simp
  have i0 : 0 < i := by rw [hi]; positivity
  rw [← hX] at x0 x1 I inn FR eR ⊢
  rw [← hi] at I inn ⊢
  have i1 : 1/2 ≤ i := by
    have := mul_le_mul_of_nonneg_right x1 i0.le
    rw [Xi] at this; linarith
  have i2 : i ≤ 2^30 := by rw [hi, div_le_iff₀ X0]; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = m*A*X := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have Y1 : Y ≤ 2^21 := by rw [hY]; calc m*A*X ≤ (2:ℝ)^10*2^10*2 := by gcongr
                                        _ = _ := by norm_num
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = B*X := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have Z1 : Z ≤ 2^11 := by rw [hZ]; calc B*X ≤ (2:ℝ)^10*2 := by gcongr
                                        _ = _ := by norm_num
  rw [← hY] at I
  rw [← hZ] at FR
  have small : |real (innerOf T x).hi - dv (innerOf T x)| ≤ 1/2^20*((Y + i)*(1+1/2^17)) := by
    rw [show real (innerOf T x).hi - dv (innerOf T x) = -real (innerOf T x).lo by unfold dv; ring, abs_neg]
    refine I.small.trans ?_
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨W, w⟩ := timesTwoPi_near I (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith) I.hi small
  obtain ⟨S, s⟩ := add_fit W FR (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨S.hi, S.lo, ?_⟩
  change |dv (y1Low T R x) - _| ≤ _ at s
  obtain ⟨r0, r1⟩ := ratio_size
  generalize dv (y1Low T R x) = o at *
  generalize dv (timesTwoPi (innerOf T x) (innerOf T x).hi) = u at *
  generalize dv (innerOf T x) = v at *
  generalize dv (oddOf R x) = q at *
  generalize lam*j - i = h at *
  have t1 := abs_add_le (o - (u + q) + (u - 2/π*v) + 2/π*(v - h)) (q - X*r)
  have t2 := abs_add_le (o - (u + q) + (u - 2/π*v)) (2/π*(v - h))
  have t3 := abs_add_le (o - (u + q)) (u - 2/π*v)
  rw [show o - (u + q) + (u - 2/π*v) + 2/π*(v - h) + (q - X*r) = o - (2/π*h + X*r) by ring] at t1
  have p : |2/π*(v - h)| ≤ 6367/10000 * |v - h| := by rw [abs_mul, abs_of_pos r0]; gcongr
  have all : |o - (2/π*h + X*r)| ≤ (3+1/2^6)/2^48*(6368/10000*((Y + i)*(1+1/2^17)) + Z*(1+1/2^19)) + 6367/10000*(72/10*((Y + i)*(1+1/2^17)))/2^48 +
      6367/10000 * |v - h| + f*X/2^48 := by linarith
  have all := mul_le_mul_of_nonneg_left all X0.le
  refine all.trans ?_
  have YX : X*Y = m*A*X^2 := by rw [hY]; ring
  have ZX : X*Z = B*X^2 := by rw [hZ]; ring
  have P0 : 0 ≤ m*A*X^2 := by positivity
  have Q0 : 0 ≤ B*X^2 := by positivity
  have e1 : X*((3+1/2^6)/2^48*(6368/10000*((Y + i)*(1+1/2^17)) + Z*(1+1/2^19)) + 6367/10000*(72/10*((Y + i)*(1+1/2^17)))/2^48 +
      6367/10000 * |v - h| + f*X/2^48) = (3+1/2^6)/2^48*(6368/10000*((m*A*X^2 + 1)*(1+1/2^17)) + B*X^2*(1+1/2^19)) +
      6367/10000*(72/10*((m*A*X^2 + 1)*(1+1/2^17)))/2^48 + 6367/10000*(X * |v - h|) + f*X^2/2^48 := by
    rw [← YX, ← ZX]
    linear_combination ((3+1/2^6)/2^48*(6368/10000)*(1+1/2^17) + 6367/10000*(72/10)*(1+1/2^17)/2^48)*Xi
  rw [e1]
  generalize X * |v - h| = z4 at *
  generalize lE*(1001/1000*A)*X^2 = z1 at *
  generalize 1001/1000*m*b*X^2 = z2 at *
  generalize m*A*X^2 = z3 at *
  generalize B*X^2 = z5 at *
  generalize f*X^2 = z6 at *
  clear all t1 t2 t3 p s S W w FR I small e1 YX ZX eR FL FJ eL eJ
  norm_num [-abs_nonneg] at *; linarith

end AsIfReal.BesselY
