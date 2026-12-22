import AsIfReal.Acospi
import AsIf.MathCore.AsinpiAll

/-!
`as_if_asinpif_cr` is correctly rounded. The arithmetic and the polynomials are those of `acospif`,
and inputs below `2^-25` take the tiny branch of `atanpif`.
-/

namespace AsIfReal.Asinpi
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p AsIfReal.Asin AsIfReal.Acos AsIfReal.Acospi
open Real (arcsin arccos)
open Sqrt1pm1 (real_code finite_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The error above 1/2, from `1/2 - r` for the result `r`. -/
noncomputable def upP (q : ℝ) : ℝ := nearP q + 501/1000/2^48

/-- Which of the two bounds of the arithmetic error holds for the input `X` and the result `r`. -/
def Kind (X r ε : ℝ) : Prop := (X ≤ 1/2 ∧ ε = smallP X) ∨ (1/2 ≤ X ∧ ε = upP (1/2-r))

theorem half_word : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 :=
  ⟨by unfold finite; decide +kernel, of_val (k := 2^148) (by decide +kernel) (by push_cast; norm_num)⟩

/-- The results on both sides of 1/2. -/
theorem parts {X : ℝ} (x0 : 0 ≤ X) (_ : X ≤ 1) :
    0 ≤ 1/Real.pi*arcsin X ∧ 1/Real.pi*arcsin X ≤ 1/2 ∧ (X ≤ 1/2 → 1/Real.pi*arcsin X ≤ 1/6) ∧
      (1/2 ≤ X → 1/6 ≤ 1/Real.pi*arcsin X) := by
  have p := Real.pi_pos
  have mono {y z : ℝ} (h : y ≤ z) : 1/Real.pi*y ≤ 1/Real.pi*z := mul_le_mul_of_nonneg_left h (by positivity)
  have a := mono (Real.arcsin_le_pi_div_two X)
  rw [show 1/Real.pi*(Real.pi/2) = 1/2 by field_simp] at a
  have s : 1/Real.pi*arcsin (1/2) = 1/6 := by rw [sixth]; field_simp
  refine ⟨mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr x0), a, fun h => ?_, fun h => ?_⟩
  · rw [← s]; exact mono (Real.monotone_arcsin h)
  · rw [← s]; exact mono (Real.monotone_arcsin h)

theorem core_real {a : W} (fa : finite a) (lo : 1/2^25 ≤ real a) (hi : real a < 1) :
    Ok (AsIf.Asinpi.core a) ∧ ∃ ε, 0 ≤ ε ∧ ε ≤ 1/2^28*(1/Real.pi*arcsin (real a)) ∧
      |dv (AsIf.Asinpi.core a) - 1/Real.pi*arcsin (real a)| ≤ ε ∧
      Kind (real a) (1/Real.pi*arcsin (real a)) ε := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have pi0 := Real.pi_pos
  have i := Atanpi.inv_size.1
  have θ0 := self_le_arcsin A0.le hi.le
  have r0 : 0.3183*real a ≤ 1/Real.pi*arcsin (real a) := mul_le_mul i.le θ0 A0.le (by positivity)
  obtain ⟨-, r1, r2, r3⟩ := parts A0.le hi.le
  have rc := real_code a
  have pos : a.toNat < 2^31 := by
    by_contra n
    have := rc.2 (not_lt.mp n)
    linarith [abs_nonneg (real a)]
  have ra := rc.1 pos
  unfold AsIf.Asinpi.core
  by_cases c : a.toNat ≤ 0x3f000000
  · have b := (abs_between (x := a) (i := 0) (j := 0x3f000000) (by omega) (by omega)).2
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ← ra] at b
    have b : real a ≤ 1/2 := b.trans (by push_cast; norm_num)
    rw [show BitVec.ule a 0x3f000000#32 = true by rw [BitVec.ule]; exact decide_eq_true c, cond_t]
    obtain ⟨o, e, -, -⟩ := Acospi.low_real fa (le_trans (by norm_num) lo) b
    have x31 : real a^3 ≤ 1/4*real a := by
      rw [show real a^3 = real a^2*real a by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) A0.le
    have x131 : real a^13 ≤ 1/2^12*real a := by
      rw [show real a^13 = real a^12*real a by ring]
      refine mul_le_mul_of_nonneg_right ?_ A0.le
      calc real a^12 ≤ (1/2)^12 := pow_le_pow_left₀ A0.le b 12
        _ = _ := by norm_num
    refine ⟨o, _, by unfold smallP; positivity, ?_, e, .inl ⟨b, rfl⟩⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r0 (by positivity))
    unfold smallP
    norm_num at *; linarith
  · have b := (abs_between (x := a) (i := 0x3f000000) (j := a.toNat % 2^31) (by omega) le_rfl).1
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel, ← ra] at b
    have b : 1/2 ≤ real a := le_trans (by push_cast; norm_num) b
    rw [show BitVec.ule a 0x3f000000#32 = false by rw [BitVec.ule]; exact decide_eq_false c, cond_f]
    obtain ⟨o, e, h0, h1⟩ := high_real fa b hi
    have hq : 1/Real.pi*arccos (real a) = 1/2 - 1/Real.pi*arcsin (real a) := by
      unfold Real.arccos; field_simp
    rw [hq] at e
    have r3 := r3 b
    generalize 1/Real.pi*arcsin (real a) = r at *
    obtain ⟨f1, v1⟩ := half_word
    obtain ⟨o1, e1⟩ := minus_real f1 v1.ge (by rw [v1]; norm_num) o h0 h1
    rw [v1] at e1
    have e' := abs_le.mp e
    have e1' := abs_le.mp e1
    have ns := nearP_small (q := 1/2-r) (by linarith) (by linarith)
    have n0 : 0 ≤ nearP (1/2-r) := by
      have : 0 ≤ 1/2-r := by linarith
      unfold nearP; positivity
    refine ⟨o1, upP (1/2-r), by unfold upP; positivity, ?_, ?_, .inr ⟨b, rfl⟩⟩
    · unfold upP; norm_num at *; linarith
    · unfold upP; rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem sin_near {t r : ℝ} : |Real.sin (Real.pi*t) - Real.sin (Real.pi*r)| ≤ 31416/10^4*|t-r| := by
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d6]) (abs_nonneg _)

/-- The tolerance of a cell near the result covers the arithmetic error. -/
theorem tolerant_real {u : Arc.Cell} (ok : AsIf.Asinpi.tolerant u = true) {X t ε r : ℝ}
    (x0 : 0 ≤ X) (x1 : X ≤ 1) (hr : r = 1/Real.pi*arcsin X) (t0 : (u.m0 : ℝ)/2^u.g ≤ t)
    (t1 : t + 2/2^u.g ≤ ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g) (near : |t - r| < ε + 1/2^88)
    (δ : (ε + 1/2^88)*2^u.g ≤ 1/4) (kind : Kind X r ε) :
    |Real.sin (Real.pi*t) - Real.sin (Real.pi*r)| ≤ u.d/2^88 - 1/2^77 := by
  have pi0 := Real.pi_pos
  have pi2 := Real.pi_lt_d6
  have G0 : (0:ℝ) < 2^u.g := by positivity
  have near' := abs_lt.mp near
  have fine : ε + 1/2^88 ≤ 1/2^u.g := by rw [le_div_iff₀ G0]; linarith
  have two : (2:ℝ)/2^u.g = 1/2^u.g + 1/2^u.g := by ring
  obtain ⟨r0, r1, p1, p2⟩ := parts x0 x1
  rw [← hr] at r0 r1 p1 p2
  have hX : X ≤ 31416/10^4*r := by
    have e : arcsin X = Real.pi*r := by rw [hr]; field_simp
    calc X ≤ arcsin X := self_le_arcsin x0 x1
      _ = Real.pi*r := e
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num at *; linarith) r0
  have le {p q : ℚ} (h : p ≤ q) : (p:ℝ) ≤ q := by exact_mod_cast h
  simp only [AsIf.Asinpi.tolerant, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨a, b⟩ := ok
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (u.m0 : ℝ)/2^u.g := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((u.m0+2*u.n : ℕ) : ℝ)/2^u.g := ⟨_, rfl⟩
  have cL : (((u.m0 : ℚ)/2^u.g - 1/2^u.g : ℚ) : ℝ) = L - 1/2^u.g := by rw [hL]; push_cast; rfl
  have cH : ((((u.m0+2*u.n : ℕ) : ℚ)/2^u.g : ℚ) : ℝ) = H := by rw [hH]; push_cast; rfl
  have cD : (((u.d : ℚ)/2^88 - 1/2^77 : ℚ) : ℝ) = (u.d:ℝ)/2^88 - 1/2^77 := by push_cast; rfl
  rw [← hL] at t0
  rw [← hH, two] at t1
  generalize (u.m0 : ℚ)/2^u.g - 1/2^u.g = qL at *
  generalize ((u.m0+2*u.n : ℕ) : ℚ)/2^u.g = qH at *
  generalize (u.d : ℚ)/2^88 - 1/2^77 = qD at *
  rw [← cD]
  clear hr hL hH cD δ two
  generalize (1:ℝ)/2^u.g = s at *
  refine sin_near.trans ?_
  rcases kind with ⟨h, k⟩ | ⟨h, k⟩
  · rcases a with a | a
    · have a := le a; push_cast at a; rw [cL] at a; have := p1 h; norm_num at *; linarith
    · generalize hq : (if 31416/10^4*qH ≤ 1/2 then 31416/10^4*qH else 1/2) = q at a
      have hx : X ≤ q := by
        rw [← hq]; split
        · push_cast; rw [cH]; linarith
        · push_cast; exact h
      have a := le a
      have key : smallP X ≤ smallP q := by unfold smallP; gcongr
      have e : smallP q = ((AsIf.Acospi.midError q : ℚ) : ℝ) := by
        unfold smallP AsIf.Acospi.midError; push_cast; rfl
      push_cast at a; rw [← e] at a
      refine le_trans ?_ a
      rw [k] at near
      exact mul_le_mul_of_nonneg_left (near.le.trans (by linarith)) (by norm_num)
  · rcases b with b | b
    · have b := le b; push_cast at b; rw [cH] at b; have := p2 h; norm_num at *; linarith
    · generalize hq : (if 1/2 - qL ≤ 3333334/10^7 then 1/2 - qL else 3333334/10^7) = q at b
      have hx : 1/2 - r ≤ q := by
        rw [← hq]; split
        · push_cast; rw [cL]; linarith
        · push_cast; have := p2 h; norm_num at *; linarith
      have z0 : 0 ≤ 1/2 - r := by linarith
      have b := le b
      have key : upP (1/2-r) ≤ upP q := by unfold upP nearP; gcongr
      have e : upP q = ((AsIf.Asinpi.upError q : ℚ) : ℝ) := by
        unfold upP nearP AsIf.Asinpi.upError AsIf.Acospi.nearError; push_cast; rfl
      push_cast at b; rw [← e] at b
      refine le_trans ?_ b
      rw [k] at near
      exact mul_le_mul_of_nonneg_left (near.le.trans (by linarith)) (by norm_num)

theorem cut_half : cut 0x3effffff ≤ 1/2 := by
  unfold cut; rw [show mid 0x3effffff = (2^25-1)*2^124 by decide +kernel]; push_cast; norm_num

theorem good_real {a : W} (g : AsIf.Asinpi.good a = true) (x0 : 0 ≤ real a) (x1 : real a ≤ 1) :
    Nearest (1/Real.pi*arcsin (real a)) (AsIf.Asinpi.fast a) := by
  unfold AsIf.Asinpi.good at g
  rw [forceWord_eq] at g
  generalize AsIf.Asinpi.fast a = y at *
  have p := Real.pi_pos
  have c1 : cut 0x3effffff ≤ 1 := cut_half.trans (by norm_num)
  obtain ⟨y0, y1, h⟩ := between_real taylorPi_len (cos := false) (V := fun i => Real.sin (Real.pi*cut i))
    (fun i hi => taylorPi_near false (cut_pos i).le ((cut_mono hi).trans c1)) g
  simp only [Bool.false_eq_true, ite_false] at h
  have s := Real.sin_arcsin (by linarith : -1 ≤ real a) x1
  obtain ⟨r0, r1, -, -⟩ := parts x0 x1
  obtain ⟨r, hr⟩ : ∃ r, r = 1/Real.pi*arcsin (real a) := ⟨_, rfl⟩
  have hφ : arcsin (real a) = Real.pi*r := by rw [hr]; field_simp
  rw [← hr] at r0 r1 ⊢
  rw [hφ] at s
  have half {t : ℝ} (h : t ≤ 1/2) : Real.pi*t ≤ Real.pi/2 := by
    have := mul_le_mul_of_nonneg_left h p.le; linarith
  refine Asin.nearest_between y0 (by omega) ?_ ?_
  · by_contra n
    have c := (cut_mono (by omega : y.toNat-1 ≤ 0x3effffff)).trans cut_half
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_nonneg p.le r0]) (half c)
      (mul_le_mul_of_nonneg_left (not_lt.mp n) p.le)
    linarith
  · by_contra n
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_pos p (cut_pos y.toNat)]) (half r1)
      (mul_le_mul_of_nonneg_left (not_lt.mp n) p.le)
    linarith

theorem scale_ok : (AsIf.Asinpi.cells.all fun u => decide (2*(u.m0+2*u.n) ≤ 2^u.g)) = true := by
  decide +kernel

theorem main_input {a : W} (lo : 0x33000000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) :
    Nearest (1/Real.pi*arcsin (real a)) (as_if_asinpif_cr a) := by
  have fa := finite_of (x := a) (by omega)
  have ra := (real_code a).1 (by omega)
  have size := abs_between (x := a) (i := 0x33000000) (j := 0x3f7fffff) (by omega) (by omega)
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel,
    show value F.n 0x3f7fffff = (2^24-1)*2^125 by decide +kernel, ← ra] at size
  have x0 : 1/2^25 ≤ real a := le_trans (by push_cast; norm_num) size.1
  have x1 : real a ≤ 1 - 1/2^24 := size.2.trans (by norm_num)
  have X0 : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have X1 : real a < 1 := by norm_num at *; linarith
  rw [← AsIf.Asinpi.fast_eq lo hi]
  by_cases hard : a ∈ AsIf.Asinpi.hardWords
  · exact good_real (List.all_eq_true.mp AsIf.Asinpi.entries_ok a hard) X0.le X1.le
  obtain ⟨o, ε, ε0, ε1, e, kind⟩ := core_real fa x0 X1
  have pi0 := Real.pi_pos
  have sinθ := Real.sin_arcsin (by linarith : -1 ≤ real a) X1.le
  have θ0 := self_le_arcsin X0.le X1.le
  have θ1 := (range_real (X := real a) (by rw [← ra]; exact x1)).1
  obtain ⟨r, hr⟩ : ∃ r, r = 1/Real.pi*arcsin (real a) := ⟨_, rfl⟩
  have hφ : arcsin (real a) = Real.pi*r := by rw [hr]; field_simp
  have i := Atanpi.inv_size.1
  have r0 : 0.3183*(1/2^25) ≤ r := by
    rw [hr]; exact mul_le_mul i.le (x0.trans θ0) (by positivity) (by positivity)
  have r1 : r ≤ 1/2 - 0.3183*(2/5793) := by
    have a := mul_le_mul_of_nonneg_left θ1 (by positivity : 0 ≤ 1/Real.pi)
    rw [Real.arccos, mul_sub, ← hr, show 1/Real.pi*(Real.pi/2) = 1/2 by field_simp] at a
    have b : 0.3183*(2/5793) ≤ 1/Real.pi*(2/5793) := mul_le_mul_of_nonneg_right i.le (by norm_num)
    linarith
  rw [← hr] at e ε1 kind ⊢
  rw [hφ] at sinθ
  have R0 : 0 < r := lt_of_lt_of_le (by norm_num) r0
  obtain ⟨g, g0, g1, s0, s1⟩ := scale_of (θ := r) (n := 27) (by norm_num at *; linarith)
    (le_trans (by norm_num) r0)
  have G0 : (0:ℝ) < 2^g := by positivity
  have G2 : (2:ℝ)^g ≤ 2^51 := pow_le_pow_right₀ (by norm_num) (by omega)
  have g26 : 26 ≤ g := by
    by_contra n
    have : (2:ℝ)^g ≤ 2^25 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : r*2^g ≤ (1/2 - 0.3183*(2/5793))*2^25 := mul_le_mul r1 this G0.le (by norm_num)
    norm_num at *; linarith
  have δ : (ε + 1/2^88)*2^g ≤ 1/4 := by
    have k1 := mul_le_mul_of_nonneg_right ε1 G0.le
    have k2 : 1/2^28*(r*2^g) ≤ 1/2^28*2^25 := mul_le_mul_of_nonneg_left s1.le (by positivity)
    have k3 : (1:ℝ)/2^88*2^g ≤ 1/2^88*2^51 := mul_le_mul_of_nonneg_left G2 (by positivity)
    have k4 : (1:ℝ)/2^28*2^25 + 1/2^88*2^51 ≤ 1/4 := by norm_num
    linarith
  have half {t : ℝ} (h : t ≤ 1/2) : Real.pi*t ≤ Real.pi/2 := by
    have := mul_le_mul_of_nonneg_left h pi0.le; linarith
  rcases walk taylorPi_len (B := 1/2) (V := fun t => Real.sin (Real.pi*t)) (cos := false) AsIf.Asinpi.clear_ok
    AsIf.Asinpi.hits_ok AsIf.Asinpi.ends_ok
    (fun u hu => by simpa using List.all_eq_true.mp AsIf.Asinpi.sines u hu)
    (fun u hu => by
      have h := of_decide_eq_true (List.all_eq_true.mp scale_ok u hu)
      have h : ((2*(u.m0+2*u.n) : ℕ) : ℝ) ≤ ((2^u.g : ℕ) : ℝ) := by exact_mod_cast h
      rw [div_le_iff₀ (by positivity)]
      push_cast at h ⊢; linarith)
    (fun t t0 t1 => taylorPi_near false t0 (t1.trans (by norm_num)))
    (fun r s t c r0 rs st tB => by
      have a := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_nonneg pi0.le r0])
        (half (st.trans tB)) (mul_le_mul_of_nonneg_left rs pi0.le)
      have b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_nonneg pi0.le (r0.trans rs)])
        (half tB) (mul_le_mul_of_nonneg_left st pi0.le)
      exact ⟨fun h _ => h.trans a, fun _ h => b.trans h⟩)
    fa (by rw [← ra]; exact X1) sinθ (by omega) (AsIf.Asinpi.cover_ok g (by omega) g26) s0 s1.le δ
    (by
      intro z zo zn
      have zl := abs_lt.mp zn
      constructor
      · unfold AsIf.Asinpi.first
        split
        · rename_i h
          by_contra n
          have c : (z:ℝ) ≤ 21360750 := by exact_mod_cast (by omega : z ≤ 21360750)
          rw [h] at zl
          have a := mul_le_mul_of_nonneg_right r0 (show (0:ℝ) ≤ 2^51 by positivity)
          have b : (21360750:ℝ) + 1/4 < 0.3183*(1/2^25)*2^51 := by norm_num
          linarith [zl.2]
        · by_contra n
          have c : ((z+1 : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega : z+1 ≤ 2^24)
          push_cast at c
          linarith [zl.2]
      · unfold AsIf.Asinpi.last
        split
        · rename_i h
          by_contra n
          have c : (33547059:ℝ) ≤ z := by exact_mod_cast (by omega : 33547059 ≤ z)
          rw [h] at zl
          have a := mul_le_mul_of_nonneg_right r1 (show (0:ℝ) ≤ 2^26 by positivity)
          have b : ((1:ℝ)/2 - 0.3183*(2/5793))*2^26 + 1/4 < 33547059 := by norm_num
          linarith [zl.1]
        · by_contra n
          have c : ((2^25+1 : ℕ) : ℝ) ≤ z := by exact_mod_cast (by omega : 2^25+1 ≤ z)
          push_cast at c
          linarith [zl.1])
    (fun u hu hg t t0 t1 tn => tolerant_real (List.all_eq_true.mp AsIf.Asinpi.tolerant_ok u hu)
      X0.le X1.le hr t0 t1 tn (hg ▸ δ) kind) with far | g
  · obtain ⟨m', s'⟩ := AsIf.Asinpi.mag_id (a := a) (by omega)
    rw [AsIf.Asinpi.fast_eq lo hi, AsIf.Asinpi.ordinary (by omega) (by omega) (by rwa [m']), m', s',
      BitVec.zero_or, AsIf.Asinpi.next]
    rw [show BitVec.ult a 0x33000000#32 = false by
      rw [BitVec.ult]; exact decide_eq_false (by simp; omega), cond_f]
    have small : ε + 1/2^88 ≤ r := by norm_num at *; linarith
    exact sum_far o e R0 small far
  · rw [hr]; exact good_real g X0.le X1.le

/-! Inputs below `2^-25`. -/

/-- `arcsin x/π` for `x = M/2^(23+K)`, in units of `2^-224`. -/
theorem tiny_near {M K : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) (k26 : 26 ≤ K) :
    |1/Real.pi*arcsin ((M:ℝ)/2^(23+K))*2^K*2^224 - ((AsIf.Atanpi.rate*M : ℕ) : ℝ)| ≤
      (AsIf.Atanpi.roomOf M : ℝ) - 1 := by
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨x, hx⟩ : ∃ x, x = (M:ℝ)/2^(23+K) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ M/2^49 := by
    rw [hx]; gcongr
    · norm_num
    · omega
  have x2 : x ≤ 1/2^25 := x1.trans (by
    calc (M:ℝ)/2^49 ≤ 2^24/2^49 := by gcongr
      _ = _ := by norm_num)
  have s : |arcsin x - x| ≤ x^3/3 := by
    have a := abs_le.mp (arcsin_poly x0.le (x2.trans (by norm_num)))
    have b := poly_bound (sq_nonneg x) (by
      calc x^2 ≤ (1/2^25)^2 := pow_le_pow_left₀ x0.le x2 2
        _ ≤ _ := by norm_num)
    have x3 : 0 ≤ x^3 := by positivity
    have x13 : x^13 ≤ x^3 := by
      rw [show x^13 = x^3*x^10 by ring]
      exact mul_le_of_le_one_right x3 (pow_le_one₀ x0.le (x2.trans (by norm_num)))
    have c1 := mul_le_mul_of_nonneg_left b.2 x3
    have c0 := mul_nonneg x3 b.1
    rw [abs_le]
    constructor <;> norm_num at * <;> linarith
  have p := Atanpi.inv_const.pos
  have sz := Atanpi.inv_size
  have xK : x*2^K*2^224 = M*2^201 := by
    rw [hx, pow_add, show (2:ℝ)^224 = 2^23*2^201 by norm_num]; field_simp
  -- The cubic term.
  have cube : |1/Real.pi*(arcsin x - x)*2^K*2^224| ≤ 0.31831*((M:ℝ)^3*2^103/3) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos p, abs_of_pos (show (0:ℝ) < 2^K by positivity),
      abs_of_pos (show (0:ℝ) < 2^224 by positivity)]
    calc 1/Real.pi * |arcsin x - x| *2^K*2^224 ≤ 0.31831*(x^3/3)*2^K*2^224 := by
          gcongr; exact sz.2.le
      _ = 0.31831*((x*2^K*2^224)*x^2/3) := by ring
      _ ≤ 0.31831*((x*2^K*2^224)*(M/2^49)^2/3) := by gcongr
      _ = _ := by rw [xK, show (2:ℝ)^201 = 2^98*2^103 by norm_num]; field_simp
  have a3 : |(1/Real.pi*2^200 - AsIf.Atanpi.invPi)*(M*2)| ≤ 2^94*(2^24*2) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ M*2 by positivity)]
    gcongr
    refine Atanpi.inv_const.near.trans ?_
    calc 1/Real.pi*(2:ℝ)^94 ≤ 1*2^94 := by gcongr; exact Atanpi.inv_const.one
      _ = _ := one_mul _
  have rat : ((AsIf.Atanpi.rate*M : ℕ) : ℝ) = AsIf.Atanpi.invPi*(M*2) := by
    unfold AsIf.Atanpi.rate; push_cast; ring
  have e : 1/Real.pi*arcsin x*2^K*2^224 - ((AsIf.Atanpi.rate*M : ℕ) : ℝ) =
      1/Real.pi*(arcsin x - x)*2^K*2^224 + (1/Real.pi*2^200 - AsIf.Atanpi.invPi)*(M*2) := by
    rw [rat]
    linear_combination (1/Real.pi)*xK
  rw [← hx, e]
  refine (abs_add_le _ _).trans ((add_le_add cube a3).trans ?_)
  unfold AsIf.Atanpi.roomOf AsIf.Atanpi.cross
  split
  · rename_i c
    have c : (M:ℝ) ≤ 13176795 := by exact_mod_cast c.le
    have : (M:ℝ)^3 ≤ 13176795^3 := by gcongr
    push_cast; norm_num at this ⊢; linarith
  · have : (M:ℝ)^3 ≤ (2^24)^3 := by gcongr
    push_cast; norm_num at this ⊢; linarith

theorem tiny_input {a : W} (n0 : 0 < a.toNat) (h : a.toNat < 0x33000000) :
    Nearest (1/Real.pi*arcsin (real a)) (AsIf.Atanpi.tinyOf a) := by
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec n0 h
  have r : real a = (M:ℝ)/2^(23+K) := by
    rw [Atan.real_of_code (by omega), div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    have v' : (value F.n a.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    linear_combination (2:ℝ)^23*v'
  have e : asif_df_mul_f AsIf.Atanpi.invPair (AsIf.Sincos.splitOf a).1 = AsIf.Atanpi.scaled M := by
    unfold AsIf.Atanpi.scaled
    rw [← q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨p1, p2, p3, p4⟩ := Atanpi.product_spec m1 m2
  have near := tiny_near m1 m2 k26
  rw [← r] at near
  unfold AsIf.Atanpi.tinyOf
  rw [e]
  obtain ⟨t, ht⟩ : ∃ t, t = 1/Real.pi*arcsin (real a)*2^K*2^224 := ⟨_, rfl⟩
  rw [← ht] at near
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = ⌊t⌋ := ⟨_, rfl⟩
  have f1 : (P:ℝ) ≤ t := by rw [hP]; exact Int.floor_le t
  have f2 : t < P + 1 := by rw [hP]; exact Int.lt_floor_add_one t
  obtain ⟨n1, n2⟩ := abs_le.mp near
  have hp : (P - (AsIf.Atanpi.rate*M : ℕ)).natAbs ≤ AsIf.Atanpi.roomOf M := by
    have : |(P:ℝ) - ((AsIf.Atanpi.rate*M : ℕ) : ℝ)| ≤ AsIf.Atanpi.roomOf M := by
      rw [abs_le]; constructor <;> linarith
    have : |P - ((AsIf.Atanpi.rate*M : ℕ) : ℤ)| ≤ (AsIf.Atanpi.roomOf M : ℤ) := by exact_mod_cast this
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have all : ∃ u ∈ AsIf.Atanpi.tinies, u.m0 ≤ M ∧ M < u.m1 ∧
      (if u.low then 151 ≤ K + u.a else K + u.a ≤ 150) := by
    unfold AsIf.Atanpi.tinies
    simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false]
    simp only [reduceIte, Bool.false_eq_true]
    omega
  obtain ⟨u, hu, lo, hi, kind⟩ := all
  have right := AsIf.Atanpi.tiny_right hu lo hi p1 p2 p3 k k149 p4 hp kind
  refine nearest_of_right right ?_
  rw [show 200+8*3 = 224 by norm_num, show 120+8*3 = 144 by norm_num, pow_zero, mul_one, mul_one]
  rw [← ht, abs_le]
  constructor <;> linarith [show (1:ℝ) ≤ 2^144 by norm_num]

/-- Every magnitude between 0 and 1. -/
theorem positive_input {a : W} (lo : 0 < a.toNat) (hi : a.toNat < 0x3f800000) :
    Nearest (1/Real.pi*arcsin (real a)) (as_if_asinpif_cr a) := by
  rcases Nat.lt_or_ge a.toNat 0x33000000 with h | h
  · obtain ⟨m', s'⟩ := AsIf.Asinpi.mag_id (a := a) (by omega)
    have soft : a ∉ AsIf.Asinpi.hardWords := by
      intro mem
      have := of_decide_eq_true (List.all_eq_true.mp AsIf.Asinpi.entries_main a mem)
      omega
    rw [AsIf.Asinpi.ordinary (by omega) (by omega) (by rwa [m']), m', s', BitVec.zero_or, AsIf.Asinpi.next]
    rw [show BitVec.ult a 0x33000000#32 = true by
      rw [BitVec.ult]; exact decide_eq_true (by simp; omega), cond_t]
    exact tiny_input lo h
  · exact main_input h hi

/-- **`as_if_asinpif_cr` is correctly rounded.** For every finite input from -1 to 1 the result is the
binary32 number nearest to `asin x / pi`, ties to even, also when it is subnormal. A zero gives the
same zero. -/
theorem _root_.AsIfReal.asinpif_correct {x : W} (fx : finite x) (dom : |real x| ≤ 1) :
    (real x = 0 ∧ as_if_asinpif_cr x = x) ∨ Rounds (arcsin (real x)/Real.pi) (as_if_asinpif_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have lx := x.isLt
  have a := abs_code x
  have pi0 := Real.pi_pos
  rw [div_eq_mul_one_div, mul_comm]
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.Asinpi.of_zero z⟩
    rw [z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at a
    exact abs_eq_zero.mp a
  right
  by_cases one : 0x3f800000 ≤ x.toNat % 2^31
  · -- The inputs 1 and -1.
    have v : x.toNat % 2^31 = 0x3f800000 := by
      by_contra n
      have := value_strict (show 0x3f800000 < x.toNat % 2^31 by omega)
      rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at this
      rw [a, div_le_one (by positivity)] at dom
      have : value F.n (x.toNat % 2^31) ≤ 2^149 := by exact_mod_cast dom
      omega
    have h : 1/Real.pi*(Real.pi/2) = 1/2 := by field_simp
    obtain ⟨-, r1⟩ := real_one
    by_cases s : 2^31 ≤ x.toNat
    · have e : x = 0xbf800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      have r2 : real 0xbf800000#32 = -1 :=
        of_val (k := -2^149) (by decide +kernel) (by push_cast; norm_num)
      rw [e, AsIf.Asinpi.of_one.2, r2, Real.arcsin_neg, Real.arcsin_one, mul_neg, h]
      exact .inr ⟨by norm_num, by decide, by rw [neg_neg]; exact Atanpi.half_nearest⟩
    · have e : x = 0x3f800000#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      rw [e, AsIf.Asinpi.of_one.1, r1, Real.arcsin_one, h]
      exact .inl ⟨by norm_num, Atanpi.half_nearest⟩
  · -- The magnitude and the sign.
    have m := mag_eq x
    have r := positive_input (a := x &&& 0x7fffffff#32) (by omega) (by omega)
    rw [real_mag] at r
    have x0 : real x ≠ 0 := by
      intro h
      rw [h, abs_zero] at a
      have p := value_strict (show 0 < x.toNat % 2^31 by omega)
      have p : (0:ℝ) < value F.n (x.toNat % 2^31) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) p
      have : (0:ℝ) < (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by positivity
      linarith
    have top := r.1
    rw [AsIf.Asinpi.magnitude (by omega) (by omega)]
    generalize as_if_asinpif_cr (x &&& 0x7fffffff#32) = y at *
    have sg := sign_eq x
    have or : ((x &&& 0x80000000#32) ||| y).toNat = 2^31*(x.toNat/2^31) + y.toNat := by
      rw [BitVec.toNat_or, sg, Nat.mul_comm]
      exact (Nat.two_pow_add_eq_or_of_lt (b := y.toNat) (by omega) (x.toNat/2^31)).symm
    have ip : 0 < 1/Real.pi := by positivity
    refine rounds_of_abs (x := x) ?_ (by rw [or]; omega) ?_
    · rcases lt_or_gt_of_ne x0 with h | h
      · exact .inr ⟨h, mul_neg_of_pos_of_neg ip (Real.arcsin_lt_zero.mpr h)⟩
      · exact .inl ⟨h, mul_pos ip (Real.arcsin_pos.mpr h)⟩
    · rw [show ((x &&& 0x80000000#32) ||| y) &&& 0x7fffffff#32 = y from
        BitVec.eq_of_toNat_eq (by rw [mag_eq, or]; omega)]
      convert r using 1
      rw [abs_mul, abs_of_pos ip]
      congr 1
      rcases le_total 0 (real x) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.mpr h)]
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.mpr h), Real.arcsin_neg]

/-- The remaining inputs: outside [-1, 1], infinities included, the result is the default NaN. A NaN
gives a NaN. -/
theorem _root_.AsIfReal.asinpif_special (x : W) :
    (0x3f800000 < x.toNat % 2^31 → x.toNat % 2^31 ≤ 0x7f800000 → as_if_asinpif_cr x = 0x7fc00000#32) ∧
    (0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_asinpif_cr x).toNat % 2^31) :=
  ⟨AsIf.Asinpi.of_outside, fun h => by rw [AsIf.Asinpi.of_nan h]; exact nan_add h⟩

end AsIfReal.Asinpi
