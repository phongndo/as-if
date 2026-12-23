import AsIfReal.NormcdfInvTail
import AsIfReal.ErfcInv

/-! `normcdfinvf` rounds the quantile of the normal distribution correctly for every input. -/

namespace AsIfReal
open Real Set
namespace NormcdfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv AsIf.NormcdfInv
open Softsign (two_real real_neg dv Ok)
open ErfInv
open Erf (Fit tailAt factor_pos)
open Normcdf (root two_pos' two_low two_high)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

variable {p : W}

/-- `G` is at most the inverse of the slope of `erf` at `G`, times `erf G`. -/
theorem center_scale {G : ℝ} (G0 : 0 ≤ G) : G ≤ √π/2*exp (G^2)*erf G := by
  have d (t : ℝ) : HasDerivAt (fun t => erf t - 2/√π*exp (-G^2)*t) (2/√π*exp (-t^2) - 2/√π*exp (-G^2)) t := by
    refine ((Erf.hasDerivAt_erf t).sub ((hasDerivAt_id t).const_mul (2/√π*exp (-G^2)))).congr_deriv ?_
    rw [mul_one]
  have m : MonotoneOn (fun t => erf t - 2/√π*exp (-G^2)*t) (Icc 0 G) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 G) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d t).deriv]
    have : exp (-G^2) ≤ exp (-t^2) := exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have := mul_le_mul_of_nonneg_left this factor_pos.le
    linarith
  have h := m (show (0:ℝ) ∈ Icc 0 G from ⟨le_rfl, G0⟩) (show G ∈ Icc 0 G from ⟨G0, le_rfl⟩) G0
  dsimp only at h
  rw [Erf.erf_zero] at h
  have half : 2/√π*(√π/2) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  have e : exp (-G^2)*exp (G^2) = 1 := by rw [← exp_add]; simp
  calc G = (2/√π*(√π/2))*(exp (-G^2)*exp (G^2))*G := by rw [half, e]; ring
    _ = √π/2*exp (G^2)*(2/√π*exp (-G^2)*G) := by ring
    _ ≤ √π/2*exp (G^2)*erf G := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The result for 1/8 bounds the center. -/
theorem eighth_low {G : ℝ} (h : 1/4 ≤ erfc G) : √2*G < 19299661/2^24 := by
  obtain ⟨-, a⟩ := exact_sides side_factor NormcdfInv.eighth_exact
  refine lt_of_lt_of_le (b := spotAt NormcdfInv.eighth.2 (NormcdfInv.eighth.2.band.lo+1)) ?_ (le_of_eq ?_)
  · refine side_strict.lt_iff_gt.mp (lt_of_lt_of_le a (le_trans (le_of_eq ?_) (show 1/8 ≤ _ by rw [side_two]; linarith)))
    change ((8388608:ℕ):ℝ)/2^26 = 1/8; norm_num
  · unfold spotAt NormcdfInv.eighth; norm_num

/-- **The walk of the center.** -/
theorem mid_nearest {X : DF} (o : Ok X) (x0 : 1/2^24 ≤ dv X) (x1 : real X.hi ≤ 3/4) (x3 : dv X ≤ 3/4) {G : ℝ} (hG : erf G = dv X)
    (grid : ∃ z : ℕ, 1/2*(1-dv X) = z/2^26 ∧ ∀ k : W → Bool, nMidCode NormcdfInv.hard 26 z k = true →
      k (fadd (nCenter X).hi (nCenter X).lo) = true) : Nearest (√2*G) (fadd (nCenter X).hi (nCenter X).lo) := by
  have Xp : 0 < dv X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨-, G0, G1, near, A, FA, hA⟩ := any_code o (le_trans (by norm_num) x0) x1 hG
  have scale := center_scale G0.le
  rw [hG] at scale
  have up := erf_le G0.le
  rw [hG] at up
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have sp := two_pos'
  have t1 := two_low
  have t2 := two_high
  have ex : exp (G^2) ≤ 3 := by
    have a : exp (G^2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith)
    have := exp_one_lt_d9
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = √π/2*exp (G^2)*dv X := ⟨_, rfl⟩
  rw [← hS] at near scale
  have S1 : S ≤ 2.66*dv X := by
    rw [hS]
    calc √π/2*exp (G^2)*dv X ≤ 0.8863*3*dv X := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have S0 : 0 < S := by linarith
  obtain ⟨N, B⟩ := two_step FA hA near (by linarith) (by linarith) (by linarith)
  have B : |dv (nCenter X) - √2*G| ≤ √2*(24.4/2^48*S) := B.trans (by gcongr; linarith)
  have c4 : 1/4 ≤ erfc G := by unfold erfc; rw [hG]; linarith
  have q := eighth_low c4
  have value : tailAt NormcdfInv.side.c root (√2*G) = 1/2*(1-dv X) := by rw [side_two]; unfold erfc; rw [hG]
  have E1 : √2*(24.4/2^48*S) ≤ 1/2^40*dv X := by
    calc √2*(24.4/2^48*S) ≤ 1.41422*(24.4/2^48*(2.66*dv X)) := by gcongr
      _ = 1.41422*24.4/2^48*2.66*dv X := by ring
      _ ≤ _ := by gcongr; norm_num
  have half : 2/√π*(√π/2) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  -- `G` is at least `√π/2*X`.
  have G2 : 0.886*dv X ≤ G := by
    have l := Erf.erf_linear G0.le
    have m := erfc_move le_rfl G0.le
    unfold erfc at m
    rw [Erf.erf_zero, hG, show -(0:ℝ)^2 = 0 by norm_num, exp_zero, mul_one, _root_.sub_zero] at m
    have m : dv X ≤ 2/√π*G := by linarith
    calc 0.886*dv X ≤ √π/2*dv X := by gcongr
      _ ≤ √π/2*(2/√π*G) := by gcongr
      _ = (2/√π*(√π/2))*G := by ring
      _ = G := by rw [half, one_mul]
  have G3 : 1.4142*(0.886*dv X) ≤ √2*G := by gcongr
  refine walk_nearest side_factor NormcdfInv.mid_clear NormcdfInv.mid_runs NormcdfInv.mid_cover (by norm_num) N B ?_ ?_
    (fun s hs n lo hi h => ?_) side_strict
  · rw [show 864026624 - 1 = (150-49)*2^23+16777215 by norm_num, cut_spot (g := 49) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)]
    linarith
  · rw [show 1066614441 = (150-24)*2^23+9649833 by norm_num, cut_spot (g := 24) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)]
    linarith
  · have kd := List.all_eq_true.mp NormcdfInv.mid_kinds s hs
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at kd
    have h := spot_scale h
    have s0 : 0 ≤ spotAt s n/√2 := by unfold spotAt; positivity
    have h' := abs_le.mp h
    have mv := (tail_move s0 (by linarith) G0.le (by linarith) h (by linarith)).2
    have e : exp (-G^2)*exp (G^2) = 1 := by rw [← exp_add]; simp
    have mv' : |erfc (spotAt s n/√2) - erfc G| ≤ 24.5/2^48*dv X := by
      refine mv.trans ?_
      rw [hS, show (1+1/2^20)*(2/√π*exp (-G^2))*(24.4/2^48*(√π/2*exp (G^2)*dv X)) =
        (1+1/2^20)*24.4/2^48*((2/√π*(√π/2))*(exp (-G^2)*exp (G^2)))*dv X by ring, half, e]
      gcongr; norm_num
    rw [value]
    refine ⟨?_, ?_⟩
    · rw [kd.1]
      change _ ≤ ((27:ℕ):ℝ)/2^48*(((1:ℕ):ℝ)/2 - tailAt NormcdfInv.side.c root (spotAt s n))
      rw [side_eq]
      have cG : erfc G = 1 - dv X := by unfold erfc; rw [hG]
      rw [cG] at mv'
      rw [show 1/2*erfc (spotAt s n/√2) - 1/2*(1-dv X) = 1/2*(erfc (spotAt s n/√2) - (1-dv X)) by ring, abs_mul, abs_of_pos (by norm_num)]
      have m := abs_le.mp mv'
      push_cast
      norm_num [-abs_mul, -abs_nonneg] at *; linarith
    · rw [kd.2]; exact grid

/-! ### The arguments -/

theorem half_real : real 0x3f000000#32 = 1/2 := by unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; norm_num
theorem two_word : finite 0x40000000#32 ∧ val 0x40000000#32 = 2^150 := ⟨word_finite (by decide), by decide +kernel⟩
theorem neg_two_word : finite (fneg 0x40000000#32) ∧ val (fneg 0x40000000#32) = -2^150 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- Doubling is exact. -/
theorem double_exact {c : W} {s : ℤ} (fc : finite c) (hc : val c = s*2^150) (hs : s = 1 ∨ s = -1) (h : p.toNat < 0x3f800000) :
    finite (fmul c p) ∧ real (fmul c p) = 2*s*real p := by
  have fp := word_finite (show p.toNat < 0x7f800000 by omega)
  obtain ⟨m, t, e, m1, m2, -⟩ := mantissa fp
  have t1 : t ≤ 149 := by
    by_contra c
    have lt : value F.n p.toNat ≤ value F.n 0x3f800000 := value_le.mpr h.le
    have k := (val_code p).1
    rw [Nat.mod_eq_of_lt (by omega), e] at k
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel, ← k] at lt
    have : 2^23*2^150 ≤ m*2^t := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have fit : EFT.Fits F (2*s*val p) := by
    refine fits_of m (t+1) ?_ m1.le (by omega)
    rw [Int.natAbs_mul, Int.natAbs_mul, e, pow_succ]
    rcases hs with rfl | rfl <;> simp <;> ring
  obtain ⟨f, v⟩ := mul_exact fc fp (y := 2*s*val p) (by rw [hc]; ring) fit
  refine ⟨f, ?_⟩
  change real (EFT.Lane.mul c p) = _
  unfold real
  rw [v]; push_cast; ring

/-- `1/8 ≤ p < 1/2` -/
theorem low_nearest (h0 : 0x3e000000 ≤ p.toNat) (h1 : p.toNat < 0x3f000000) (tab : ∀ w ∈ NormcdfInv.hard, w ≠ p) {G : ℝ}
    (hG : erfc G = 2*real p) : Nearest (√2*G) (fadd (nCenter (argOf p)).hi (nCenter (argOf p)).lo) := by
  have lo : 1/8 ≤ real p := by
    have := (word_order (a := 0x3e000000#32) (b := p) (by decide) (by omega)).mpr h0
    rwa [show real 0x3e000000#32 = 1/8 by unfold real; rw [show val 0x3e000000#32 = 2^146 by decide +kernel]; norm_num] at this
  have hi : real p ≤ 1/2-1/2^25 := by
    have := (word_order (a := p) (b := 0x3effffff#32) (by omega) (by decide)).mpr (by change _ ≤ 0x3effffff; omega)
    rwa [show real 0x3effffff#32 = 1/2-1/2^25 by
      unfold real; rw [show val 0x3effffff#32 = 16777215*2^124 by decide +kernel]; push_cast; norm_num] at this
  obtain ⟨f, v⟩ := double_exact (p := p) neg_two_word.1 (s := -1) (by rw [neg_two_word.2]; norm_num) (.inr rfl) (by omega)
  have e : argOf p = asif_df_2sum 0x3f800000#32 (fmul (fneg 0x40000000#32) p) := by
    unfold argOf; rw [AsIf.Atan.ult_t (by exact h1)]; rfl
  have v : real (fmul (fneg 0x40000000#32) p) = -(2*real p) := by rw [v]; push_cast; ring
  obtain ⟨o, d⟩ := two_real one_finite f (by
    rw [v, abs_neg, one_eq, abs_one, abs_of_pos (by linarith)]; linarith)
  rw [← e, v, one_eq] at d
  rw [← e] at o
  have x0 : 1/2^24 ≤ dv (argOf p) := by rw [d]; linarith
  have x3 : dv (argOf p) ≤ 3/4 := by rw [d]; linarith
  refine mid_nearest o x0 (hi_le o (lt_of_lt_of_le (by positivity) x0) x3) x3 (by unfold erfc at hG; rw [d]; linarith) ?_
  obtain ⟨z, e1, e2⟩ := float_grid (a := p) (H := 26) (by omega) (by norm_num) (.inr (by linarith))
  exact ⟨z, by rw [d, ← e1]; ring, fun k h => nMidCode_low h (by omega) e2 tab⟩

/-- `1/2 < p ≤ 7/8` -/
theorem high_nearest (h0 : 0x3f000000 < p.toNat) (h1 : p.toNat ≤ 0x3f600000) {G : ℝ} (hG : erfc G = 2 - 2*real p) :
    Nearest (√2*G) (fadd (nCenter (argOf p)).hi (nCenter (argOf p)).lo) := by
  have lo : 1/2+1/2^24 ≤ real p := by
    have := (word_order (a := 0x3f000001#32) (b := p) (by decide) (by omega)).mpr (by change 0x3f000001 ≤ _; omega)
    rwa [show real 0x3f000001#32 = 1/2+1/2^24 by
      unfold real; rw [show val 0x3f000001#32 = 8388609*2^125 by decide +kernel]; push_cast; norm_num] at this
  have hi : real p ≤ 7/8 := by
    have := (word_order (a := p) (b := 0x3f600000#32) (by omega) (by decide)).mpr h1
    rwa [show real 0x3f600000#32 = 7/8 by
      unfold real; rw [show val 0x3f600000#32 = 7*2^146 by decide +kernel]; push_cast; norm_num] at this
  obtain ⟨f, v⟩ := double_exact (p := p) two_word.1 (s := 1) (by rw [two_word.2]; norm_num) (.inl rfl) (by omega)
  have e : argOf p = asif_df_2sum (fmul 0x40000000#32 p) (fneg 0x3f800000#32) := by
    unfold argOf; rw [AsIf.Atan.ult_f (by exact h0.le)]; rfl
  have v : real (fmul 0x40000000#32 p) = 2*real p := by rw [v]; push_cast; ring
  obtain ⟨o, d⟩ := two_real f ((fneg_finite _).mpr one_finite) (by
    rw [v, real_neg, abs_neg, abs_of_pos (by linarith), one_eq, abs_one]; linarith)
  rw [← e, v, real_neg, one_eq] at d
  rw [← e] at o
  have x0 : 1/2^24 ≤ dv (argOf p) := by rw [d]; linarith
  have x3 : dv (argOf p) ≤ 3/4 := by rw [d]; linarith
  refine mid_nearest o x0 (hi_le o (lt_of_lt_of_le (by positivity) x0) x3) x3 (by unfold erfc at hG; rw [d]; linarith) ?_
  obtain ⟨z, e1, e2⟩ := float_grid (a := p) (H := 26) (by omega) (by norm_num) (.inr (by linarith))
  have zl : z ≤ 2^26 := by
    have : (z:ℝ) ≤ ((2^26 : ℕ) : ℝ) := by
      rw [e1, div_le_iff₀ (by positivity)] at hi
      push_cast; linarith
    exact_mod_cast this
  refine ⟨2^26-z, ?_, fun k h => nMidCode_high h h0.le (by omega) (by rw [e2, Nat.sub_sub_self zl])⟩
  rw [d, Nat.cast_sub zl, e1]; push_cast; ring

/-- `7/8 < p < 1`: the distance from 1 is exact, and no entry of the table. -/
theorem far_nearest (h0 : 0x3f600000 < p.toNat) (h1 : p.toNat < 0x3f800000) {G : ℝ} (hG : erfc G = 2 - 2*real p) :
    Nearest (√2*G) (fadd (nTail (fsub 0x3f800000#32 p)).hi (nTail (fsub 0x3f800000#32 p)).lo) := by
  have fp := word_finite (show p.toNat < 0x7f800000 by omega)
  have lo : 7/8 ≤ real p := by
    have := (word_order (a := 0x3f600000#32) (b := p) (by decide) (by omega)).mpr h0.le
    rwa [show real 0x3f600000#32 = 7/8 by
      unfold real; rw [show val 0x3f600000#32 = 7*2^146 by decide +kernel]; push_cast; norm_num] at this
  have hi : real p < 1 := by
    rw [← one_eq, ← not_le, word_order (by decide) (by omega)]; change ¬ 0x3f800000 ≤ _; omega
  obtain ⟨z, e1, e2⟩ := float_grid (a := p) (H := 24) (by omega) (by norm_num) (.inr (by linarith))
  have z1 : z < 2^24 := by
    have : (z:ℝ) < ((2^24 : ℕ) : ℝ) := by
      rw [e1, div_lt_iff₀ (by positivity)] at hi
      push_cast; linarith
    exact_mod_cast this
  have ex : val 0x3f800000#32 - val p = ((2^24-z : ℕ) : ℤ)*2^125 := by
    rw [e2, show val 0x3f800000#32 = 2^149 by decide +kernel, Nat.cast_sub z1.le]; push_cast; ring
  obtain ⟨f, v⟩ := Alg.fsub_exact one_finite fp (fits_of (2^24-z) 125 (by rw [ex, Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by omega) (by norm_num))
  have r : real (fsub 0x3f800000#32 p) = 1 - real p := by
    have r1 := one_eq
    unfold real at r1 ⊢
    rw [v, ← r1]; push_cast; ring
  obtain ⟨p1, p2, -⟩ := pos_word f (by rw [r]; linarith)
  have q : real 0x3e000000#32 = 1/8 := by unfold real; rw [show val 0x3e000000#32 = 2^146 by decide +kernel]; norm_num
  refine NormcdfInv.tail_nearest p1 ((word_order (a := fsub 0x3f800000#32 p) (b := 0x3e000000#32) (by omega) (by decide)).mp (by rw [r, q]; linarith))
    (fun w hw e => ?_) (by rw [hG, r]; ring)
  have all : (NormcdfInv.hard.all fun w => decide (val w % 2^125 ≠ 0)) = true := by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.mp all w hw)
  rw [e, v, ex] at this
  exact this (Int.mul_emod_left _ _)

end NormcdfInv

open ErfInv Erf NormcdfInv AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.NormcdfInv

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- **Every input between 0 and 1.** The result for 1/2 is the zero. -/
theorem normcdfinvf_correct {x : BitVec 32} (fx : finite x) (x0 : 0 < real x) (x1 : real x < 1) :
    (real x = 1/2 ∧ as_if_normcdfinvf_cr x = 0#32) ∨ Rounds (normcdfInv (real x)) (as_if_normcdfinvf_cr x) := by
  obtain ⟨w0, w1, -⟩ := pos_word fx x0
  have top : x.toNat < 0x3f800000 := by
    rw [← one_eq, ← not_le, word_order (by decide) (by omega)] at x1
    change ¬ 0x3f800000 ≤ _ at x1; omega
  have inv := erfc_erfcInv (x := 2*real x) (by linarith) (by linarith)
  have sp := Normcdf.two_pos'
  have zero : erfc 0 = 1 := by unfold erfc; rw [Erf.erf_zero, _root_.sub_zero]
  rw [normcdfInv_eq x0 x1]
  -- The sign of the result.
  have low (h : x.toNat < 0x3f000000) : 0 < erfcInv (2*real x) := by
    have : real x < 1/2 := by
      rw [← half_real, ← not_le, word_order (by decide) (by omega)]; change ¬ 0x3f000000 ≤ _; omega
    exact erfc_strictAnti.lt_iff_gt.mp (by rw [inv, zero]; linarith)
  have flip {y : BitVec 32} (h : x.toNat < 0x3f000000) (n : Nearest (√2*erfcInv (2*real x)) y) :
      Rounds (-(√2*erfcInv (2*real x))) (y ^^^ AsIf.Sincos.signWord true) :=
    rounds_flip (mul_pos sp (low h)) n true
  by_cases tab : x ∈ NormcdfInv.hard
  · obtain ⟨r, hr, ok⟩ := NormcdfInv.table_hit tab
    simp only [NormcdfInv.rowOk, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, Nat.beq_eq] at ok
    obtain ⟨⟨a, b⟩, c⟩ := ok
    have ex : r.2.exact NormcdfInv.side r.1 = true := List.all_eq_true.mp NormcdfInv.rows_exact r hr
    obtain ⟨g1, -, -, -, -, -, n1, n2, -, H1, -⟩ := place_spec (AsIf.ErfInv.Strip.exact_spec ex).1
    have v : real x = r.1/2^r.2.H := by
      unfold real
      rw [b, show (2:ℝ)^149 = 2^r.2.H*2^(149-r.2.H) by rw [← pow_add]; congr 1; omega]
      push_cast; field_simp
    have lt : (150-r.2.g)*2^23+r.2.band.lo+1 < 2^31 := by omega
    have n : Nearest (√2*erfcInv (2*real x)) (BitVec.ofNat 32 ((150-r.2.g)*2^23+r.2.band.lo+1)) :=
      exact_nearest NormcdfInv.side_factor ex NormcdfInv.side_strict (by rw [NormcdfInv.side_two, inv, v]; ring) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have f := flip a n
    have w : as_if_normcdfinvf_cr x = BitVec.ofNat 32 ((150-r.2.g)*2^23+r.2.band.lo+1) ^^^ AsIf.Sincos.signWord true := by
      rw [← AsIf.Sincos.or_sign (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact lt)]
      apply BitVec.eq_of_toNat_eq
      rw [c, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (AsIf.Sincos.signWord true).toNat = 2^31*1 from rfl,
        ← Nat.two_pow_add_eq_or_of_lt lt, mul_one]
    right; rw [w]; exact f
  by_cases half : x.toNat = 0x3f000000
  · have e : x = 0x3f000000#32 := BitVec.eq_of_toNat_eq half
    exact .inl ⟨by rw [e]; exact half_real, by rw [e]; decide +kernel⟩
  right
  rw [NormcdfInv.table_miss tab (by omega) top half]
  rcases Nat.lt_or_gt_of_ne half with c | c
  · have n : Nearest (√2*erfcInv (2*real x)) (nMain x) := by
      unfold nMain
      rw [AsIf.Atan.ule_t (b := 0x3f600000#32) (by change _ ≤ 0x3f600000; omega), Bool.and_true]
      rcases Nat.lt_or_ge x.toNat 0x3e000000 with d | d
      · rw [AsIf.Atan.ule_f (by exact d), Bool.cond_false, show farOf x = x by unfold farOf; rw [AsIf.Atan.ult_t (by exact c)]; rfl]
        exact NormcdfInv.tail_nearest w0 d.le (fun w hw e => tab (e ▸ hw)) inv
      · rw [AsIf.Atan.ule_t (by exact d)]
        exact NormcdfInv.low_nearest d c (fun w hw e => tab (e ▸ hw)) inv
    have r := flip c n
    rwa [show nSign x = AsIf.Sincos.signWord true by unfold nSign; rw [AsIf.Atan.ult_t (by exact c)]; rfl,
      AsIf.Sincos.or_sign (by have := n.1; omega)]
  · have r1 : 1/2 < real x := by
      rw [← half_real, ← not_le, word_order (by omega) (by decide)]; change ¬ _ ≤ 0x3f000000; omega
    have inv' : erfc (-erfcInv (2*real x)) = 2 - 2*real x := by rw [Erf.erfc_neg, inv]
    have neg : 0 < -erfcInv (2*real x) := erfc_strictAnti.lt_iff_gt.mp (by rw [inv', zero]; linarith)
    have n : Nearest (√2*(-erfcInv (2*real x))) (nMain x) := by
      unfold nMain
      rw [AsIf.Atan.ule_t (a := 0x3e000000#32) (by change 0x3e000000 ≤ _; omega), Bool.true_and]
      rcases Nat.lt_or_ge 0x3f600000 x.toNat with d | d
      · rw [AsIf.Atan.ule_f (by exact d), Bool.cond_false,
          show farOf x = fsub 0x3f800000#32 x by unfold farOf; rw [AsIf.Atan.ult_f (by exact c.le)]; rfl]
        exact NormcdfInv.far_nearest d top inv'
      · rw [AsIf.Atan.ule_t (by exact d)]
        exact NormcdfInv.high_nearest c d inv'
    left
    rw [show nSign x = 0#32 by unfold nSign; rw [AsIf.Atan.ult_f (by exact c.le)]; rfl, BitVec.zero_or,
      show -(√2*erfcInv (2*real x)) = √2*(-erfcInv (2*real x)) by ring]
    exact ⟨mul_pos sp neg, n⟩

/-- **The remaining inputs.** The zeros give the negative infinity and 1 gives the positive one. Everything else, that is
negative numbers, numbers above 1, infinities and NaNs, gives the default NaN. -/
theorem normcdfinvf_special : as_if_normcdfinvf_cr 0x00000000#32 = 0xff800000#32 ∧ as_if_normcdfinvf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_normcdfinvf_cr 0x3f800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x3f800000 < x.toNat → x ≠ 0x80000000#32 → as_if_normcdfinvf_cr x = 0x7fc00000#32 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x h n => ?_⟩
  have c : ((x &&& 0x7fffffff#32) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have : x.toNat % 2^31 = 0 := (AsIf.Atan.mag_toNat x).symm.trans (congrArg BitVec.toNat e)
    exact n (BitVec.eq_of_toNat_eq (by change _ = 2^31; have := x.isLt; omega))
  rw [nShape, c, AsIf.Atan.ult_t (by exact h)]
  rfl

/-- The condition of the last case says that `x` is not a zero and not in the domain. -/
theorem normcdfinvf_domain {x : BitVec 32} (h : ¬ (finite x ∧ 0 ≤ real x ∧ real x ≤ 1)) : 0x3f800000 < x.toNat := by
  by_contra c
  have c := not_lt.mp c
  refine h ⟨word_finite (by omega), by rw [word_real (by omega)]; positivity, ?_⟩
  rw [← one_eq, word_order (by omega) (by decide)]; exact c

end AsIfReal
