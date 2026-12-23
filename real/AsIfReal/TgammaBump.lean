import AsIfReal.TgammaSmall
import AsIfReal.Cospi

/-! The step of the last bit in `branchSmall`. -/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The words of the step -/

/-- Half a unit in the last place of `q`, above and below. -/
def stepUp (q : W) : W := (((((q &&& 0x7fffffff#32) >>> 23) &&& 255#32) - 127#32) - 24#32 + 127#32) <<< 23
def stepDown (q : W) : W := cond (((q &&& 0x7fffffff#32) &&& 0x7fffff#32) == 0#32) (fmul (stepUp q) 0x3f000000#32) (stepUp q)

theorem bump_eq (xs q : W) (num : DF) : bump xs q num = (q &&& 0x80000000#32) |||
    cond (flt 0#32 (asif_df_add_f num (fneg (fmul (stepUp q) (fabsf xs)))).hi ||
        (feq (asif_df_add_f num (fneg (fmul (stepUp q) (fabsf xs)))).hi 0#32 && flt 0#32 (asif_df_add_f num (fneg (fmul (stepUp q) (fabsf xs)))).lo))
      ((q &&& 0x7fffffff#32) + (64#32 <<< 23) + 1#32)
      (cond (flt (asif_df_add_f num (fmul (stepDown q) (fabsf xs))).hi 0#32 ||
          (feq (asif_df_add_f num (fmul (stepDown q) (fabsf xs))).hi 0#32 && flt (asif_df_add_f num (fmul (stepDown q) (fabsf xs))).lo 0#32))
        ((q &&& 0x7fffffff#32) + (64#32 <<< 23) - 1#32) ((q &&& 0x7fffffff#32) + (64#32 <<< 23))) := rfl

theorem step_words {q : W} {E f : ℕ} (E1 : 89 ≤ E) (E2 : E ≤ 116) (hf : f < 2^23) (e : q.toNat % 2^31 = E*2^23 + f) :
    (finite (stepUp q) ∧ val (stepUp q) = 2^(E-2)) ∧ finite (stepDown q) ∧ val (stepDown q) = cond (decide (f = 0)) (2^(E-3)) (2^(E-2)) := by
  have mag : (q &&& 0x7fffffff#32).toNat = E*2^23 + f := by rw [mag_eq, e]
  have up : stepUp q = BitVec.ofNat 32 ((E-24)*2^23) := by
    have a : ((q &&& 0x7fffffff#32) >>> 23) &&& 255#32 = BitVec.ofNat 32 E := by
      apply BitVec.eq_of_toNat_eq
      rw [and_low _ (k := 8) rfl, BitVec.toNat_ushiftRight, mag, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    unfold stepUp
    rw [a]
    interval_cases E <;> decide
  have words : ∀ E < 117, 89 ≤ E → (finite (BitVec.ofNat 32 ((E-24)*2^23)) ∧ val (BitVec.ofNat 32 ((E-24)*2^23)) = 2^(E-2)) ∧
      finite (fmul (BitVec.ofNat 32 ((E-24)*2^23)) 0x3f000000#32) ∧ val (fmul (BitVec.ofNat 32 ((E-24)*2^23)) 0x3f000000#32) = 2^(E-3) := by
    unfold finite; decide +kernel
  obtain ⟨w1, w2⟩ := words E (by omega) E1
  have z : (((q &&& 0x7fffffff#32) &&& 0x7fffff#32) == 0#32) = decide (f = 0) := by
    have t : ((q &&& 0x7fffffff#32) &&& 0x7fffff#32).toNat = f := by rw [frac_eq, mag]; omega
    by_cases h : f = 0
    · rw [decide_eq_true h, beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [t, h]; rfl
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro c; rw [c] at t; exact h t.symm
  unfold stepDown
  rw [z, up]
  refine ⟨w1, ?_⟩
  cases decide (f = 0)
  · exact w1
  · exact w2

/-! ### The cells next to `q` -/

/-- The numbers next to the word `(e+2)*2^23+f`. -/
theorem next_values {e f P : ℕ} (hP : P = 2^e) (hf : f < 2^23) : value F.n ((e+2)*2^23+f) = (2^23+f)*(2*P) ∧ value F.n ((e+2)*2^23+f+1) = (2^23+f+1)*(2*P) ∧
    (2^23+f+2)*(2*P) ≤ value F.n ((e+2)*2^23+f+1+1) ∧ value F.n ((e+2)*2^23+f-1) + cond (decide (f = 0)) P (2*P) = (2^23+f)*(2*P) ∧
    value F.n ((e+2)*2^23+f-2) + 2*P ≤ (2^23+f)*(2*P) := by
  have at0 (k m : ℕ) (a : 2^23 ≤ m) (b : m ≤ 2^24) : value F.n (k*2^23+m) = m*2^k := AsIf.MathCore.value_at a b
  have p1 : 2^(e+1) = 2*P := by rw [hP, pow_succ']
  have p2 : 2^(e+2) = 4*P := by rw [hP, pow_add]; ring
  have p0 : 0 < P := by rw [hP]; exact Nat.two_pow_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (e+2)*2^23+f = (e+1)*2^23+(2^23+f) by omega, at0 _ _ (by omega) (by omega), p1]
  · rw [show (e+2)*2^23+f+1 = (e+1)*2^23+(2^23+f+1) by omega, at0 _ _ (by omega) (by omega), p1]
  · by_cases h : f+2 ≤ 2^23
    · rw [show (e+2)*2^23+f+1+1 = (e+1)*2^23+(2^23+f+2) by omega, at0 _ _ (by omega) (by omega), p1]
    · rw [show (e+2)*2^23+f+1+1 = (e+2)*2^23+(2^23+1) by omega, at0 _ _ (by omega) (by omega), p2, show 2^23+f+2 = 2^24+1 by omega]
      omega
  · by_cases h : f = 0
    · rw [show (e+2)*2^23+f-1 = e*2^23+(2^24-1) by omega, at0 _ _ (by omega) (by omega), ← hP, decide_eq_true h, Bool.cond_true, h]
      omega
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [show (e+2)*2^23+g.succ-1 = (e+1)*2^23+(2^23+g) by omega, at0 _ _ (by omega) (by omega), p1, decide_eq_false h, Bool.cond_false, ← Nat.succ_mul]
      rfl
  · by_cases h : f ≤ 1
    · rw [show (e+2)*2^23+f-2 = e*2^23+(2^24+f-2) by omega, at0 _ _ (by omega) (by omega), ← hP]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> omega
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.mp h)
      rw [show (e+2)*2^23+(g+(1+1))-2 = (e+1)*2^23+(2^23+g) by omega, at0 _ _ (by omega) (by omega), p1, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)

theorem cut_eq (i : ℕ) : cut i = ((value F.n i : ℝ) + value F.n (i+1))/2^150 := by unfold cut mid; rw [Nat.cast_add]

theorem cuts_real {a0 a1 a2 a3 a4 M P : ℕ} {z : Bool} {m h : ℝ} (hm : m = M) (hh : h = 2*P/2^150) (v0 : a0 = M*(2*P)) (v1 : a1 = (M+1)*(2*P))
    (v2 : (M+2)*(2*P) ≤ a2) (v3 : a3 + cond z P (2*P) = M*(2*P)) (v4 : a4 + 2*P ≤ M*(2*P)) :
    (a0:ℝ)/2^149 = m*(2*h) ∧ ((a0:ℝ)+a1)/2^150 = m*(2*h) + h ∧ ((a0:ℝ)+a1)/2^150 + 2*h ≤ ((a1:ℝ)+a2)/2^150 ∧
      ((a3:ℝ)+a0)/2^150 = m*(2*h) - cond z (h/2) h ∧ ((a4:ℝ)+a3)/2^150 + h ≤ ((a3:ℝ)+a0)/2^150 := by
  have w0 : (a0:ℝ) = M*(2*P) := by exact_mod_cast v0
  have w1 : (a1:ℝ) = (M+1)*(2*P) := by exact_mod_cast v1
  have w2 : ((M:ℝ)+2)*(2*P) ≤ a2 := by exact_mod_cast v2
  have w4 : (a4:ℝ) + 2*P ≤ M*(2*P) := by exact_mod_cast v4
  have T : (0:ℝ) < 2^150 := by positivity
  have t : (2:ℝ)^150 = 2*2^149 := pow_succ' _ _
  have T' : (0:ℝ) < 2^149 := by positivity
  rw [hm, hh]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [w0, t]; field_simp
  · rw [w0, w1]; field_simp; ring
  · have e : ((a0:ℝ) + a1)/2^150 + 2*(2*P/2^150) = (a0 + a1 + 4*P)/2^150 := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ T.le
    rw [w0]; linarith
  · cases z
    · have w3 : (a3:ℝ) + 2*P = M*(2*P) := by exact_mod_cast v3
      rw [Bool.cond_false, w0, show (a3:ℝ) = M*(2*P) - 2*P by linarith]; ring
    · have w3 : (a3:ℝ) + P = M*(2*P) := by exact_mod_cast v3
      rw [Bool.cond_true, w0, show (a3:ℝ) = M*(2*P) - P by linarith]; ring
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ T.le
    rw [w0]; linarith

/-- The midpoints next to the word `E*2^23+f`. -/
theorem cuts {E f : ℕ} (E1 : 2 ≤ E) (hf : f < 2^23) : ∃ H : ℝ, H = 2^(E-1)/2^150 ∧
    (value F.n (E*2^23+f) : ℝ)/2^149 = (2^23+f)*(2*H) ∧ cut (E*2^23+f) = (2^23+f)*(2*H) + H ∧ cut (E*2^23+f) + 2*H ≤ cut (E*2^23+f+1) ∧
    cut (E*2^23+f-1) = (2^23+f)*(2*H) - cond (decide (f = 0)) (H/2) H ∧ cut (E*2^23+f-2) + H ≤ cut (E*2^23+f-1) := by
  obtain ⟨e, rfl⟩ : ∃ e, E = e+2 := ⟨E-2, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2^e := ⟨_, rfl⟩
  obtain ⟨v0, v1, v2, v3, v4⟩ := next_values hP hf
  have s1 : (e+2)*2^23+f-1+1 = (e+2)*2^23+f := by omega
  have s2 : (e+2)*2^23+f-2+1 = (e+2)*2^23+f-1 := by omega
  rw [show e+2-1 = e+1 by omega]
  refine ⟨_, rfl, ?_⟩
  have c0 := cut_eq ((e+2)*2^23+f)
  have c1 := cut_eq ((e+2)*2^23+f+1)
  have c3 := cut_eq ((e+2)*2^23+f-1)
  have c4 := cut_eq ((e+2)*2^23+f-2)
  rw [s1] at c3
  rw [s2] at c4
  rw [c0, c1, c3, c4]
  clear c0 c1 c3 c4 s1 s2
  exact cuts_real (by rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]) (by rw [hP, pow_succ', Nat.cast_pow, Nat.cast_ofNat]) v0 v1 v2 v3 v4

/-! ### The decision in real numbers -/

theorem step_sizes {f P R : ℝ} (f0 : 0 ≤ f) (f1 : f+1 ≤ 2^23) (P0 : 0 < P) (R1 : R ≤ P) (t1 : 1 ≤ (2^23+f)*(2*P) + P)
    (l1 : (2^23+f)*(2*P) - R ≤ 1) : P ≤ 1/2^24*(1+1/2^23) ∧ 1/2^25*(1-1/2^23) ≤ P ∧ |1 - (2^23+f)*(2*P)| ≤ 1/2^23 := by
  have a : 0 ≤ f*P := mul_nonneg f0 P0.le
  have b : (f+1)*P ≤ 2^23*P := mul_le_mul_of_nonneg_right f1 P0.le
  have hi : P ≤ 1/2^24*(1+1/2^23) := by norm_num at *; linarith
  refine ⟨hi, by norm_num at *; linarith, ?_⟩
  rw [abs_le]; constructor <;> norm_num at hi ⊢ <;> linarith

theorem step_near {N G r x : ℝ} (hx : |x| ≤ 1/2^26) (n : |N - (r - 5772156649/10^10*x)| ≤ 9/2^54) (g : |G - (1 - 5772156649/10^10*x)| ≤ 1/2^55 + 3*x^2) :
    |N - (G - (1 - r))| ≤ 7/10/2^49 ∧ |G - 1| ≤ 6/10/2^26 := by
  have s : x^2 ≤ 1/2^52 := by
    rw [← sq_abs]
    calc |x|^2 ≤ (1/2^26)^2 := by gcongr
      _ = 1/2^52 := by norm_num
  rw [abs_le] at *
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨n1, n2⟩ := n
  obtain ⟨g1, g2⟩ := g
  refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num at * <;> linarith

/-- `N` decides on which side of the midpoints `1 - r + P` and `1 - r - R` the number `G` is, and `G` is not beyond the next ones. -/
theorem step_decide {N G r P R : ℝ} (diff : |N - (G - (1 - r))| ≤ 7/10/2^49) (one : |G - 1| ≤ 6/10/2^26) (Plo : 1/2^25*(1-1/2^23) ≤ P)
    (t1 : 1 ≤ 1 - r + P) (l1 : 1 - r - R ≤ 1) (gu : 4/5/2^49 ≤ |G - (1 - r + P)|) (gd : 4/5/2^49 ≤ |G - (1 - r - R)|) :
    1/2^55 ≤ |N + -P| ∧ 1/2^55 ≤ |N + R| ∧ (0 < N + -P ∧ 1 - r + P < G ∨ ¬ 0 < N + -P ∧ G < 1 - r + P) ∧
      (N + R < 0 ∧ G < 1 - r - R ∨ ¬ N + R < 0 ∧ 1 - r - R < G) ∧ G < 1 - r + P + 2*P ∧ 1 - r - R - P < G := by
  obtain ⟨d1, d2⟩ := abs_le.mp diff
  obtain ⟨o1, o2⟩ := abs_le.mp one
  obtain ⟨ε, he⟩ : ∃ ε : ℝ, ε = 1/2^49 := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : (1:ℝ)/2^55 = ε/64 := by rw [he]; norm_num
  have e2 : (7:ℝ)/10/2^49 = 7/10*ε := by rw [he]; norm_num
  have e3 : (4:ℝ)/5/2^49 = 4/5*ε := by rw [he]; norm_num
  rw [e2] at d1 d2
  rw [e3] at gu gd
  rw [e1]
  have far : G < 1 - r + P + 2*P ∧ 1 - r - R - P < G := by constructor <;> norm_num at Plo o1 o2 ⊢ <;> linarith
  have up : ε/64 ≤ |N + -P| ∧ (0 < N + -P ∧ 1 - r + P < G ∨ ¬ 0 < N + -P ∧ G < 1 - r + P) := by
    rcases le_abs.mp gu with z | z
    · exact ⟨le_trans (by linarith) (le_abs_self _), .inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨le_trans (by linarith) (neg_le_abs _), .inr ⟨by linarith, by linarith⟩⟩
  have dn : ε/64 ≤ |N + R| ∧ (N + R < 0 ∧ G < 1 - r - R ∨ ¬ N + R < 0 ∧ 1 - r - R < G) := by
    rcases le_abs.mp gd with z | z
    · exact ⟨le_trans (by linarith) (le_abs_self _), .inr ⟨by linarith, by linarith⟩⟩
    · exact ⟨le_trans (by linarith) (neg_le_abs _), .inl ⟨by linarith, by linarith⟩⟩
  exact ⟨up.1, dn.1, up.2, dn.2, far⟩

/-- The word `C + 64*2^23` with the sign of `q` is the rounded value, if `|x| *|Γ(x)|` is between the midpoints around it. -/
theorem step_rounds {x q res : W} (x0 : real x ≠ 0) (small : |real x| < 1) {u : ℝ} (eu : u = |real x| *2^64) {C : ℕ} (C1 : 2^23 ≤ C-1) (C2 : C < 2^30)
    (l : u*cut (C-1) < |Gamma (real x)| *|real x|) (r : |Gamma (real x)| *|real x| < u*cut C) (hres : res.toNat = C + 64*2^23)
    (qs : 2^31 ≤ q.toNat ↔ 2^31 ≤ x.toNat) : Rounds (Gamma (real x)) ((q &&& 0x80000000#32) ||| res) := by
  have d0 : 0 < |real x| := abs_pos.mpr x0
  have cutY (i : ℕ) (hi : 2^23 ≤ i) : |real x| *cut (i + 64*2^23) = u*cut i := by rw [cut_shift hi, eu]; ring
  have n : Nearest |Gamma (real x)| res := by
    refine AsIfReal.nearest_of_cuts (by omega) (by omega) ?_ ?_
    · rw [hres, show C + 64*2^23 - 1 = C - 1 + 64*2^23 by omega]
      refine lt_of_mul_lt_mul_left (a := |real x|) ?_ d0.le
      rw [cutY _ C1, mul_comm |real x| |Gamma (real x)|]; exact l
    · rw [hres]
      refine lt_of_mul_lt_mul_left (a := |real x|) ?_ d0.le
      rw [cutY _ (by omega), mul_comm |real x| |Gamma (real x)|]; exact r
  refine rounds_sign x0 small n ?_
  have s : (q &&& 0x80000000#32).toNat = q.toNat/2^31*2^31 := AsIf.MathCore.sign_eq q
  have b := q.isLt
  rw [or_eq_add (k := 31) (by rw [hres]; omega) (by rw [s]; exact Nat.mul_mod_left _ _), s]
  by_cases t : 2^31 ≤ x.toNat
  · have := qs.mpr t
    rw [decide_eq_true t, Bool.cond_true]; omega
  · have : ¬ 2^31 ≤ q.toNat := fun a => t (qs.mp a)
    rw [decide_eq_false t, Bool.cond_false]; omega

/-! ### `2^-53 ≤ |x| < 2^-26` -/

theorem quotient_binade {u : ℝ} (u0 : 2^11 ≤ u) (u1 : u < 2^38) {y : W} (n : Nearest (1/u) y) : ∃ E f : ℕ, 89 ≤ E ∧ E ≤ 116 ∧ f < 2^23 ∧ y.toNat = E*2^23 + f := by
  have p : 0 < u := lt_of_lt_of_le (by positivity) u0
  have c1 : cut (89*2^23-1) < 1/2^38 := by
    unfold cut; rw [show mid (89*2^23-1) = (2^25-1)*2^87 by decide +kernel]; norm_num
  have c2 : 1/2^11 < cut (116*2^23) := by
    unfold cut; rw [show mid (116*2^23) = (2^24+1)*2^115 by decide +kernel]; norm_num
  have a : 89*2^23-1 < y.toNat := (n.2 _ (by decide)).mpr (.inl (c1.trans (one_div_lt_one_div_of_lt p u1)))
  have b : ¬ 116*2^23 < y.toNat := by
    intro h
    have t : 1/u ≤ 1/2^11 := one_div_le_one_div_of_le (by positivity) u0
    rcases (n.2 _ (by decide)).mp h with q | q
    · linarith
    · linarith [q.1]
  exact ⟨y.toNat/2^23, y.toNat % 2^23, by omega, by omega, by omega, by omega⟩

theorem small_rounds {x : W} (fx : finite x) (h : x ∉ hardInputs) (lo : 1/2^53 ≤ |real x|) (hi : |real x| < 1/2^26)
    (gap : ∀ i, 2^23 ≤ i → i < 0x7f800000 → 4/5/2^49 ≤ |(|Gamma (real x)| *|real x|) - |real x| *cut i|) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨c, m, c1, c2, m1, m2, vx⟩ := parts_small lo hi
  have d0 : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have x0 : real x ≠ 0 := abs_pos.mp d0
  have nz : val x ≠ 0 := by intro z; rw [z] at vx; have : 0 < m*2^c := by positivity
                            simp at vx; omega
  -- the branch
  have code : 0x25000000 ≤ x.toNat % 2^31 ∧ x.toNat % 2^31 < 0x32800000 := by
    have e := val_mag x
    rw [F_sign] at e
    have v1 : value F.n 0x25000000 = 2^96 := by decide +kernel
    have v2 := value_tiny
    rw [real_mag, e] at lo hi
    rw [div_le_div_iff₀ (by positivity) T] at lo
    rw [div_lt_div_iff₀ T (by positivity)] at hi
    constructor
    · rw [← value_le, v1]
      have : (2:ℝ)^96 ≤ value F.n (x.toNat % 2^31) := by linarith
      exact_mod_cast this
    · rw [← not_le, ← value_le, v2, not_le]
      have : (value F.n (x.toNat % 2^31) : ℝ) < 2^123 := by linarith
      exact_mod_cast this
  rw [at_small h (by omega) code.2, decide_eq_false (by omega), Bool.cond_false]
  unfold branchSmall
  dsimp only
  -- the scaled input and the quotient
  obtain ⟨fs, es⟩ : finite (fmul x 0x5f800000#32) ∧ val (fmul x 0x5f800000#32) = val x*2^64 :=
    mul_exact fx two64.1 (y := val x*2^64) (by rw [two64.2]; ring) (fits_of m (c+64) (by rw [Int.natAbs_mul, vx, pow_add]; norm_num; ring) (by omega) (by omega))
  have rn := fun num => rest_near (r := num) fx hi.le
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = fmul x 0x5f800000#32 := ⟨_, rfl⟩
  rw [← hxs] at fs es
  simp only [← hxs] at rn
  have rs : real xs = real x*2^64 := by unfold real; rw [es]; push_cast; ring
  obtain ⟨u, hu⟩ : ∃ u, u = |real xs| := ⟨_, rfl⟩
  have eu : u = |real x| *2^64 := by rw [hu, rs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^64)]
  have u0 : 2^11 ≤ u := by rw [eu]; norm_num at lo ⊢; linarith
  have u1 : u < 2^38 := by rw [eu]; norm_num at hi ⊢; linarith
  have ns : val xs ≠ 0 := by rw [es]; exact mul_ne_zero nz (by positivity)
  obtain ⟨y, y1, ey, ny⟩ := recip_word fs ns (by rw [← hu]; linarith [(by norm_num : (1:ℝ) ≤ 2^11), (by norm_num : (1:ℝ) ≤ 2^100), mul_le_mul u0 (by norm_num : (1:ℝ) ≤ 2^100) (by norm_num) (by linarith)])
  rw [← hu] at ny
  obtain ⟨E, f, E1, E2, f1, yE⟩ := quotient_binade u0 u1 ny
  obtain ⟨q, hq⟩ : ∃ q, q = fdiv 0x3f800000#32 xs := ⟨_, rfl⟩
  rw [← hq] at ey
  have qm : q.toNat % 2^31 = E*2^23 + f := by
    rw [ey, ← yE]; cases decide (2^31 ≤ xs.toNat) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  have fq : finite q := by unfold finite; rw [F_sign, qm, F_inf]; omega
  obtain ⟨H, hH, vq, k1, k2, k3, k4⟩ := cuts (E := E) (f := f) (by omega) f1
  have aq : |real q| = (2^23+f)*(2*H) := by rw [real_mag, val_mag, F_sign, qm, vq]
  have H0 : 0 < H := by rw [hH]; positivity
  have fr0 : (0:ℝ) ≤ f := Nat.cast_nonneg f
  have fr1 : (f:ℝ) + 1 ≤ 2^23 := by exact_mod_cast f1
  have up0 : 0 < u := lt_of_lt_of_le (by positivity) u0
  -- `q` and `x` have one sign
  have sgn : (2^31 ≤ xs.toNat ↔ 2^31 ≤ x.toNat) ∧ real q*real xs = |real q| *u := by
    have sx := Softsign.real_sign x
    have ss := Softsign.real_sign xs
    have sq := Softsign.real_sign q
    have q0 : real q ≠ 0 := by
      intro z; rw [z, abs_zero] at aq
      have : 0 < (2^23+(f:ℝ))*(2*H) := by positivity
      linarith
    rcases lt_or_gt_of_ne x0 with n | n
    · have n' : real xs < 0 := by rw [rs]; exact mul_neg_of_neg_of_pos n (by positivity)
      have a := sx.2 n
      have b := ss.2 n'
      rw [decide_eq_true b, Bool.cond_true] at ey
      have c : real q < 0 := by
        rcases lt_or_gt_of_ne q0 with r | r
        · exact r
        · have := sq.1 r; omega
      exact ⟨⟨fun _ => a, fun _ => b⟩, by rw [hu, abs_of_neg c, abs_of_neg n']; ring⟩
    · have n' : 0 < real xs := by rw [rs]; positivity
      have a := sx.1 n
      have b := ss.1 n'
      rw [decide_eq_false (by omega), Bool.cond_false] at ey
      have c : 0 < real q := by
        rcases lt_or_gt_of_ne q0 with r | r
        · have := sq.2 r; omega
        · exact r
      exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, by rw [hu, abs_of_pos c, abs_of_pos n']⟩
  -- the remainder
  obtain ⟨-, near⟩ := fdiv_near (a := 0x3f800000#32) (b := xs) (by unfold finite; decide +kernel) fs ns (by
    rw [show (val 0x3f800000#32).natAbs = 2^149 by decide +kernel, es, Int.natAbs_mul, vx]
    have : 2^96 ≤ m*2^c := le_trans (by norm_num) (Nat.mul_le_mul m1 (Nat.pow_le_pow_right (by decide) c1))
    have e : (2^64 : ℤ).natAbs = 2^64 := rfl
    rw [e]; omega)
  rw [← hq] at near
  have vq' : (val q).natAbs = (2^23+f)*2^(E-1) := by
    rw [val_mag, F_sign, qm]
    have := AsIf.MathCore.value_at (k := E-1) (m := 2^23+f) (by omega) (by omega)
    rwa [show (E-1)*2^23 + (2^23+f) = E*2^23+f by omega] at this
  have vs' : (val xs).natAbs = m*2^(c+64) := by rw [es, Int.natAbs_mul, vx, pow_add]; norm_num; ring
  obtain ⟨fr, er⟩ := AsIf.Cauchy.remainder_exact (a := 0x3f800000#32) (b := xs) (q := q) (A := 1) (k := 149) (by unfold finite; decide +kernel) fs fq
    (by decide +kernel) (by norm_num) (by norm_num) near
    (by rw [vs']; exact le_trans m1 (Nat.le_mul_of_pos_right _ (by positivity)))
    (by rw [vq']
        calc 2^47 ≤ 2^23*2^88 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    (by rw [vq', vs']
        calc 2^197 ≤ (2^23*2^137)*(2^23*2^88) := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul m1 (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))))
  obtain ⟨r, hr⟩ : ∃ r, r = fmaf (fneg q) xs 0x3f800000#32 := ⟨_, rfl⟩
  rw [← hr] at fr er
  have er : real r = 1 - |real q| *u := by
    have a : real r = real 0x3f800000#32 - real xs*real q := by rw [Softsign.real_rv r, Softsign.real_rv 0x3f800000#32, Softsign.real_rv xs, Softsign.real_rv q, er]; push_cast; ring
    rw [a, mul_comm, sgn.2]
    congr 1
    unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel, Int.cast_pow, Int.cast_ofNat]; exact div_self T.ne'
  -- `|q| *u` is within half a unit of 1
  have cutE : cut y.toNat = (2^23+f)*(2*H) + H ∧ cut (y.toNat - 1) = (2^23+f)*(2*H) - cond (decide (f = 0)) (H/2) H := by rw [yE]; exact ⟨k1, k3⟩
  obtain ⟨K, hK⟩ : ∃ K, K = cond (decide (f = 0)) (H/2) H := ⟨_, rfl⟩
  have K0 : 0 < K ∧ K ≤ H := by rw [hK]; cases decide (f = 0) <;> simp only [Bool.cond_true, Bool.cond_false] <;> constructor <;> linarith
  rw [← hK] at cutE k3
  have top1 : 1 ≤ u*cut y.toNat := by
    have : ¬ cut y.toNat < 1/u := fun q => absurd ((ny.2 _ y1).mpr (.inl q)) (lt_irrefl _)
    have := (div_le_iff₀ up0).mp (not_lt.mp this)
    linarith
  have low1 : u*cut (y.toNat - 1) ≤ 1 := by
    have : cut (y.toNat - 1) ≤ 1/u := by
      rcases (ny.2 (y.toNat-1) (by omega)).mp (by omega) with q | q
      · exact q.le
      · exact q.1.le
    rw [le_div_iff₀ up0] at this; linarith
  rw [cutE.1] at top1
  rw [cutE.2] at low1
  obtain ⟨P, hP⟩ : ∃ P, P = u*H := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = u*K := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have R0 : 0 < R ∧ R ≤ P := by rw [hP, hR]; exact ⟨mul_pos up0 K0.1, mul_le_mul_of_nonneg_left K0.2 up0.le⟩
  have quv : |real q| *u = (2^23+f)*(2*P) := by rw [aq, hP]; ring
  have t1 : 1 ≤ (2^23+f)*(2*P) + P := by rw [hP]; linarith
  have l1 : (2^23+f)*(2*P) - R ≤ 1 := by rw [hP, hR]; linarith
  obtain ⟨Phi, Plo, rsize⟩ := step_sizes fr0 fr1 P0 R0.2 t1 l1
  rw [← quv, ← er] at rsize
  obtain ⟨n1, n2, n3, n4, n5⟩ := rn r fr rsize (by rw [← hq]; exact hr.symm)
  -- the two sums
  obtain ⟨⟨fu, vu⟩, fd, vd⟩ := step_words E1 E2 f1 qm
  have fa : finite (fabsf xs) ∧ val (fabsf xs) = |val xs| ∧ real (fabsf xs) = |real xs| := by
    obtain ⟨a, b⟩ := mag_word fs
    exact ⟨a, b, by unfold real; rw [b, abs_div, abs_of_pos T]; push_cast; rfl⟩
  have ru : real (stepUp q) = H := by
    unfold real; rw [vu, hH]; push_cast
    rw [show E-1 = E-2+1 by omega, pow_succ, show (2:ℝ)^150 = 2*2^149 from pow_succ' _ _]; field_simp; ring
  have rd : real (stepDown q) = K := by
    unfold real; rw [vd, hK, hH]
    cases decide (f = 0) <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast
    · rw [show E-1 = E-2+1 by omega, pow_succ, show (2:ℝ)^150 = 2*2^149 from pow_succ' _ _]; field_simp; ring
    · rw [show E-1 = E-3+1+1 by omega, pow_succ, pow_succ, show (2:ℝ)^150 = 2*2^149 from pow_succ' _ _]; field_simp; ring
  have va' : (val (fabsf xs)).natAbs = m*2^(c+64) := by rw [fa.2.1, Int.natAbs_abs]; exact vs'
  obtain ⟨fp, ep, -⟩ := mul_pow fu fa.1 vu va' (by omega) (by omega) (by omega)
  obtain ⟨fp', ep'⟩ : finite (fmul (stepDown q) (fabsf xs)) ∧ real (fmul (stepDown q) (fabsf xs)) = real (stepDown q)*real (fabsf xs) := by
    cases hz : decide (f = 0)
    · rw [hz, Bool.cond_false] at vd
      obtain ⟨a, b, -⟩ := mul_pow fd fa.1 vd va' (by omega) (by omega) (by omega); exact ⟨a, b⟩
    · rw [hz, Bool.cond_true] at vd
      obtain ⟨a, b, -⟩ := mul_pow fd fa.1 vd va' (by omega) (by omega) (by omega); exact ⟨a, b⟩
  rw [ru, fa.2.2, ← hu, mul_comm, ← hP] at ep
  rw [rd, fa.2.2, ← hu, mul_comm, ← hR] at ep'
  -- the exact numbers
  obtain ⟨G, hG⟩ : ∃ G, G = |Gamma (real x)| *|real x| := ⟨_, rfl⟩
  have g := gamma_recip x0 hi.le
  rw [← hG] at g gap
  have cutY (i : ℕ) (hi : 2^23 ≤ i) : |real x| *cut (i + 64*2^23) = u*cut i := by rw [cut_shift hi, eu]; ring
  have gu := gap (y.toNat + 64*2^23) (by omega) (by omega)
  have gd := gap (y.toNat - 1 + 64*2^23) (by omega) (by omega)
  rw [cutY _ (by omega), cutE.1] at gu
  rw [cutY _ (by omega), cutE.2] at gd
  have eU : u*((2^23+f)*(2*H) + H) = |real q| *u + P := by rw [aq, hP]; ring
  have eD : u*((2^23+f)*(2*H) - K) = |real q| *u - R := by rw [aq, hR]; ring
  rw [eU] at gu
  rw [eD] at gd
  have qr : |real q| *u = 1 - real r := by rw [er]; ring
  have quv' := quv
  rw [qr] at gu gd
  obtain ⟨N, hN⟩ : ∃ N, N = dv (AsIf.Tgamma.rest x) := ⟨_, rfl⟩
  rw [← hN] at n5
  obtain ⟨diff, one⟩ := step_near hi.le n5 g
  obtain ⟨su, sd, cu, cd, far1, far2⟩ := step_decide diff one Plo (by rw [← qr, quv']; exact t1) (by rw [← qr, quv']; exact l1) gu gd
  have hP' : |real (fneg (fmul (stepUp q) (fabsf xs)))| ≤ 1/2^20 := by
    rw [real_neg, abs_neg, ep, abs_of_pos P0]; exact Phi.trans (by norm_num)
  have hR' : |real (fmul (stepDown q) (fabsf xs))| ≤ 1/2^20 := by rw [ep', abs_of_pos R0.1]; exact R0.2.trans (Phi.trans (by norm_num))
  have a1 := (add_sign n1 n2 (finite_minus fp) n3 n4 hP' (by rw [real_neg, ep, ← hN]; exact su)).1
  have a2 := (add_sign n1 n2 fp' n3 n4 hR' (by rw [ep', ← hN]; exact sd)).2
  rw [real_neg, ep, ← hN] at a1
  rw [ep', ← hN] at a2
  -- the rounded number
  have magq : (q &&& 0x7fffffff#32).toNat = y.toNat := by rw [mag_eq, qm, yE]
  have shift64 : (64#32 <<< 23 : W).toNat = 64*2^23 := by decide
  have qs : 2^31 ≤ q.toNat ↔ 2^31 ≤ x.toNat := by
    rw [← sgn.1, ey]
    by_cases t : 2^31 ≤ xs.toNat
    · rw [decide_eq_true t, Bool.cond_true]; omega
    · rw [decide_eq_false t, Bool.cond_false]; omega
  have small1 : |real x| < 1 := hi.trans (by norm_num)
  rw [← hxs, ← hq, bump_eq, a1, a2]
  have uk2 : u*cut y.toNat + 2*P ≤ u*cut (y.toNat+1) := by
    have := mul_le_mul_of_nonneg_left k2 up0.le
    rw [← yE] at this; rw [hP]; linarith
  have uk4 : u*cut (y.toNat-2) + P ≤ u*cut (y.toNat-1) := by
    have := mul_le_mul_of_nonneg_left k4 up0.le
    rw [← yE] at this; rw [hP]; linarith
  have cU : u*cut y.toNat = 1 - real r + P := by rw [cutE.1, eU, qr]
  have cD : u*cut (y.toNat-1) = 1 - real r - R := by rw [cutE.2, eD, qr]
  have one1 : (1#32 : W).toNat = 1 := rfl
  have y23 : 2^23 + 2 ≤ y.toNat := by omega
  have y30 : y.toNat + 1 < 2^30 := by omega
  clear rn near vq' vs' va' gap k1 k2 k3 k4 aq
  rcases cu with ⟨s1, w⟩ | ⟨s1, w⟩
  · rw [decide_eq_true s1, Bool.cond_true]
    refine step_rounds x0 small1 eu (C := y.toNat+1) (by omega) y30 (by rw [Nat.add_sub_cancel, cU, ← hG]; exact w) (by rw [← hG]; linarith) ?_ qs
    rw [BitVec.toNat_add, BitVec.toNat_add, magq, shift64, one1]; omega
  · rw [decide_eq_false s1, Bool.cond_false]
    rcases cd with ⟨s2, w'⟩ | ⟨s2, w'⟩
    · rw [decide_eq_true s2, Bool.cond_true]
      refine step_rounds x0 small1 eu (C := y.toNat-1) (by omega) (by omega) (by rw [show y.toNat - 1 - 1 = y.toNat - 2 by omega, ← hG]; linarith)
        (by rw [cD, ← hG]; exact w') ?_ qs
      rw [BitVec.toNat_sub, BitVec.toNat_add, magq, shift64, one1]; omega
    · rw [decide_eq_false s2, Bool.cond_false]
      refine step_rounds x0 small1 eu (C := y.toNat) (by omega) (by omega) (by rw [cD, ← hG]; exact w') (by rw [cU, ← hG]; exact w) ?_ qs
      rw [BitVec.toNat_add, magq, shift64]; omega

end AsIfReal.Tgamma
