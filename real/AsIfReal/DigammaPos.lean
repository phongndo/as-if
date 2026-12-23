import AsIfReal.DigammaLarge
import AsIfReal.DigammaCell
import AsIfReal.StirlingRound

/-! The error of the C code for positive inputs, and the last rounding. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Trigamma (pair_one)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r x : DF} {w : W} {y δ E X : ℝ}

/-! ### The last rounding -/

theorem rounds_same {v : ℝ} (h : Rounds v w) (y0 : |v - y| < |y|) (far : ∀ i, |v - y| < |(|y| - cut i)|) : Rounds y w := by
  rcases h with ⟨v0, n⟩ | ⟨v0, s, n⟩
  · have p : 0 < y := by
      by_contra c
      rw [abs_of_nonpos (not_lt.mp c), abs_lt] at y0; linarith [y0.2]
    rw [abs_of_pos p] at far
    exact .inl ⟨p, nearest_same n far⟩
  · have p : y < 0 := by
      by_contra c
      rw [abs_of_nonneg (not_lt.mp c), abs_lt] at y0; linarith [y0.1]
    rw [abs_of_neg p] at far
    refine .inr ⟨p, s, nearest_same n fun i => ?_⟩
    rw [show -v - -y = -(v - y) by ring, abs_neg]; exact far i

theorem Away.cut (a : Away δ y) (lo : 1/2^126 ≤ |y|) (hδ : δ*2^25 < |y|) (i : ℕ) : δ < |(|y| - AsIfReal.cut i)| := by
  rcases cut_form i with ⟨z, j, b, c, o, e⟩ | h
  · rw [e]; exact a z j b c o
  · have k : (1 - 1/2^24)/2^126 ≤ (1 - 1/2^24) * |y| := by rw [div_eq_mul_one_div]; gcongr
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    have : 0 < |y| := lt_of_lt_of_le (by positivity) lo
    linarith

/-- **The last addition gives the correct result.** -/
theorem rounds_sum (f1 : finite r.hi) (f2 : finite r.lo) (near : |dv r - y| ≤ δ) (a : Away δ y) (lo : 1/2^126 ≤ |y|)
    (hδ : δ*2^25 < |y|) : Rounds y (fadd r.hi r.lo) := by
  have p : 0 < |y| := lt_of_lt_of_le (by positivity) lo
  have small : |dv r - y| < |y| := by have := (abs_nonneg _).trans near; linarith
  have v0 : dv r ≠ 0 := by
    intro z; rw [z, zero_sub, abs_neg] at small; exact lt_irrefl _ small
  exact rounds_same (nearest_sum f1 f2 v0) small fun i => near.trans_lt (a.cut lo hδ i)

theorem rounds_pair (h : Is r y E) (a : Away δ y) (e : E ≤ δ) (lo : 1/2^126 ≤ |y|) (hδ : δ*2^25 < |y|) :
    Rounds y (fadd r.hi r.lo) := rounds_sum h.1.hi h.1.lo (h.2.trans e) a lo hδ

/-! ### Two values -/

/-- `digamma 1` and `digamma 2`. -/
theorem two_values : -(58/100) ≤ digamma 1 ∧ digamma 2 ≤ 423/1000 := by
  have L := fun t ht => log_two (P := 60) t ht
  have a := psi_near (v := 0) (K := 1) (P := 60) (n := 9) (e := 3) (N := 1) (H := 0) (A := 1) (G := 0) (by norm_num) L (by decide) (by decide)
    (by decide +kernel) (by norm_num)
  have b := psi_near (v := 0) (K := 1) (P := 60) (n := 8) (e := 3) (N := 1) (H := 0) (A := 2) (G := 0) (by norm_num) L (by decide) (by decide)
    (by decide +kernel) (by norm_num)
  have a1 := a.lower (by norm_num)
  have b1 := b.upper (by norm_num)
  have a2 : -58*2^60 ≤ (AsIf.Digamma.psi (2^60) 1 (AsIf.Digamma.ratio (2^60) 2 1) 9 3 1 0 1).lo*100 := by decide +kernel
  have b2 : ((AsIf.Digamma.psi (2^60) 1 (AsIf.Digamma.ratio (2^60) 2 1) 8 3 1 0 2).hi : ℤ)*1000 ≤ 423*2^60 := by decide +kernel
  have a2 : (-58:ℝ)*2^60 ≤ (AsIf.Digamma.psi (2^60) 1 (AsIf.Digamma.ratio (2^60) 2 1) 9 3 1 0 1).lo*100 := by exact_mod_cast a2
  have b2 : ((AsIf.Digamma.psi (2^60) 1 (AsIf.Digamma.ratio (2^60) 2 1) 8 3 1 0 2).hi : ℝ)*1000 ≤ 423*2^60 := by exact_mod_cast b2
  norm_num at a1 b1 a2 b2 ⊢
  constructor <;> linarith

/-! ### Below 1 -/

theorem word_one : finite 0x3f800000#32 ∧ val 0x3f800000#32 = 2^149 := by unfold finite; decide +kernel

theorem ok_word (f : finite w) : Ok ⟨w, 0#32⟩ ∧ dv ⟨w, 0#32⟩ = real w := by
  obtain ⟨o, e⟩ := is_word f
  exact ⟨o, by have := abs_nonpos_iff.mp e; linarith⟩

/-- `1 + w` in a pair is exact. -/
theorem add_one (f : finite w) (h : |real w| ≤ 1) : Pair (val w + 2^149) (asif_df_add_f ⟨w, 0#32⟩ 0x3f800000#32) := by
  have r1 : real 0x3f800000#32 = 1 := by unfold real; rw [word_one.2]; push_cast; norm_num
  have two := two_pair f word_one.1 (by rw [r1, abs_one]; norm_num [-abs_nonneg] at *; linarith)
  rw [word_one.2] at two
  have z : val (0#32 : W) = 0 := by decide +kernel
  have fz : finite (0#32 : W) := by unfold finite; decide +kernel
  obtain ⟨f2, e2⟩ := fadd_exact two.lo fz (by rw [z, Int.add_zero]; exact fits two.lo)
  rw [z, Int.add_zero] at e2
  have o := ok_of_pair two
  have s := low_nat o.1
  have rl : real (fadd (asif_df_2sum w 0x3f800000#32).lo 0#32) = real (asif_df_2sum w 0x3f800000#32).lo := by unfold real; rw [e2]
  have d := o.2
  unfold dv at d
  have b : |((val w + 2^149 : ℤ):ℝ)/2^149| ≤ 2 := by
    have : ((val w + 2^149 : ℤ):ℝ)/2^149 = real w + 1 := by unfold real; rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, add_div, div_self (by positivity : (2:ℝ)^149 ≠ 0)]
    rw [this]; have := abs_add_le (real w) 1; rw [abs_one] at this; linarith
  have P := pair_fast two.hi f2 (add_real two.hi f2 (by rw [rl, d]; exact b.trans (by norm_num))).1 (.inl (by rw [e2]; omega))
  rw [e2, two.sum] at P
  exact P

theorem small_arg (f : finite w) (h0 : 0 < val w) (h1 : val w < 2^149) :
    Arg (1 + real w) (asif_df_add_f ⟨w, 0#32⟩ 0x3f800000#32) ∧ val (asif_df_add_f ⟨w, 0#32⟩ 0x3f800000#32).hi < 5*2^149 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have P := add_one f (by
    unfold real; rw [abs_div, abs_int, abs_of_pos T, div_le_one T]
    have : (val w).natAbs ≤ 2^149 := by omega
    exact_mod_cast this)
  obtain ⟨o, d⟩ := ok_of_pair P
  have l := low_nat o
  have s := P.sum
  have b : val (asif_df_add_f ⟨w, 0#32⟩ 0x3f800000#32).hi < 5*2^149 := by omega
  refine ⟨⟨o, ?_, fun c => absurd b (not_lt.mpr c)⟩, b⟩
  rw [d]; unfold real; push_cast; field_simp; ring

/-- The root is not near a multiple of `2^-25`. -/
theorem root_far {n : ℤ} (h : y*2^25 = n) : 1/2^27 ≤ |y - root| := by
  obtain ⟨q, s, e, s1, s2⟩ : ∃ q s : ℕ, AsIf.Digamma.rootAt = q*2^124 + s ∧ 2^122 ≤ s ∧ s ≤ 3*2^122 :=
    ⟨AsIf.Digamma.rootAt/2^124, AsIf.Digamma.rootAt%2^124, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have c : (2^122 : ℤ) ≤ |n*2^124 - (AsIf.Digamma.rootAt : ℤ)| := by
    rw [e, Int.abs_eq_natAbs]
    rcases le_or_gt n q with k | k
    · omega
    · omega
  have c : (2^122 : ℝ) ≤ |n*2^124 - (AsIf.Digamma.rootAt : ℝ)| := by exact_mod_cast c
  have d : y - root = (n*2^124 - (AsIf.Digamma.rootAt : ℝ))/2^149 := by
    unfold root; rw [← h]; field_simp
  rw [d, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), le_div_iff₀ (by positivity)]
  refine le_trans (by norm_num) c

theorem far_word (f : finite w) (m : ℕ) : 1/2^27 ≤ |m + real w - root| ∨ |real w| < 1/4 := by
  by_cases c : |real w| < 1/4
  · exact .inr c
  · left
    have g : 2^(124+23) ≤ (val w).natAbs := by
      refine le_nat.mp (le_trans (le_of_eq ?_) (not_lt.mp c)); push_cast; norm_num
    obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain f g : 2^124 ∣ (val w).natAbs)
    refine root_far (n := m*2^25 + k) ?_
    unfold real; rw [hk]; push_cast; field_simp; ring

theorem far_add (f : finite w) : 1/2^27 ≤ |1 + real w - root| := by
  rcases far_word f 1 with h | h
  · simpa using h
  · have := root_place
    have := (abs_lt.mp h).2
    rw [abs_of_neg (by linarith)]; norm_num at *; linarith

theorem far_one (f : finite w) (l : 1 ≤ real w) : 1/2^27 ≤ |real w - root| := by
  rcases far_word f 0 with h | h
  · simpa using h
  · have := (abs_lt.mp h).2; linarith

theorem below_one (f : finite w) (h0 : 1/2^26 ≤ real w) (h1 : real w < 1) :
    Is (asif_digamma_pos_df ⟨w, 0#32⟩) (digamma (real w)) (34/2^48 * |digamma (real w)|) ∧
      (real w ≤ 1/16 → Is (asif_digamma_pos_df ⟨w, 0#32⟩) (digamma (real w)) (12/2^48 * |digamma (real w)|)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v0 : 0 < val w := by
    have : 0 < real w := lt_of_lt_of_le (by positivity) h0
    unfold real at this
    have := (div_pos_iff_of_pos_right T).mp this
    exact_mod_cast this
  have v1 : val w < 2^149 := by
    unfold real at h1; rw [div_lt_one T] at h1; exact_mod_cast h1
  obtain ⟨arg, up⟩ := small_arg f v0 v1
  have w0 : 0 < real w := lt_of_lt_of_le (by positivity) h0
  have i1 := ge1_low arg (by linarith) (by norm_num at *; omega) (far_add f)
  unfold asif_digamma_pos_df
  dsimp only
  rw [AsIf.MathCore.flt_eq f word_one.1, word_one.2, decide_eq_true v1, Bool.cond_true]
  generalize asif_digamma_ge1_df (asif_df_add_f ⟨w, 0#32⟩ 0x3f800000#32) = R at *
  have i2 := (pair_one.div (E := 706/100/2^48*(1/real w)) (is_word f) (by norm_num) (by positivity) w0 (by norm_num) (by norm_num)
    (by norm_num at *; linarith) (by norm_num at *; linarith) (by
      rw [abs_one, div_eq_mul_one_div _ (real w)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_num)).neg
  generalize asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨w, 0#32⟩ = I at *
  obtain ⟨c1, c2⟩ := two_values
  have m1 := digamma_mono (x := 1) (y := 1 + real w) (by norm_num) (by linarith)
  have m2 := digamma_mono (x := 1 + real w) (y := 2) (by linarith) (by linarith)
  have st : digamma (real w) = digamma (1 + real w) + -(1/real w) := by
    rw [add_comm 1, digamma_add_one (not_pole w0)]; ring
  rw [st]
  obtain ⟨g, hg⟩ : ∃ g, g = 1/real w := ⟨_, rfl⟩
  have g1 : 1 ≤ g := by rw [hg, le_div_iff₀ w0]; linarith
  have g2 : g ≤ 2^26 := by rw [hg, div_le_iff₀ w0]; norm_num at *; linarith
  rw [← hg] at i2 ⊢
  generalize digamma (1 + real w) = p at *
  have ag : |-g| = g := by rw [abs_neg, abs_of_pos (by linarith)]
  have as : |p + -g| = g - p := by rw [abs_of_neg (by linarith)]; ring
  have ap : |p| ≤ 58/100 := by rw [abs_le]; constructor <;> linarith
  have ap0 := abs_nonneg p
  have sum : Is (asif_df_add R ⟨fneg I.hi, fneg I.lo⟩) (p + -g)
      (23/2^48 * |p| + 706/100/2^48*g + 101/100/2^48*(2*(g - p) + (|p| + g))) :=
    i1.add i2 (by norm_num [-abs_nonneg] at *; linarith) (by rw [ag]; norm_num at *; linarith) (by rw [as, ag]; linarith)
      (by rw [ag]; norm_num at *; linarith) (by rw [as, ag])
  refine ⟨sum.mono ?_, fun le => sum.mono ?_⟩
  · rw [as]
    rcases abs_cases p with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num at * <;> linarith
  · have g3 : 16 ≤ g := by rw [hg, le_div_iff₀ w0]; linarith
    rw [as]
    rcases abs_cases p with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num at * <;> linarith

/-! ### From 1 on -/

theorem word_arg (f : finite w) : Arg (real w) ⟨w, 0#32⟩ := by
  obtain ⟨o, d⟩ := ok_word f
  exact ⟨o, d, fun _ => ⟨0, show val (0#32 : W) = 0*2^64 by decide +kernel⟩⟩

theorem from_one (f : finite w) (h0 : 1 ≤ real w) (h1 : val w < 2^48*2^149) :
    Is (asif_digamma_pos_df ⟨w, 0#32⟩) (digamma (real w)) (26/2^48 * |digamma (real w)|) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v1 : ¬val w < 2^149 := by
    unfold real at h0; rw [le_div_iff₀ T, one_mul] at h0; exact not_lt.mpr (by exact_mod_cast h0)
  unfold asif_digamma_pos_df
  dsimp only
  rw [AsIf.MathCore.flt_eq f word_one.1, word_one.2, decide_eq_false v1, Bool.cond_false]
  exact ge1_near (word_arg f) h0 h1 (far_one f h0)

end AsIfReal.Digamma
