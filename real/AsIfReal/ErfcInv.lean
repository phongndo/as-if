import AsIfReal.ErfcInvTail
import AsIfReal.ErfcInvCenter

/-! `erfcinvf` rounds the inverse of `erfc` correctly for every input. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv AsIf.ErfcInv
open Softsign (two_real real_neg dv Ok)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

variable {X : DF} {x : W}

theorem quarter_low {G : ℝ} (h : 1/4 ≤ erfc G) : G ≤ 27293841/2^25 := by
  obtain ⟨-, a⟩ := exact_sides side_factor quarter_exact
  rw [side_eq] at a
  refine (erfc_strictAnti.lt_iff_gt.mp (lt_of_lt_of_le a (le_trans (le_of_eq ?_) h))).le.trans (le_of_eq ?_)
  · change ((8388608:ℕ):ℝ)/2^25 = 1/4; norm_num
  · unfold spotAt quarter; norm_num

/-- The size of the inverse in the center. -/
theorem mid_room {Y G : ℝ} (x0 : 1/2^25 ≤ Y) (x3 : Y ≤ 3/4) (hG : erf G = Y) : 0 < G ∧ G ≤ 27293841/2^25 ∧ 0.86*Y ≤ G ∧
    18/2^48*(√π/2*exp (G^2)*Y) ≤ 1/2^42*Y := by
  have cG : erfc G = 1 - Y := by unfold erfc; rw [hG]
  have Xp : 0 < Y := lt_of_lt_of_le (by positivity) x0
  have G0 : 0 < G := Erf.erf_strictMono.lt_iff_lt.mp (by rw [Erf.erf_zero, hG]; exact Xp)
  have q := quarter_low (G := G) (by rw [cG]; linarith)
  have G1 : G ≤ 17/20 := q.trans (by norm_num)
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have up := erf_le G0.le
  rw [hG] at up
  refine ⟨G0, q, ?_, ?_⟩
  · linarith
  · have ex : exp (G^2) ≤ 3 := by
      have a : exp (G^2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith)
      have := exp_one_lt_d9
      linarith
    calc 18/2^48*(√π/2*exp (G^2)*Y) ≤ 18/2^48*(0.8863*3*Y) := by gcongr
      _ = 18/2^48*0.8863*3*Y := by ring
      _ ≤ _ := by gcongr; norm_num

theorem mid_ends {Y G E : ℝ} (x0 : 1/2^25 ≤ Y) (x3 : Y ≤ 3/4) (E1 : E ≤ 1/2^42*Y) (g0 : 0.86*Y ≤ G) (q : G ≤ 27293841/2^25) :
    cut (847249408-1) < G - E ∧ G + E < cut 1062222923 := by
  have c1 : cut (847249408-1) = ((2*16777215+1 : ℕ) : ℝ)/2^51 := by
    rw [show 847249408-1 = (150-51)*2^23+16777215 by norm_num]
    exact cut_spot (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have c2 : cut 1062222923 = ((2*13646923+1 : ℕ) : ℝ)/2^25 := by
    rw [show 1062222923 = (150-25)*2^23+13646923 by norm_num]
    exact cut_spot (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rw [c1, c2]
  norm_num at x0 E1 q ⊢
  constructor <;> linarith

/-- A midpoint next to the inverse has a value within the tolerance of the walk. -/
theorem mid_tol {Y G s : ℝ} (s0 : 0 ≤ s) (G0 : 0 < G) (G1 : G ≤ 17/20) (Y0 : 0 < Y) (x3 : Y ≤ 3/4) (hG : erf G = Y)
    (E1 : 18/2^48*(√π/2*exp (G^2)*Y) ≤ 1/2^42*Y) (h : |s - G| ≤ 18/2^48*(√π/2*exp (G^2)*Y)) :
    |erfc s - erfc G| ≤ ((20:ℕ):ℝ)/2^48*(((2:ℕ):ℝ)/2 - erfc s) := by
  have cG : erfc G = 1 - Y := by unfold erfc; rw [hG]
  have half : 2/√π*(√π/2) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  have h' := abs_le.mp (h.trans E1)
  have mv := (tail_move s0 (by norm_num at h' ⊢; linarith) G0.le (by linarith) h (E1.trans (by norm_num; linarith))).2
  have e : exp (-G^2)*exp (G^2) = 1 := by rw [← exp_add]; simp
  have mv' : |erfc s - erfc G| ≤ 18.001/2^48*Y := by
    refine mv.trans ?_
    rw [show (1+1/2^20)*(2/√π*exp (-G^2))*(18/2^48*(√π/2*exp (G^2)*Y)) =
      (1+1/2^20)*18/2^48*((2/√π*(√π/2))*(exp (-G^2)*exp (G^2)))*Y by ring, half, e]
    gcongr; norm_num
  have := abs_le.mp mv'
  refine mv'.trans ?_
  rw [cG] at this
  push_cast
  norm_num at this ⊢; linarith

/-- **The walk of the center.** `V` is an unrounded result, and `w` is its word. The checks of the listed midpoints run a
code that gives `w`. -/
theorem mid_walk {Y V G : ℝ} {w : W} (x0 : 1/2^25 ≤ Y) (x3 : Y ≤ 3/4) (hG : erf G = Y) (N : Nearest V w)
    (near : |V - G| ≤ 18/2^48*(√π/2*exp (G^2)*Y))
    {code : ℕ → ℕ → (W → Bool) → Bool} (rn : ∀ s ∈ midStrips, s.runs side code = true)
    (grid : ∀ H : ℕ, H ≤ 149 → (25 ≤ H ∨ (2:ℝ)^23/2^H ≤ 1 - Y) → (H = 149 ∨ (2:ℝ)^23/2^H ≤ Y) →
      ∃ z : ℕ, 1 - Y = z/2^H ∧ ∀ k : W → Bool, code H z k = true → k w = true) : Nearest G w := by
  have cG : erfc G = 1 - Y := by unfold erfc; rw [hG]
  obtain ⟨G0, q, g0, E1⟩ := mid_room x0 x3 hG
  obtain ⟨lo, hi⟩ := mid_ends x0 x3 E1 g0 q
  refine walk_nearest side_factor mid_clear rn mid_cover (by norm_num) N near lo hi (fun s hs n lo hi h => ?_)
    (fun a b h => by rw [side_eq, side_eq]; exact erfc_strictAnti h)
  have kind : s.kind = 2 := Nat.beq_eq.mp (List.all_eq_true.mp mid_kinds s hs)
  have s0 : 0 ≤ spotAt s n := by unfold spotAt; positivity
  have t := mid_tol s0 G0 (q.trans (by norm_num)) (lt_of_lt_of_le (by positivity) x0) x3 hG E1 h
  have tol : |erfc (spotAt s n) - erfc G| ≤ tolR side s.kind s.e (erfc (spotAt s n)) := by rw [kind]; exact t
  rw [side_eq, side_eq]
  refine ⟨tol, ?_⟩
  obtain ⟨L1, L2⟩ := (strip_low side_factor (mid_clear s hs) lo hi (p := 1 - Y) (by rw [side_eq, ← cG]; exact tol)).2 kind.ge
  obtain ⟨-, -, -, -, -, -, -, -, -, H1, -⟩ := place_spec (Strip.clear_spec (mid_clear s hs)).1
  obtain ⟨z, e1, e2⟩ := grid s.H H1 L1 (by
    rcases L2 with ⟨t, -⟩ | t | t
    · exact absurd t (by decide)
    · exact .inl t
    · refine .inr (t.trans (le_of_eq ?_))
      change ((2:ℕ):ℝ)/2 - (1 - Y) = Y
      norm_num)
  exact ⟨z, cG.trans e1, e2⟩

/-- The first part of a pair keeps an upper bound that is a float. -/
theorem hi_le (o : Ok X) (h0 : 0 < dv X) (h : dv X ≤ 3/4) : real X.hi ≤ 3/4 := by
  by_contra c
  have c := not_le.mp c
  obtain ⟨-, w, -⟩ := pos_word o.hi (by linarith)
  obtain ⟨z, e, -⟩ := float_grid w (H := 24) (by norm_num) (.inr (by linarith))
  have z1 : 12582912 < z := by
    have : (12582912:ℝ) < z := by
      rw [e, lt_div_iff₀ (by positivity)] at c
      linarith
    exact_mod_cast this
  have z2 : ((12582912+1 : ℕ) : ℝ) ≤ z := by exact_mod_cast z1
  have b : 3/4+1/2^24 ≤ real X.hi := by
    rw [e, le_div_iff₀ (by positivity)]; push_cast at z2; linarith
  have s := o.small
  rw [abs_of_pos (show 0 < real X.hi by linarith)] at s
  have s := (abs_le.mp s).1
  have d : dv X = real X.hi + real X.lo := rfl
  linarith

/-- The value of a word below the sign bit, and its order. -/
theorem word_real {a : W} (ha : a.toNat < 2^31) : real a = (value F.n a.toNat : ℝ)/2^149 := by
  unfold real
  rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt ha]; push_cast; rfl
theorem word_order {a b : W} (ha : a.toNat < 2^31) (hb : b.toNat < 2^31) : real a ≤ real b ↔ a.toNat ≤ b.toNat := by
  rw [word_real ha, word_real hb, div_le_div_iff_of_pos_right (by positivity), ← value_le]
  exact_mod_cast Iff.rfl
theorem word_finite {a : W} (ha : a.toNat < 0x7f800000) : finite a := by unfold finite; rw [F_sign, F_inf]; omega

theorem one_finite : finite 0x3f800000#32 := word_finite (by decide)
theorem one_eq : real 0x3f800000#32 = 1 := Erf.real_one

/-- `1/4 ≤ x < 1` -/
theorem low_nearest (h0 : 0x3e800000 ≤ x.toNat) (h1 : x.toNat < 0x3f800000) {G : ℝ} (hG : erfc G = real x) :
    Nearest G (fadd (centerAny (asif_df_2sum 0x3f800000#32 (fneg x))).hi (centerAny (asif_df_2sum 0x3f800000#32 (fneg x))).lo) := by
  have fx := word_finite (show x.toNat < 0x7f800000 by omega)
  have lo : 1/4 ≤ real x := by
    have := (word_order (a := 0x3e800000#32) (b := x) (by decide) (by omega)).mpr h0
    rwa [show real 0x3e800000#32 = 1/4 by unfold real; rw [show val 0x3e800000#32 = 2^147 by decide +kernel]; norm_num] at this
  have hi : real x ≤ 1-1/2^24 := by
    have := (word_order (a := x) (b := 0x3f7fffff#32) (by omega) (by decide)).mpr (by change _ ≤ 0x3f7fffff; omega)
    rwa [show real 0x3f7fffff#32 = 1-1/2^24 by
      unfold real; rw [show val 0x3f7fffff#32 = 16777215*2^125 by decide +kernel]; push_cast; norm_num] at this
  have ax : |real x| = real x := abs_of_pos (by linarith)
  obtain ⟨o, d⟩ := two_real one_finite ((fneg_finite _).mpr fx) (by
    rw [real_neg, abs_neg, ax, one_eq, abs_one]; linarith)
  rw [real_neg, one_eq, ← sub_eq_add_neg] at d
  have x0 : 1/2^25 ≤ dv (asif_df_2sum 0x3f800000#32 (fneg x)) := by rw [d]; linarith
  have x3 : dv (asif_df_2sum 0x3f800000#32 (fneg x)) ≤ 3/4 := by rw [d]; linarith
  have eG : erf G = dv (asif_df_2sum 0x3f800000#32 (fneg x)) := by unfold erfc at hG; rw [d]; linarith
  obtain ⟨N, -, -, near, -⟩ := any_code o x0 (hi_le o (lt_of_lt_of_le (by positivity) x0) x3) eG
  refine mid_walk x0 x3 eG N near mid_runs fun H H1 a _ => ?_
  rw [d, sub_sub_cancel] at a ⊢
  obtain ⟨z, e1, e2⟩ := float_grid (a := x) (by omega) H1 (.inr (a.elim (fun a => by
    have : (2:ℝ)^25 ≤ 2^H := pow_le_pow_right₀ (by norm_num) a
    calc (2:ℝ)^23/2^H ≤ 2^23/2^25 := by gcongr
      _ ≤ real x := by linarith) id))
  exact ⟨z, e1, fun k h => midCode_low h (by omega) e2⟩

/-- `1 < x ≤ 7/4` -/
theorem high_nearest (h0 : 0x3f800000 < x.toNat) (h1 : x.toNat ≤ 0x3fe00000) {G : ℝ} (hG : erfc G = 2 - real x) :
    Nearest G (fadd (centerAny (asif_df_2sum x (fneg 0x3f800000#32))).hi (centerAny (asif_df_2sum x (fneg 0x3f800000#32))).lo) := by
  have fx := word_finite (show x.toNat < 0x7f800000 by omega)
  have lo : 1+1/2^23 ≤ real x := by
    have := (word_order (a := 0x3f800001#32) (b := x) (by decide) (by omega)).mpr (by change 0x3f800001 ≤ _; omega)
    rwa [show real 0x3f800001#32 = 1+1/2^23 by
      unfold real; rw [show val 0x3f800001#32 = 8388609*2^126 by decide +kernel]; push_cast; norm_num] at this
  have hi : real x ≤ 7/4 := by
    have := (word_order (a := x) (b := 0x3fe00000#32) (by omega) (by decide)).mpr h1
    rwa [show real 0x3fe00000#32 = 7/4 by
      unfold real; rw [show val 0x3fe00000#32 = 7*2^147 by decide +kernel]; push_cast; norm_num] at this
  have ax : |real x| = real x := abs_of_pos (by linarith)
  obtain ⟨o, d⟩ := two_real fx ((fneg_finite _).mpr one_finite) (by
    rw [real_neg, abs_neg, ax, one_eq, abs_one]; linarith)
  rw [real_neg, one_eq, ← sub_eq_add_neg] at d
  have x0 : 1/2^25 ≤ dv (asif_df_2sum x (fneg 0x3f800000#32)) := by rw [d]; linarith
  have x3 : dv (asif_df_2sum x (fneg 0x3f800000#32)) ≤ 3/4 := by rw [d]; linarith
  have eG : erf G = dv (asif_df_2sum x (fneg 0x3f800000#32)) := by unfold erfc at hG; rw [d]; linarith
  obtain ⟨N, -, -, near, -⟩ := any_code o x0 (hi_le o (lt_of_lt_of_le (by positivity) x0) x3) eG
  refine mid_walk x0 x3 eG N near mid_runs fun H H1 a _ => ?_
  rw [d] at a ⊢
  obtain ⟨z, e1, e2⟩ := float_grid (a := x) (by omega) H1 (.inr (a.elim (fun a => by
    have : (2:ℝ)^25 ≤ 2^H := pow_le_pow_right₀ (by norm_num) a
    calc (2:ℝ)^23/2^H ≤ 2^23/2^25 := by gcongr
      _ ≤ real x := by linarith) fun a => by linarith))
  have P : (0:ℝ) < 2^H := by positivity
  have zl : z ≤ 2^(H+1) := by
    have : (z:ℝ) ≤ ((2^(H+1) : ℕ) : ℝ) := by
      rw [e1, div_le_iff₀ P] at hi
      push_cast; rw [pow_succ]; linarith
    exact_mod_cast this
  refine ⟨2^(H+1)-z, ?_, fun k h => midCode_high h (by omega) (by rw [e2, Nat.sub_sub_self zl])⟩
  rw [Nat.cast_sub zl, e1, eq_div_iff P.ne']
  push_cast; rw [pow_succ]; field_simp; ring

/-- `7/4 < x < 2` -/
theorem two_sub (h0 : 0x3fe00000 < x.toNat) (h1 : x.toNat < 0x40000000) : real (fsub 0x40000000#32 x) = 2 - real x ∧
    0 < (fsub 0x40000000#32 x).toNat ∧ (fsub 0x40000000#32 x).toNat ≤ 0x3e800000 ∧
      ∃ z : ℕ, val (fsub 0x40000000#32 x) = ((z*2^126 : ℕ) : ℤ) := by
  have fx := word_finite (show x.toNat < 0x7f800000 by omega)
  have f2 := word_finite (show (0x40000000#32 : W).toNat < 0x7f800000 by decide)
  have r2 : real 0x40000000#32 = 2 := by unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  have lo : 7/4 ≤ real x := by
    have := (word_order (a := 0x3fe00000#32) (b := x) (by decide) (by omega)).mpr (by change 0x3fe00000 ≤ _; omega)
    rwa [show real 0x3fe00000#32 = 7/4 by
      unfold real; rw [show val 0x3fe00000#32 = 7*2^147 by decide +kernel]; push_cast; norm_num] at this
  have hi : real x < 2 := by
    rw [← r2, ← not_le, word_order (by decide) (by omega)]; change ¬ 0x40000000 ≤ _; omega
  obtain ⟨z, e1, e2⟩ := float_grid (a := x) (H := 23) (by omega) (by norm_num) (.inr (by linarith))
  have z1 : z < 2^24 := by
    have : (z:ℝ) < ((2^24 : ℕ) : ℝ) := by
      rw [e1, div_lt_iff₀ (by positivity)] at hi
      push_cast; linarith
    exact_mod_cast this
  have ex : val 0x40000000#32 - val x = ((2^24-z : ℕ) : ℤ)*2^126 := by
    rw [e2, show val 0x40000000#32 = 2^150 by decide +kernel, Nat.cast_sub z1.le]; push_cast; ring
  obtain ⟨f, v⟩ := Alg.fsub_exact f2 fx (fits_of (2^24-z) 126 (by rw [ex, Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by omega) (by norm_num))
  have r : real (fsub 0x40000000#32 x) = 2 - real x := by
    unfold real
    rw [v, Int.cast_sub, sub_div]; exact congrArg (· - (val x : ℝ)/2^149) r2
  obtain ⟨p1, p2, -⟩ := pos_word f (by rw [r]; linarith)
  refine ⟨r, p1, ?_, 2^24-z, by rw [v, ex]; push_cast; rfl⟩
  have q : real 0x3e800000#32 = 1/4 := by unfold real; rw [show val 0x3e800000#32 = 2^147 by decide +kernel]; norm_num
  exact (word_order (a := fsub 0x40000000#32 x) (b := 0x3e800000#32) (by omega) (by decide)).mp (by rw [r, q]; linarith)

end ErfInv

open ErfInv AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv AsIf.ErfcInv

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- **Every input between 0 and 2.** The result for 1 is the zero. -/
theorem erfcinvf_correct {x : BitVec 32} (fx : finite x) (x0 : 0 < real x) (x2 : real x < 2) :
    (real x = 1 ∧ as_if_erfcinvf_cr x = 0#32) ∨ Rounds (erfcInv (real x)) (as_if_erfcinvf_cr x) := by
  obtain ⟨w0, w1, wv⟩ := pos_word fx x0
  have top : x.toNat < 0x40000000 := by
    have r2 : real 0x40000000#32 = 2 := by unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
    rw [← r2, ← not_le, word_order (by decide) (by omega)] at x2
    change ¬ 0x40000000 ≤ _ at x2; omega
  have inv := erfc_erfcInv x0 x2
  have order1 (h : x.toNat < 0x3f800000) : real x < 1 := by
    rw [← one_eq, ← not_le, word_order (by decide) (by omega)]; change ¬ 0x3f800000 ≤ _; omega
  have order2 (h : 0x3f800000 < x.toNat) : 1 < real x := by
    rw [← one_eq, ← not_le, word_order (by omega) (by decide)]; change ¬ _ ≤ 0x3f800000; omega
  have zero : erfc 0 = 1 := by unfold erfc; rw [Erf.erf_zero, _root_.sub_zero]
  have pos (h : real x < 1) : 0 < erfcInv (real x) :=
    erfc_strictAnti.lt_iff_gt.mp (by rw [inv, zero]; exact h)
  by_cases tab : x ∈ hard
  · obtain ⟨r, hr, ok⟩ := table_hit tab
    simp only [rowOk, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, Nat.beq_eq] at ok
    obtain ⟨⟨a, b⟩, c⟩ := ok
    have ex : r.2.exact side r.1 = true := List.all_eq_true.mp rows_exact r hr
    obtain ⟨-, -, -, -, -, -, -, -, -, H1, -⟩ := place_spec (Strip.exact_spec ex).1
    have v : real x = r.1/2^r.2.H := by
      unfold real
      rw [b, show (2:ℝ)^149 = 2^r.2.H*2^(149-r.2.H) by rw [← pow_add]; congr 1; omega]
      push_cast; field_simp
    refine .inr (.inl ⟨pos (order1 (by omega)), ?_⟩)
    exact exact_nearest side_factor ex (fun a b h => by rw [side_eq, side_eq]; exact erfc_strictAnti h) (by rw [side_eq, inv, v]) c
  by_cases one : x.toNat = 0x3f800000
  · have e : x = 0x3f800000#32 := BitVec.eq_of_toNat_eq one
    exact .inl ⟨by rw [e]; exact one_eq, by rw [e]; decide +kernel⟩
  right
  rw [table_miss tab (by omega) top one]
  rcases Nat.lt_or_gt_of_ne one with c | c
  · left
    refine ⟨pos (order1 c), ?_⟩
    rw [show cSign x = 0#32 by unfold cSign; rw [AsIf.Atan.ult_f (by change _ ≤ 0x3f800000; omega)]; rfl, BitVec.zero_or]
    unfold cMain
    rw [AsIf.Atan.ule_t (b := 0x3fe00000#32) (by change _ ≤ 0x3fe00000; omega), Bool.and_true,
      AsIf.Atan.ult_t (b := 0x3f800000#32) (by exact c)]
    rcases Nat.lt_or_ge x.toNat 0x3e800000 with d | d
    · rw [AsIf.Atan.ule_f (by exact d)]
      exact tail_nearest w0 d.le (fun w hw e => tab (e ▸ hw)) inv
    · rw [AsIf.Atan.ule_t (by exact d)]
      exact low_nearest d c inv
  · have r1 := order2 c
    have inv' : erfc (-erfcInv (real x)) = 2 - real x := by rw [Erf.erfc_neg, inv]
    have neg : 0 < -erfcInv (real x) := erfc_strictAnti.lt_iff_gt.mp (by rw [inv', zero]; linarith)
    suffices n : Nearest (-erfcInv (real x)) (cMain x) by
      have r := rounds_flip neg n true
      rw [neg_neg] at r
      rwa [show cSign x = AsIf.Sincos.signWord true by unfold cSign; rw [AsIf.Atan.ult_t (by exact c)]; rfl,
        AsIf.Sincos.or_sign (by have := n.1; omega)]
    unfold cMain
    rw [AsIf.Atan.ule_t (a := 0x3e800000#32) (by change 0x3e800000 ≤ _; omega), Bool.true_and,
      AsIf.Atan.ult_f (b := 0x3f800000#32) (by exact c.le)]
    rcases Nat.lt_or_ge 0x3fe00000 x.toNat with d | d
    · rw [AsIf.Atan.ule_f (by exact d)]
      obtain ⟨q, p1, p2, z, hz⟩ := two_sub d top
      refine tail_nearest p1 p2 (fun w hw e => ?_) (inv'.trans q.symm)
      have all : (hard.all fun w => decide (val w % 2^126 ≠ 0)) = true := by decide +kernel
      have := of_decide_eq_true (List.all_eq_true.mp all w hw)
      rw [e, hz] at this
      exact this (by push_cast; exact Int.mul_emod_left _ _)
    · rw [AsIf.Atan.ule_t (by exact d)]
      exact high_nearest c d inv'

/-- **The remaining inputs.** The zeros give the positive infinity and 2 gives the negative one. Everything else, that is
negative numbers, numbers above 2, infinities and NaNs, gives the default NaN. -/
theorem erfcinvf_special : as_if_erfcinvf_cr 0x00000000#32 = 0x7f800000#32 ∧ as_if_erfcinvf_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_erfcinvf_cr 0x40000000#32 = 0xff800000#32 ∧
    ∀ x : BitVec 32, 0x40000000 < x.toNat → x ≠ 0x80000000#32 → as_if_erfcinvf_cr x = 0x7fc00000#32 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x h n => ?_⟩
  have c : ((x &&& 0x7fffffff#32) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have : x.toNat % 2^31 = 0 := (AsIf.Atan.mag_toNat x).symm.trans (congrArg BitVec.toNat e)
    exact n (BitVec.eq_of_toNat_eq (by change _ = 2^31; have := x.isLt; omega))
  rw [cShape, c, AsIf.Atan.ult_t (by exact h)]
  rfl

/-- The condition of the last case says that `x` is not a zero and not in the domain. -/
theorem erfcinvf_domain {x : BitVec 32} (h : ¬ (finite x ∧ 0 ≤ real x ∧ real x ≤ 2)) : 0x40000000 < x.toNat := by
  by_contra c
  have c := not_lt.mp c
  refine h ⟨word_finite (by omega), by rw [word_real (by omega)]; positivity, ?_⟩
  have r2 : real 0x40000000#32 = 2 := by unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  rw [← r2, word_order (by omega) (by decide)]; exact c

end AsIfReal
