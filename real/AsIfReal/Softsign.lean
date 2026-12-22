import AsIfReal.Nearest
import AsIf.MathCore.AlgTools
import AsIf.MathCore.SoftsignPoints
import AsIf.MathCore.SoftsignSweep

/-!
Softsign, `x/(1+|x|)`, on real numbers. The first part bounds the errors of the operations on
pairs of words. The other algebraic functions use it too.
-/

namespace AsIfReal.Softsign
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! Single operations. The relative constant `Real32.u` is slightly more than `2^-24`. -/

theorem real_rv (w : W) : real w = (Real32.rv w : ℝ) := by
  unfold real Real32.rv; push_cast; rfl

theorem real_neg (w : W) : real (fneg w) = -real w := by
  unfold real; rw [show val (fneg w) = -val w from neg_val w]; push_cast; ring

/-- The bound of `Real32.Close` for a result that is not bounded otherwise. -/
theorem close_abs {t v : ℚ} (h : Real32.Close t v |t|) :
    |(v:ℝ) - t| ≤ 8388609/2^47 * |(t:ℝ)| + 1/2^149 := by
  obtain ⟨h1, h2⟩ := h
  unfold Real32.u Real32.tiny at h1 h2
  have h1 : ((t - v : ℚ) : ℝ) ≤ ((8388609/140737488355328 * |t| + 1/2^149 : ℚ) : ℝ) := by
    exact_mod_cast h1
  have h2 : ((v - t : ℚ) : ℝ) ≤ ((8388609/140737488355328 * |t| + 1/2^149 : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

variable {a b c : W}

theorem abs_int (x : ℤ) : |(x:ℝ)| = (x.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem mul_real (ha : finite a) (hb : finite b) (h : |real a * real b| ≤ 2^100) :
    finite (fmul a b) ∧
      |real (fmul a b) - real a * real b| ≤ 8388609/2^47 * |real a * real b| + 1/2^149 := by
  rw [real_rv, real_rv] at h ⊢
  have h : |Real32.rv a * Real32.rv b| ≤ 2^100 := by exact_mod_cast h
  obtain ⟨f, c⟩ := Real32.mul_close ha hb h (neg_abs_le _) (le_abs_self _)
  refine ⟨f, ?_⟩
  have := close_abs c
  rw [real_rv]
  push_cast at this
  exact this

theorem fma_real (ha : finite a) (hb : finite b) (hc : finite c)
    (h : |real a * real b + real c| ≤ 2^127) : finite (fmaf a b c) ∧
      |real (fmaf a b c) - (real a * real b + real c)| ≤
        8388609/2^47 * |real a * real b + real c| + 1/2^149 := by
  have unit : ((Product.scale F : ℤ) : ℚ) = 2^149 := by decide +kernel
  have unitR : ((Product.scale F : ℤ) : ℝ) = 2^149 := by exact_mod_cast unit
  have eq : (((val a * val b + val c * (Product.scale F : ℤ) : ℤ) : ℚ))/2^298 =
      Real32.rv a * Real32.rv b + Real32.rv c := by
    unfold Real32.rv
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, unit]
    field_simp
  have eqR : (((val a * val b + val c * (Product.scale F : ℤ) : ℤ) : ℝ)) =
      (real a * real b + real c)*2^298 := by
    unfold real
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, unitR]
    field_simp
  obtain ⟨f, r⟩ := fused_close ha hb hc (by
    have := congrArg abs eqR
    rw [abs_int, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^298)] at this
    have : ((val a * val b + val c * (Product.scale F : ℤ)).natAbs : ℝ) ≤ 2^425 := by
      rw [this]
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
      rw [← pow_add]
    exact_mod_cast this)
  refine ⟨f, ?_⟩
  have := close_abs (Real32.rounded_close r (neg_abs_le _) (le_abs_self _))
  rw [eq] at this
  rw [real_rv a, real_rv b, real_rv c]
  unfold real
  push_cast at this
  exact this

/-- Sums have no absolute error. -/
theorem add_real (ha : finite a) (hb : finite b) (h : |real a + real b| ≤ 2^127) :
    finite (fadd a b) ∧
      |real (fadd a b) - (real a + real b)| ≤ 1/2^24 * |real (fadd a b)| := by
  have sum : real a + real b = ((val a + val b : ℤ) : ℝ)/2^149 := by
    unfold real; push_cast; ring
  have fin : finite (fadd a b) := by
    refine fadd_finite ha hb ?_
    rw [sum, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity),
      ← pow_add] at h
    rw [abs_int] at h
    exact_mod_cast h
  refine ⟨fin, ?_⟩
  have e := rn_error (fadd_rn ha hb fin)
  have e : (2^24 * (val a + val b - val (fadd a b)).natAbs : ℝ) ≤ (val (fadd a b)).natAbs := by
    exact_mod_cast e
  rw [← abs_int, ← abs_int] at e
  rw [sum, abs_sub_comm]
  unfold real
  rw [← sub_div, abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  push_cast at e ⊢
  rw [div_le_iff₀ (by positivity)]
  have p : (0:ℝ) < 2^149 := by positivity
  field_simp
  linarith

theorem div_real (ha : finite a) (hb : finite b) (nb : real b ≠ 0)
    (h : |real a| ≤ |real b| * 2^100) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ |real b| * (1/2^24 * |real (fdiv a b)| + 1/2^150) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have nb : val b ≠ 0 := fun z => nb (by unfold real; rw [z]; simp)
  have small : (val a).natAbs ≤ (val b).natAbs * 2^100 := by
    unfold real at h
    rw [abs_div, abs_div, abs_of_pos p, div_mul_eq_mul_div, div_le_div_iff_of_pos_right p] at h
    rw [abs_int, abs_int] at h
    exact_mod_cast h
  obtain ⟨fin, e⟩ := fdiv_near ha hb nb small
  refine ⟨fin, ?_⟩
  generalize fdiv a b = q at *
  have e : (2^24 * (val b * val q - val a * ((2^149 : ℕ) : ℤ)).natAbs : ℝ) ≤
      (val b).natAbs * ((val q).natAbs + 2^23) := by exact_mod_cast e
  rw [← abs_int, ← abs_int, ← abs_int, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat] at e
  have split : real b * real q - real a = ((val b : ℝ) * val q - val a * 2^149)/2^149/2^149 := by
    unfold real; field_simp
  rw [split]
  unfold real
  rw [abs_div, abs_div, abs_div, abs_div, abs_of_pos p, div_le_iff₀ p, div_le_iff₀ p]
  calc |(val b : ℝ) * val q - val a * 2^149|
      ≤ |(val b : ℝ)| * (|(val q : ℝ)| + 2^23)/2^24 := by
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = _ := by field_simp

/-! Pairs of words. -/

noncomputable def dv (r : DF) : ℝ := real r.hi + real r.lo

/-- A pair whose low part is at most half a unit of its high part. -/
structure Ok (r : DF) : Prop where
  hi : finite r.hi
  lo : finite r.lo
  small : |real r.lo| ≤ 1/2^24 * |real r.hi|

theorem natAbs_real {x y : ℤ} (h : 2^24 * x.natAbs ≤ y.natAbs) :
    |(x:ℝ)/2^149| ≤ 1/2^24 * |(y:ℝ)/2^149| := by
  have h : (2^24 * x.natAbs : ℝ) ≤ y.natAbs := by exact_mod_cast h
  rw [← abs_int, ← abs_int] at h
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
  field_simp
  linarith

theorem ok_of_pair {x : ℤ} {r : DF} (p : Pair x r) : Ok r ∧ dv r = (x:ℝ)/2^149 := by
  refine ⟨⟨p.hi, p.lo, natAbs_real p.small⟩, ?_⟩
  unfold dv real
  rw [← p.sum]; push_cast; ring

theorem real_le_iff {a b : W} : |real a| ≤ |real b| ↔ (val a).natAbs ≤ (val b).natAbs := by
  unfold real
  have p : (0:ℝ) < 2^149 := by positivity
  rw [abs_div, abs_div, abs_of_pos p, div_le_div_iff_of_pos_right p]
  rw [abs_int, abs_int]
  exact Nat.cast_le

/-- `FastTwoSum` in the right order. -/
theorem fast_pair (ha : finite a) (hb : finite b) (h : |real a + real b| ≤ 2^100)
    (order : |real b| ≤ |real a|) : Pair (val a + val b) (asif_df_fast2sum a b) :=
  pair_fast ha hb (add_real ha hb (h.trans (by norm_num))).1 (.inl (real_le_iff.mp order))

theorem fast_real (ha : finite a) (hb : finite b) (h : |real a + real b| ≤ 2^100)
    (order : |real b| ≤ |real a|) :
    Ok (asif_df_fast2sum a b) ∧ dv (asif_df_fast2sum a b) = real a + real b := by
  have := ok_of_pair (fast_pair ha hb h order)
  refine ⟨this.1, this.2.trans ?_⟩
  unfold real; push_cast; ring

theorem two_pair (ha : finite a) (hb : finite b) (h : |real a| + |real b| ≤ 2^126) :
    Pair (val a + val b) (asif_df_2sum a b) := by
  have s := add_real ha hb (by
    have := abs_add_le (real a) (real b)
    norm_num at h ⊢; linarith)
  have t := add_real s.1 (finite_neg ha) (by
    change |real (fadd a b) + real (fneg a)| ≤ _
    rw [real_neg]
    have e := s.2
    rw [abs_le] at e ⊢
    cases abs_cases (real a) <;> cases abs_cases (real b) <;>
      cases abs_cases (real (fadd a b)) <;> constructor <;> norm_num at h e ⊢ <;> linarith)
  exact pair_2sum ha hb s.1 t.1

theorem two_real (ha : finite a) (hb : finite b) (h : |real a| + |real b| ≤ 2^126) :
    Ok (asif_df_2sum a b) ∧ dv (asif_df_2sum a b) = real a + real b := by
  have := ok_of_pair (two_pair ha hb h)
  refine ⟨this.1, this.2.trans ?_⟩
  unfold real; push_cast; ring

/-- Evaluate the numerals, then linear arithmetic. -/
macro "crunch" : tactic => `(tactic| (norm_num [-abs_mul, -abs_nonneg] at *; linarith))

theorem abs_near {x y d : ℝ} (h : |x - y| ≤ d) : |x| ≤ |y| + d := by
  have := abs_add_le y (x - y)
  rw [show y + (x-y) = x by ring] at this
  linarith

/-- `FastTwoSum` in any order. -/
theorem fast_crude (ha : finite a) (hb : finite b) (h : |real a| + |real b| ≤ 2^98) :
    finite (asif_df_fast2sum a b).hi ∧ finite (asif_df_fast2sum a b).lo ∧
    |dv (asif_df_fast2sum a b) - (real a + real b)| ≤ 1/2^23 * |real b| + 1/2^45 * |real a| ∧
    |real (asif_df_fast2sum a b).hi| ≤ (1 + 1/2^23) * (|real a| + |real b|) ∧
    |real (asif_df_fast2sum a b).lo| ≤
      1/2^23 * |real a + real b| + 1/2^23 * |real b| + 1/2^45 * |real a| := by
  have big : (2:ℝ)^98 ≤ 2^100 / 4 := by norm_num
  have t := abs_add_le (real a) (real b)
  have ab0 := abs_nonneg (real a + real b)
  have a0 := abs_nonneg (real a)
  have b0 := abs_nonneg (real b)
  obtain ⟨fs, es⟩ := add_real ha hb (by linarith)
  have S := abs_near es
  have e1 : |real (fadd a b) - (real a + real b)| ≤ 1/2^23 * |real a + real b| := by
    norm_num [-abs_mul, -abs_nonneg] at S es ⊢; linarith [abs_nonneg (real a + real b)]
  have z1 : |real (fadd a b) - real a| ≤ |real b| + 1/2^23 * |real a + real b| := by
    have := abs_add_le (real b) (real (fadd a b) - (real a + real b))
    rw [show real b + (real (fadd a b) - (real a + real b)) = real (fadd a b) - real a by ring] at this
    linarith
  obtain ⟨fz, ez⟩ := add_real fs (finite_neg ha) (by
    change |_ + real (fneg a)| ≤ _
    rw [real_neg, ← sub_eq_add_neg]; norm_num [-abs_mul, -abs_nonneg] at z1 h t ⊢; linarith)
  change finite (fsub (fadd a b) a) at fz
  change |real (fsub (fadd a b) a) - (_ + real (fneg a))| ≤ 1/2^24 * |real (fsub (fadd a b) a)| at ez
  rw [real_neg, ← sub_eq_add_neg] at ez
  have Z := abs_near ez
  have e2 : |real (fsub (fadd a b) a) - (real (fadd a b) - real a)| ≤
      (1/2^24 + 1/2^45) * (|real b| + 1/2^23 * |real a + real b|) := by
    norm_num [-abs_mul, -abs_nonneg] at Z ez z1 ⊢; linarith
  have w1 : |real b - real (fsub (fadd a b) a)| ≤ 1/2^23 * |real a + real b| +
      (1/2^24 + 1/2^45) * (|real b| + 1/2^23 * |real a + real b|) := by
    have := abs_add_le (-(real (fadd a b) - (real a + real b)))
      (-(real (fsub (fadd a b) a) - (real (fadd a b) - real a)))
    rw [abs_neg, abs_neg, show -(real (fadd a b) - (real a + real b)) +
      -(real (fsub (fadd a b) a) - (real (fadd a b) - real a)) =
        real b - real (fsub (fadd a b) a) by ring] at this
    linarith
  obtain ⟨fe, ee⟩ := add_real hb (finite_neg fz) (by
    change |_ + real (fneg _)| ≤ _
    rw [real_neg, ← sub_eq_add_neg]; norm_num [-abs_mul, -abs_nonneg] at w1 h t ⊢; linarith)
  change finite (fsub b (fsub (fadd a b) a)) at fe
  change |real (fsub b (fsub (fadd a b) a)) - (_ + real (fneg _))| ≤
    1/2^24 * |real (fsub b (fsub (fadd a b) a))| at ee
  rw [real_neg, ← sub_eq_add_neg] at ee
  have E := abs_near ee
  refine ⟨fs, fe, ?_, ?_, ?_⟩
  · change |real (fadd a b) + real (fsub b (fsub (fadd a b) a)) - (real a + real b)| ≤ _
    have := abs_add_le (real (fsub b (fsub (fadd a b) a)) - (real b - real (fsub (fadd a b) a)))
      (-(real (fsub (fadd a b) a) - (real (fadd a b) - real a)))
    rw [abs_neg, show real (fsub b (fsub (fadd a b) a)) - (real b - real (fsub (fadd a b) a)) +
      -(real (fsub (fadd a b) a) - (real (fadd a b) - real a)) =
        real (fadd a b) + real (fsub b (fsub (fadd a b) a)) - (real a + real b) by ring] at this
    norm_num [-abs_mul, -abs_nonneg] at this E ee e2 w1 t ⊢; linarith
  · change |real (fadd a b)| ≤ _
    norm_num [-abs_mul, -abs_nonneg] at S es t ⊢; linarith
  · change |real (fsub b (fsub (fadd a b) a))| ≤ _
    norm_num [-abs_mul, -abs_nonneg] at E ee w1 t ⊢; linarith

/-- The high and low parts of an exact product. Only an underflow leaves an error. -/
theorem prod_real (ha : finite a) (hb : finite b) (h : |real a * real b| ≤ 2^99) :
    finite (asif_df_2prod a b).hi ∧ finite (asif_df_2prod a b).lo ∧
    |dv (asif_df_2prod a b) - real a * real b| ≤ 1/2^150 ∧
    |real (asif_df_2prod a b).hi - real a * real b| ≤
      8388609/2^47 * |real a * real b| + 1/2^149 ∧
    |real (asif_df_2prod a b).lo| ≤ 8388609/2^47 * |real a * real b| + 1/2^148 := by
  obtain ⟨fp, ep⟩ := mul_real ha hb (h.trans (by norm_num))
  have r := product_result ha hb fp
  have c := r.closest
  change 2*(val a * val b - ((2^149 : ℕ) : ℤ) * (val (fmul a b) + val (prodError a b))).natAbs ≤
    2^149 at c
  have c : (2 * (val a * val b - ((2^149 : ℕ) : ℤ) *
      (val (fmul a b) + val (prodError a b))).natAbs : ℝ) ≤ 2^149 := by exact_mod_cast c
  rw [← abs_int, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat, Int.cast_add] at c
  have p : (0:ℝ) < 2^149 := by positivity
  have sum : |real (fmul a b) + real (prodError a b) - real a * real b| ≤ 1/2^150 := by
    have e : real (fmul a b) + real (prodError a b) - real a * real b = -(((val a : ℝ) * val b -
        2^149 * (val (fmul a b) + val (prodError a b)))/2^149/2^149) := by
      unfold real; field_simp; ring
    rw [e, abs_neg, abs_div, abs_div, abs_of_pos p, div_le_iff₀ p, div_le_iff₀ p]
    refine le_trans ((le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr c) (le_of_eq ?_)
    norm_num
  refine ⟨fp, r.low, sum, ep, ?_⟩
  change |real (prodError a b)| ≤ _
  have := abs_add_le (real (fmul a b) + real (prodError a b) - real a * real b)
    (-(real (fmul a b) - real a * real b))
  rw [abs_neg, show real (fmul a b) + real (prodError a b) - real a * real b +
    -(real (fmul a b) - real a * real b) = real (prodError a b) by ring] at this
  norm_num [-abs_mul, -abs_nonneg] at this sum ep ⊢; linarith

/-- A small number times one operand of a product. -/
theorem mul_small {x y z c : ℝ} (h : |x| ≤ c * |y|) : |x * z| ≤ c * |y * z| := by
  rw [abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg z)

variable {q : W} {r s : DF}

/-- The two parts of `asif_df_mul_f` before the last operation. -/
theorem mulf_parts (hr : Ok r) (hq : finite q) (h : |real r.hi * real q| ≤ 2^90) :
    let p := asif_df_2prod r.hi q
    let l := fmaf r.lo q p.lo
    finite p.hi ∧ finite l ∧
    |real p.hi - real r.hi * real q| ≤ 8388609/2^47 * |real r.hi * real q| + 1/2^149 ∧
    |real l| ≤ 1/2^22 * |real r.hi * real q| + 1/2^147 ∧
    |real p.hi + real l - dv r * real q| ≤ (2/2^48 + 1/2^69) * |real r.hi * real q| + 1/2^147 := by
  intro p l
  have T0 := abs_nonneg (real r.hi * real q)
  obtain ⟨fp, fe, sum, ph, pl⟩ := prod_real hr.hi hq (h.trans (by norm_num))
  have cross := mul_small (z := real q) hr.small
  have L := abs_add_le (real r.lo * real q) (real (asif_df_2prod r.hi q).lo)
  obtain ⟨fl, el⟩ := fma_real hr.lo hq fe (by norm_num [-abs_mul, -abs_nonneg] at h pl L cross ⊢; linarith)
  have ll := abs_near el
  refine ⟨fp, fl, ph, ?_, ?_⟩
  · change |real (fmaf r.lo q (asif_df_2prod r.hi q).lo)| ≤ _
    norm_num [-abs_mul, -abs_nonneg] at ll pl L cross ⊢; linarith
  · change |real (asif_df_2prod r.hi q).hi + real (fmaf r.lo q (asif_df_2prod r.hi q).lo) - _| ≤ _
    have t := abs_add_le (dv (asif_df_2prod r.hi q) - real r.hi * real q)
      (real (fmaf r.lo q (asif_df_2prod r.hi q).lo) -
        (real r.lo * real q + real (asif_df_2prod r.hi q).lo))
    rw [show dv (asif_df_2prod r.hi q) - real r.hi * real q +
      (real (fmaf r.lo q (asif_df_2prod r.hi q).lo) -
        (real r.lo * real q + real (asif_df_2prod r.hi q).lo)) = real (asif_df_2prod r.hi q).hi +
          real (fmaf r.lo q (asif_df_2prod r.hi q).lo) - dv r * real q by unfold dv; ring] at t
    norm_num [-abs_mul, -abs_nonneg] at t sum el pl L cross ⊢; linarith

/-- `asif_df_mul_f` when the product is not tiny. -/
theorem mulf_real (hr : Ok r) (hq : finite q) (h : |real r.hi * real q| ≤ 2^90)
    (low : 1/2^60 ≤ |real r.hi * real q|) :
    (∃ x, Pair x (asif_df_mul_f r q)) ∧
    |real (asif_df_mul_f r q).hi - real r.hi * real q| ≤ 1/2^21 * |real r.hi * real q| ∧
    |dv (asif_df_mul_f r q) - dv r * real q| ≤ (2/2^48 + 1/2^68) * |real r.hi * real q| := by
  obtain ⟨fp, fl, ph, ll, e⟩ := mulf_parts hr hq h
  change let v := asif_df_fast2sum (asif_df_2prod r.hi q).hi (fmaf r.lo q (asif_df_2prod r.hi q).lo)
    (∃ x, Pair x v) ∧ |real v.hi - _| ≤ _ ∧ |dv v - _| ≤ _
  intro v
  have back := abs_near (x := real r.hi * real q) (y := real (asif_df_2prod r.hi q).hi)
    (le_of_eq_of_le (abs_sub_comm _ _) ph)
  have near := abs_near ph
  have tri := abs_add_le (real (asif_df_2prod r.hi q).hi)
    (real (fmaf r.lo q (asif_df_2prod r.hi q).lo))
  have small : |real (asif_df_2prod r.hi q).hi + real (fmaf r.lo q (asif_df_2prod r.hi q).lo)| ≤
      2^100 := by crunch
  have order : |real (fmaf r.lo q (asif_df_2prod r.hi q).lo)| ≤ |real (asif_df_2prod r.hi q).hi| := by
    crunch
  have pair := fast_pair fp fl small order
  obtain ⟨ok, sum⟩ := fast_real fp fl small order
  refine ⟨⟨_, pair⟩, ?_, ?_⟩
  · have hi := (add_real fp fl (small.trans (by norm_num)))
    have n := abs_near hi.2
    have t := abs_add_le (real v.hi - (real (asif_df_2prod r.hi q).hi +
      real (fmaf r.lo q (asif_df_2prod r.hi q).lo))) (real (fmaf r.lo q (asif_df_2prod r.hi q).lo) +
        (real (asif_df_2prod r.hi q).hi - real r.hi * real q))
    have t2 := abs_add_le (real (fmaf r.lo q (asif_df_2prod r.hi q).lo))
      (real (asif_df_2prod r.hi q).hi - real r.hi * real q)
    rw [show real v.hi - (real (asif_df_2prod r.hi q).hi +
      real (fmaf r.lo q (asif_df_2prod r.hi q).lo)) + (real (fmaf r.lo q (asif_df_2prod r.hi q).lo) +
        (real (asif_df_2prod r.hi q).hi - real r.hi * real q)) =
          real v.hi - real r.hi * real q by ring] at t
    have hi := hi.2
    change |real v.hi - _| ≤ 1/2^24 * |real v.hi| at hi
    change |real v.hi| ≤ _ + 1/2^24 * |real v.hi| at n
    clear back order small e
    crunch
  · rw [show dv v = _ from sum]
    crunch

/-- `asif_df_mul_f` in general. -/
theorem mulf_crude (hr : Ok r) (hq : finite q) (h : |real r.hi * real q| ≤ 2^90) :
    finite (asif_df_mul_f r q).hi ∧ finite (asif_df_mul_f r q).lo ∧
    |real (asif_df_mul_f r q).hi| ≤ (1 + 1/2^20) * |real r.hi * real q| + 1/2^146 ∧
    |real (asif_df_mul_f r q).lo| ≤ 1/2^20 * |real r.hi * real q| + 1/2^146 ∧
    |dv (asif_df_mul_f r q) - dv r * real q| ≤ 1/2^42 * |real r.hi * real q| + 1/2^146 := by
  obtain ⟨fp, fl, ph, ll, e⟩ := mulf_parts hr hq h
  have near := abs_near ph
  have T0 := abs_nonneg (real r.hi * real q)
  obtain ⟨f1, f2, d, hi, lo⟩ := fast_crude fp fl (by crunch)
  have tri := abs_add_le (real (asif_df_2prod r.hi q).hi)
    (real (fmaf r.lo q (asif_df_2prod r.hi q).lo))
  change let v := asif_df_fast2sum (asif_df_2prod r.hi q).hi (fmaf r.lo q (asif_df_2prod r.hi q).lo)
    finite v.hi ∧ finite v.lo ∧ |real v.hi| ≤ _ ∧ |real v.lo| ≤ _ ∧ |dv v - _| ≤ _
  intro v
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · refine hi.trans ?_; crunch
  · refine lo.trans ?_; crunch
  · have t := abs_add_le (dv v - (real (asif_df_2prod r.hi q).hi +
      real (fmaf r.lo q (asif_df_2prod r.hi q).lo))) (real (asif_df_2prod r.hi q).hi +
        real (fmaf r.lo q (asif_df_2prod r.hi q).lo) - dv r * real q)
    rw [sub_add_sub_cancel] at t
    change |dv v - _| ≤ _ at d
    crunch

/-- `asif_df_add` in general. The error is small on the scale `M` of the operands. -/
theorem add_crude {M : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (rh : |real r.hi| ≤ M) (rl : |real r.lo| ≤ 1/2^18 * M)
    (sh : |real s.hi| ≤ M) (sl : |real s.lo| ≤ 1/2^18 * M) (h : M ≤ 2^90) :
    finite (asif_df_add r s).hi ∧ finite (asif_df_add r s).lo ∧
    |dv (asif_df_add r s) - (dv r + dv s)| ≤ 1/2^36 * M ∧
    |real (asif_df_add r s).lo| ≤ 1/2^22 * |dv r + dv s| + 1/2^36 * M := by
  have M0 : 0 ≤ M := le_trans (abs_nonneg _) rh
  obtain ⟨o1, e1⟩ := two_real r1 s1 (by crunch)
  obtain ⟨o2, e2⟩ := two_real r2 s2 (by crunch)
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Ss := o1.small
  have Ts := o2.small
  have Sh : |real S.hi| ≤ (2 + 1/2^20) * M := by
    have t := abs_add_le (real r.hi + real s.hi) (-real S.lo)
    rw [abs_neg, ← e1, show dv S + -real S.lo = real S.hi by unfold dv; ring, e1] at t
    have := abs_add_le (real r.hi) (real s.hi)
    crunch
  have Th : |real T.hi| ≤ 1/2^16 * M := by
    have t := abs_add_le (real r.lo + real s.lo) (-real T.lo)
    rw [abs_neg, ← e2, show dv T + -real T.lo = real T.hi by unfold dv; ring, e2] at t
    have := abs_add_le (real r.lo) (real s.lo)
    crunch
  have t1 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = L at *
  have l1 : |real L| ≤ 1/2^15 * M := by crunch
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude o1.hi f1 (by crunch)
  have t2 := abs_add_le (real S.hi) (real L)
  generalize asif_df_fast2sum S.hi L = V at *
  have vl : |real V.lo| ≤ 1/2^20 * M := by crunch
  have vh : |real V.hi| ≤ 3 * M := by crunch
  have t3 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f3, d3⟩ := add_real g2 o2.lo (by crunch)
  have n3 := abs_near d3
  generalize fadd V.lo T.lo = N at *
  have l3 : |real N| ≤ 1/2^19 * M := by crunch
  obtain ⟨k1, k2, d4, h4, l4⟩ := fast_crude g1 f3 (by crunch)
  generalize asif_df_fast2sum V.hi N = Z at *
  have total : |real V.hi + real N - (dv r + dv s)| ≤ 1/2^37 * M := by
    have a1 := abs_add_le (real L - (real S.lo + real T.hi)) (dv V - (real S.hi + real L))
    have a2 := abs_add_le (real L - (real S.lo + real T.hi) + (dv V - (real S.hi + real L)))
      (real N - (real V.lo + real T.lo))
    rw [show real L - (real S.lo + real T.hi) + (dv V - (real S.hi + real L)) +
      (real N - (real V.lo + real T.lo)) = real V.hi + real N - (dv S + dv T) by unfold dv; ring,
      e1, e2, show real r.hi + real s.hi + (real r.lo + real s.lo) = dv r + dv s by
        unfold dv; ring] at a2
    crunch
  refine ⟨k1, k2, ?_, ?_⟩
  · have a3 := abs_add_le (dv Z - (real V.hi + real N)) (real V.hi + real N - (dv r + dv s))
    rw [sub_add_sub_cancel] at a3
    crunch
  · have a4 := abs_near total
    have := abs_nonneg (dv r + dv s)
    crunch

/-- `asif_df_add_f` when the sum does not cancel more than 20 bits. -/
theorem addf_real (hr : finite r.hi) (hr' : finite r.lo) (rs : |real r.lo| ≤ 1/2^23 * |real r.hi|)
    (hq : finite q) (h : |real r.hi| + |real q| ≤ 2^90)
    (grow : |real r.hi| ≤ 2^20 * |real r.hi + real q|) :
    Ok (asif_df_add_f r q) ∧ ∃ t : ℝ, |t| ≤ |real q| ∧ |t| ≤ |real r.hi| ∧
      |t| ≤ 1/2^24 * (1 + 1/2^20) * |real r.hi + real q| ∧
      |dv (asif_df_add_f r q) - (dv r + real q)| ≤ 1/2^24 * (1 + 1/2^20) * (|t| + |real r.lo|) := by
  have pair := two_pair hr hq (by crunch)
  obtain ⟨o1, e1⟩ := two_real hr hq (by crunch)
  have best1 : |real (asif_df_2sum r.hi q).lo| ≤ |real q| := by
    apply real_le_iff.mpr
    have := pair.near.best (fits hr)
    have := pair.sum
    omega
  have best2 : |real (asif_df_2sum r.hi q).lo| ≤ |real r.hi| := by
    apply real_le_iff.mpr
    have := pair.near.best (fits hq)
    have := pair.sum
    omega
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have Ss := o1.small
  have t1 := abs_add_le (dv S) (-real S.lo)
  rw [abs_neg, show dv S + -real S.lo = real S.hi by unfold dv; ring, e1] at t1
  have t2 := abs_add_le (real S.hi) (real S.lo)
  rw [show real S.hi + real S.lo = dv S from rfl, e1] at t2
  have t3 := abs_add_le (real S.lo) (real r.lo)
  have t4 := abs_add_le (real r.hi) (real q)
  obtain ⟨f1, d1⟩ := add_real o1.lo hr' (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo r.lo = L at *
  have order : |real L| ≤ |real S.hi| := by crunch
  have t5 := abs_add_le (real S.hi) (real L)
  obtain ⟨o2, e2⟩ := fast_real o1.hi f1 (by crunch) order
  have p1 := abs_nonneg (real S.lo)
  have p2 := abs_nonneg (real r.lo)
  refine ⟨o2, real S.lo, best1, best2, by crunch, ?_⟩
  rw [e2, show real S.hi + real L - (dv r + real q) = real L - (real S.lo + real r.lo) by
    rw [← sub_eq_zero]
    have : dv S = real S.hi + real S.lo := rfl
    have : dv r = real r.hi + real r.lo := rfl
    linarith]
  crunch

/-- A number within a quarter of `x`, in the form that `add_cancel` needs. -/
theorem near_words {x h : W} (e : |real h - real x| ≤ 1/4 * |real x|) :
    ((0 ≤ val x ∧ 0 ≤ val h) ∨ (val x ≤ 0 ∧ val h ≤ 0)) ∧
    (val h).natAbs ≤ 2*(val x).natAbs ∧ (val x).natAbs ≤ 2*(val h).natAbs := by
  have p : (0:ℝ) < 2^149 := by positivity
  have e : 4 * |((val h - val x : ℤ) : ℝ)| ≤ |((val x : ℤ) : ℝ)| := by
    have : real h - real x = ((val h - val x : ℤ) : ℝ)/2^149 := by unfold real; push_cast; ring
    rw [this] at e
    unfold real at e
    rw [abs_div, abs_div, abs_of_pos p, div_le_iff₀ p] at e
    field_simp at e
    linarith
  rw [abs_int, abs_int] at e
  have e : 4 * (val h - val x).natAbs ≤ (val x).natAbs := by exact_mod_cast e
  omega

/-- The quotient of two words, multiplied by the divisor. -/
theorem quotient (ha : finite a) (hb : finite b) (lo : 1/2 ≤ real b) (hi : real b ≤ 2^30)
    (h : |real a| ≤ 2^60) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ 1/2^24 * |real b * real (fdiv a b)| + 1/2^120 := by
  have pb : |real b| = real b := abs_of_pos (by linarith)
  obtain ⟨f, e⟩ := div_real ha hb (by intro z; rw [z] at lo; norm_num at lo) (by
    rw [pb]; norm_num at *; linarith)
  refine ⟨f, e.trans ?_⟩
  rw [mul_add, abs_mul, ← mul_assoc, mul_comm |real b| (1/2^24), mul_assoc, pb]
  norm_num at *; linarith

theorem ok_neg (h : Ok r) : Ok ⟨fneg r.hi, fneg r.lo⟩ :=
  ⟨finite_neg h.hi, finite_neg h.lo, by
    dsimp only; rw [real_neg, real_neg, abs_neg, abs_neg]; exact h.small⟩

set_option maxHeartbeats 2000000 in
/-- `asif_df_div` of a word by a pair. The error is `3*2^-48` and higher powers of `2^-24`. -/
theorem df_div_real {x z : W} {d : DF} (fx : finite x) (fz : finite z) (z0 : val z = 0) (hd : Ok d)
    (dl : 1/2 ≤ real d.hi) (dh : real d.hi ≤ 2^30) (xl : 1/2^30 ≤ |real x|) (xh : |real x| ≤ 2^30) :
    Ok (asif_df_div ⟨x, z⟩ d) ∧
      |dv d * dv (asif_df_div ⟨x, z⟩ d) - real x| ≤ (3/2^48 + 1/2^54) * |real x| := by
  have ds := hd.small
  have Bp : 0 < real d.hi := by linarith
  have Ba : |real d.hi| = real d.hi := abs_of_pos Bp
  unfold asif_df_div
  dsimp only
  -- The first quotient.
  obtain ⟨f1, e1⟩ := quotient fx hd.hi dl dh (by crunch)
  have n1 := abs_near e1
  have m1 := abs_near (x := real x) (y := real d.hi * real (fdiv x d.hi))
    (le_of_eq_of_le (abs_sub_comm _ _) e1)
  generalize fdiv x d.hi = q1 at *
  obtain ⟨⟨_, pair⟩, h1, g1⟩ := mulf_real hd f1 (by crunch) (by crunch)
  have sum1 := pair.sum
  have c1 : |real (asif_df_mul_f d q1).hi - real x| ≤ 1/2^20 * |real x| := by
    have := abs_add_le (real (asif_df_mul_f d q1).hi - real d.hi * real q1) (real d.hi * real q1 - real x)
    rw [sub_add_sub_cancel] at this
    crunch
  obtain ⟨sign, r1, r2⟩ := near_words (c1.trans (by crunch))
  have big : (val x).natAbs ≤ 2^246 := by
    have p : (0:ℝ) < 2^149 := by positivity
    have : |((val x : ℤ) : ℝ)| ≤ 2^246 := by
      unfold real at xh
      rw [abs_div, abs_of_pos p, div_le_iff₀ p] at xh
      refine xh.trans ?_; norm_num
    rw [abs_int] at this
    exact_mod_cast this
  have own : Pair (val (asif_df_mul_f d q1).hi + val (asif_df_mul_f d q1).lo) (asif_df_mul_f d q1) := by
    rw [sum1]; exact pair
  generalize asif_df_mul_f d q1 = p1 at *
  obtain ⟨o1, v1⟩ := ok_of_pair (add_cancel fx big fz z0 own sign r1 r2)
  have v1 : dv (asif_df_add ⟨x, z⟩ ⟨fneg p1.hi, fneg p1.lo⟩) = real x - dv p1 := by
    rw [v1]; unfold dv real; push_cast; ring
  generalize asif_df_add ⟨x, z⟩ ⟨fneg p1.hi, fneg p1.lo⟩ = R1 at *
  -- The first remainder.
  have b1 := mul_small (z := real q1) ds
  have w1 : |dv R1| ≤ 5/2^25 * |real x| := by
    have a1 := abs_add_le (-(dv p1 - dv d * real q1)) (-(real d.hi * real q1 - real x))
    have a2 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real x))
      (-(real d.lo * real q1))
    rw [show -(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real x) + -(real d.lo * real q1) =
      dv R1 by rw [v1]; unfold dv; ring] at a2
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R1s := o1.small
  have R1h : |real R1.hi| ≤ 6/2^25 * |real x| := by
    have t := abs_add_le (dv R1) (-real R1.lo)
    rw [abs_neg, show dv R1 + -real R1.lo = real R1.hi by unfold dv; ring] at t
    crunch
  -- The second quotient.
  obtain ⟨f2, e2⟩ := quotient o1.hi hd.hi dl dh (by crunch)
  have n2 := abs_near e2
  generalize fdiv R1.hi d.hi = q2 at *
  obtain ⟨k1, k2, h2, l2, g2⟩ := mulf_crude hd f2 (by crunch)
  generalize asif_df_mul_f d q2 = p2 at *
  obtain ⟨j1, j2, g3, l3⟩ := add_crude (r := R1) (s := ⟨fneg p2.hi, fneg p2.lo⟩) (M := 1/2^21 * |real x|)
    o1.hi o1.lo (finite_neg k1) (finite_neg k2) (by crunch) (by crunch)
    (by dsimp only; rw [real_neg, abs_neg]; crunch)
    (by dsimp only; rw [real_neg, abs_neg]; crunch) (by crunch)
  rw [show dv (⟨fneg p2.hi, fneg p2.lo⟩ : DF) = -dv p2 by
    unfold dv; dsimp only; rw [real_neg, real_neg]; ring] at g3 l3
  generalize asif_df_add R1 ⟨fneg p2.hi, fneg p2.lo⟩ = R2 at *
  -- The second remainder.
  have b2 := mul_small (z := real q2) ds
  have w2 : |dv R1 + -dv p2| ≤ 10/2^48 * |real x| := by
    have a1 := abs_add_le (-(dv p2 - dv d * real q2)) (-(real d.hi * real q2 - real R1.hi))
    have a2 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi))
      (-(real d.lo * real q2))
    have a3 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2)) (real R1.lo)
    rw [show -(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2) + real R1.lo = dv R1 + -dv p2 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R2h : |real R2.hi| ≤ 1/2^44 * |real x| := by
    have t := abs_add_le (dv R2 - (dv R1 + -dv p2)) (dv R1 + -dv p2)
    have t2 := abs_add_le (dv R2) (-real R2.lo)
    rw [sub_add_cancel] at t
    rw [abs_neg, show dv R2 + -real R2.lo = real R2.hi by unfold dv; ring] at t2
    crunch
  -- The third quotient.
  obtain ⟨f3, e3⟩ := quotient j1 hd.hi dl dh (by crunch)
  have n3 := abs_near e3
  generalize fdiv R2.hi d.hi = q3 at *
  have b3 := mul_small (z := real q3) ds
  have scale {y z c : ℝ} (h : |real d.hi * y| ≤ c * |real d.hi * z|) : |y| ≤ c * |z| := by
    rw [abs_mul, abs_mul, Ba, mul_left_comm] at h
    exact le_of_mul_le_mul_left h Bp
  have plain (y : ℝ) : |y| ≤ 2 * |real d.hi * y| := by
    rw [abs_mul, Ba]
    nlinarith [abs_nonneg y]
  have s2 : |real q2| ≤ 1/2^20 * |real q1| := scale (by crunch)
  have s3 : |real q3| ≤ 1/2^40 * |real q1| := scale (by crunch)
  have q1b := plain (real q1)
  have q10 := abs_nonneg (real q1)
  have t12 := abs_add_le (real q1) (real q2)
  obtain ⟨o4, v4⟩ := fast_real f1 f2 (by crunch) (by crunch)
  generalize asif_df_fast2sum q1 q2 = S at *
  have Ss := o4.small
  have Sh : |real S.hi - real q1| ≤ 1/2^18 * |real q1| := by
    have t := abs_add_le (real q2) (-real S.lo)
    rw [abs_neg, show real q2 + -real S.lo = real S.hi - real q1 by unfold dv at v4; linarith] at t
    have t2 := abs_near (le_refl |real S.hi - real q1|)
    clear plain scale
    crunch
  have Sn := abs_near Sh
  have Sm := abs_near (x := real q1) (y := real S.hi) (le_of_eq_of_le (abs_sub_comm _ _) Sh)
  have grow := abs_add_le (real S.hi + real q3) (-real q3)
  rw [abs_neg, add_neg_cancel_right] at grow
  obtain ⟨o5, t, t1, _, _, g5⟩ := addf_real o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  refine ⟨o5, ?_⟩
  generalize asif_df_add_f S q3 = V at *
  -- Collect the errors.
  have last : |dv d * (dv V - (dv S + real q3))| ≤ (1/2^48 + 1/2^60) * |real x| := by
    have D : |dv d| ≤ (1 + 1/2^24) * real d.hi := by
      have := abs_add_le (real d.hi) (real d.lo)
      unfold dv
      rw [Ba] at this ds
      linarith
    have e : |dv V - (dv S + real q3)| ≤ (1/2^48 + 1/2^61) * |real q1| := by crunch
    calc |dv d * (dv V - (dv S + real q3))|
        ≤ (1 + 1/2^24) * real d.hi * ((1/2^48 + 1/2^61) * |real q1|) := by
          rw [abs_mul]
          exact mul_le_mul D e (abs_nonneg _) (by positivity)
      _ = (1 + 1/2^24) * (1/2^48 + 1/2^61) * |real d.hi * real q1| := by rw [abs_mul, Ba]; ring
      _ ≤ _ := by crunch
  have split : dv d * dv V - real x = -(dv p1 - dv d * real q1) + -(dv p2 - dv d * real q2) +
      real d.lo * real q3 + (real d.hi * real q3 - real R2.hi) + -real R2.lo +
      (dv R2 - (dv R1 + -dv p2)) + dv d * (dv V - (dv S + real q3)) := by
    rw [v4, v1]; unfold dv; ring
  rw [split]
  have a1 := abs_add_le (-(dv p1 - dv d * real q1)) (-(dv p2 - dv d * real q2))
  have a2 := abs_add_le (-(dv p1 - dv d * real q1) + -(dv p2 - dv d * real q2))
    (real d.lo * real q3)
  have a3 := abs_add_le (-(dv p1 - dv d * real q1) + -(dv p2 - dv d * real q2) +
    real d.lo * real q3) (real d.hi * real q3 - real R2.hi)
  have a4 := abs_add_le (-(dv p1 - dv d * real q1) + -(dv p2 - dv d * real q2) +
    real d.lo * real q3 + (real d.hi * real q3 - real R2.hi)) (-real R2.lo)
  have a5 := abs_add_le (-(dv p1 - dv d * real q1) + -(dv p2 - dv d * real q2) +
    real d.lo * real q3 + (real d.hi * real q3 - real R2.hi) + -real R2.lo)
      (dv R2 - (dv R1 + -dv p2))
  have a6 := abs_add_le (-(dv p1 - dv d * real q1) + -(dv p2 - dv d * real q2) +
    real d.lo * real q3 + (real d.hi * real q3 - real R2.hi) + -real R2.lo +
      (dv R2 - (dv R1 + -dv p2))) (dv d * (dv V - (dv S + real q3)))
  rw [abs_neg, abs_neg] at a1
  rw [abs_neg] at a4
  refine a6.trans ?_
  clear split a6
  crunch

/-! Rounding. -/

theorem mag_word (w : W) : w &&& 0x7fffffff#32 = BitVec.ofNat 32 (w.toNat % 2^31) := by
  apply BitVec.eq_of_toNat_eq
  rw [mag_eq, BitVec.toNat_ofNat]; omega

/-- The last addition rounds the sum of the two parts correctly. -/
theorem nearest_sum (ha : finite a) (hb : finite b) (ne : real a + real b ≠ 0) :
    Rounds (real a + real b) (fadd a b) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have sum : real a + real b = ((val a + val b : ℤ) : ℝ)/2^149 := by
    unfold real; push_cast; ring
  have ne : val a + val b ≠ 0 := by intro z; rw [sum, z] at ne; simp at ne
  have e : (fadd a b).toNat = _ := congrArg BitVec.toNat (add_val ha hb) |>.trans (stored _ _)
  have c := round_correct F (d := 1) (by decide) (val a + val b).natAbs
  rw [sum]
  generalize val a + val b = x at *
  generalize round F 1 x.natAbs = k at *
  have near : ∀ w : W, w.toNat = k → Nearest (|(x:ℝ)|/2^149) w := by
    intro w hw
    rw [F_inf] at c
    refine ⟨by rw [hw]; exact c.1, fun i hi => ?_⟩
    rw [hw, c.2 i hi]
    unfold Above
    rw [Nat.one_mul, Nat.one_mul, abs_int]
    have two : (2:ℝ)^150 = 2*2^149 := by norm_num
    have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
    have r : (x.natAbs : ℝ) = ((2*x.natAbs : ℕ) : ℝ)/2 := by push_cast; ring
    rw [key, r, div_lt_div_iff_of_pos_right p, div_lt_div_iff_of_pos_right (by norm_num),
      div_left_inj₀ p.ne', div_left_inj₀ (by norm_num), Nat.cast_lt, Nat.cast_inj]
    exact Iff.rfl
  have room : k < 2^31 := by have := c.1; rw [F_inf] at this; omega
  have neg : Fused.negative x (Fused.negative (val a) (decide (F.sign ≤ a.toNat)) &&
      Fused.negative (val b) (decide (F.sign ≤ b.toNat))) = decide (x < 0) := by
    unfold Fused.negative; simp [ne]
  rw [neg] at e
  rcases lt_or_gt_of_ne ne with h | h
  · right
    have hx : (x:ℝ) < 0 := by exact_mod_cast h
    rw [decide_eq_true h] at e
    unfold Format.pack at e
    rw [F_sign] at e
    simp only [ite_true] at e
    refine ⟨div_neg_of_neg_of_pos hx p, by omega, ?_⟩
    rw [← neg_div, ← abs_of_neg hx]
    exact near _ (by rw [mag_eq]; omega)
  · left
    have hx : (0:ℝ) < x := by exact_mod_cast h
    rw [decide_eq_false (by omega)] at e
    unfold Format.pack at e
    simp only [Bool.false_eq_true, ite_false] at e
    refine ⟨div_pos hx p, ?_⟩
    rw [← abs_of_pos hx]
    exact near _ e

/-- Two numbers on the same side of every midpoint have the same rounding. -/
theorem nearest_far {v y ε : ℝ} {w : W} (h : Nearest v w) (near : |v - y| < ε)
    (far : ∀ i, ε ≤ |y - cut i|) : Nearest y w := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [h.2 i hi]
  have f := far i
  rw [abs_lt] at near
  rcases le_abs.mp f with f | f
  · exact ⟨fun _ => .inl (by linarith), fun _ => .inl (by linarith)⟩
  · constructor <;> rintro (c | c) <;> linarith

theorem rounds_far {v y ε : ℝ} {w : W} (h : Rounds v w) (near : |v - y| < ε)
    (far : ∀ i, ε ≤ |(|y|) - cut i|) (small : ε ≤ |y|) : Rounds y w := by
  rw [abs_lt] at near
  rcases h with ⟨pos, h⟩ | ⟨neg, s, h⟩
  · have y0 : 0 < y := by
      by_contra n
      rw [abs_of_nonpos (not_lt.mp n)] at small; linarith
    rw [abs_of_pos y0] at far
    exact .inl ⟨y0, nearest_far h (abs_lt.mpr near) far⟩
  · have y0 : y < 0 := by
      by_contra n
      rw [abs_of_nonneg (not_lt.mp n)] at small; linarith
    rw [abs_of_neg y0] at far
    exact .inr ⟨y0, s, nearest_far h (abs_lt.mpr ⟨by linarith, by linarith⟩) far⟩

/-- In a binade the midpoints are the odd multiples of `1/U`. The others are far away. -/
theorem far_unit {y δ U : ℝ} {d : ℕ} (H : 0 < U) (hd : U*2^d = 2^150) (lo : 2^24 ≤ y*U)
    (hi : y*U ≤ 2^25) (sm : δ ≤ 1/2) (odd : ∀ z : ℤ, z % 2 = 1 → δ ≤ |y*U - z|) (i : ℕ) :
    δ ≤ |y - cut i| * U := by
  rw [show |y - cut i| * U = |y*U - cut i*U| by
    rw [← sub_mul, abs_mul, abs_of_pos H]]
  obtain ⟨M, E, e, ub, _, lb⟩ := mid_spec i
  have c : cut i * U * 2^d = (2*M+1)*2^E := by
    unfold cut
    rw [e, mul_assoc, hd]
    push_cast; field_simp
  have Mu : (M:ℝ) ≤ 16777215 := by exact_mod_cast (show M ≤ 16777215 by omega)
  rcases Nat.lt_trichotomy E d with lt | eq | gt
  · -- A smaller midpoint.
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_lt lt
    rw [hg, show E+g+1 = E+(g+1) by omega, pow_add, pow_succ] at c
    have E0 : (0:ℝ) < 2^E := by positivity
    have g1 : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
    have c : cut i*U*(2^g*2) = 2*M+1 := by
      apply mul_right_cancel₀ E0.ne'; linarith
    have cp : 0 ≤ cut i*U := by unfold cut; positivity
    have : cut i*U ≤ 2^24 - 1/2 := by
      generalize cut i*U = Y at *
      have := mul_le_mul_of_nonneg_left g1 cp
      generalize (2:ℝ)^g = G at *
      linarith
    rw [le_abs]; left; linarith
  · rw [eq] at c
    have c : cut i*U = ((2*M+1 : ℤ) : ℝ) := by
      push_cast; exact mul_right_cancel₀ (by positivity) c
    rw [c]
    exact odd _ (by omega)
  · -- A larger midpoint.
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_lt gt
    rw [hg, show d+g+1 = (g+1)+d by omega, pow_add, ← mul_assoc] at c
    have c := mul_right_cancel₀ (by positivity) c
    have M0 : (8388608:ℝ) ≤ M := by exact_mod_cast lb.resolve_left (by omega)
    have g1 : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
    have : (2:ℝ)^25 + 2 ≤ cut i*U := by
      have := mul_le_mul_of_nonneg_left g1 (show (0:ℝ) ≤ 2*M+1 by positivity)
      rw [c, pow_succ (2:ℝ) g]
      generalize (2:ℝ)^g = G at *
      linarith
    rw [le_abs]; right; linarith

theorem far_all {y δ : ℝ} {h : ℕ} (hh : h ≤ 150) (lo : 2^24 ≤ y*2^h) (hi : y*2^h ≤ 2^25)
    (sm : δ ≤ 1/2) (odd : ∀ z : ℤ, z % 2 = 1 → δ ≤ |y*2^h - z|) (i : ℕ) :
    δ ≤ |y - cut i| * 2^h :=
  far_unit (d := 150-h) (by positivity) (by rw [← pow_add]; congr 1; omega) lo hi sm odd i

/-- Numbers within a quarter of a unit of a word round to it. -/
theorem nearest_close {y : ℝ} {c : ℕ} (c0 : 0 < c) (fin : c < 0x7f800000)
    (h : |y - (value F.n c : ℝ)/2^149| < 1/2^25 * ((value F.n c : ℝ)/2^149)) :
    Nearest y (BitVec.ofNat 32 c) := by
  have e : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have p : (0:ℝ) < 2^149 := by positivity
  have bound (i : ℕ) : value F.n i ≤ (2^24-1) * spacing F.n i := by
    have := Division.mant_lt (n := 2^23) (by decide) i
    change Dyadic.mant (2^23) i * spacing (2^23) i ≤ (2^24-1) * spacing (2^23) i
    exact Nat.mul_le_mul_right _ (by omega)
  have below : (value F.n (c-1) : ℝ) ≤ value F.n c * (1 - 1/2^24) := by
    have s := step (n := F.n) (by decide) (c-1)
    rw [show c-1+1 = c by omega] at s
    have b := bound (c-1)
    have : 2^24 * value F.n (c-1) + value F.n c ≤ 2^24 * value F.n c := by omega
    have : (2^24 * value F.n (c-1) + value F.n c : ℝ) ≤ 2^24 * value F.n c := by exact_mod_cast this
    norm_num at this ⊢; linarith
  have above : (value F.n c : ℝ) * (1 + 1/2^24) ≤ value F.n (c+1) := by
    have s := step (n := F.n) (by decide) c
    have b := bound c
    have : 2^24 * value F.n c + value F.n c ≤ 2^24 * value F.n (c+1) := by omega
    have : (2^24 * value F.n c + value F.n c : ℝ) ≤ 2^24 * value F.n (c+1) := by exact_mod_cast this
    norm_num at this ⊢; linarith
  rw [abs_lt] at h
  have scale (i : ℕ) : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have order {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := by
    unfold cut
    have : (mid i : ℝ) ≤ mid j := by exact_mod_cast mid_mono h
    gcongr
  have lower : cut (c-1) < y := by
    have : cut (c-1) ≤ (value F.n c : ℝ)/2^149 - 1/2^25 * ((value F.n c : ℝ)/2^149) := by
      rw [scale, mid, show c-1+1 = c by omega, ← mul_div_assoc, ← sub_div,
        div_le_div_iff_of_pos_right p]
      push_cast; norm_num at below ⊢; linarith
    linarith [h.1]
  have upper : y < cut c := by
    have : (value F.n c : ℝ)/2^149 + 1/2^25 * ((value F.n c : ℝ)/2^149) ≤ cut c := by
      rw [scale, mid, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right p]
      push_cast; norm_num at above ⊢; linarith
    linarith [h.2]
  refine ⟨by omega, fun i _ => ?_⟩
  rw [e]
  constructor
  · intro lt
    exact .inl (lt_of_le_of_lt (order (by omega)) lower)
  · intro o
    by_contra n
    have := order (not_lt.mp n)
    rcases o with o | o <;> linarith [o]

/-- A direct comparison with the two midpoints next to a word. -/
theorem nearest_between {P Q : ℕ} {w : W} (hQ : 0 < Q) (w0 : 0 < w.toNat) (w1 : w.toNat < 0x7f800000)
    (lo : mid (w.toNat-1) * Q < P*2^150) (hi : P*2^150 < mid w.toNat * Q) :
    Nearest ((P:ℝ)/Q) w := by
  have q : (0:ℝ) < Q := by exact_mod_cast hQ
  have lo : (mid (w.toNat-1) * Q : ℝ) < P*2^150 := by exact_mod_cast lo
  have hi : (P*2^150 : ℝ) < mid w.toNat * Q := by exact_mod_cast hi
  have order {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := by
    unfold cut
    have : (mid i : ℝ) ≤ mid j := by exact_mod_cast mid_mono h
    gcongr
  have lower : cut (w.toNat-1) < (P:ℝ)/Q := by
    unfold cut; rw [div_lt_div_iff₀ (by positivity) q]; exact lo
  have upper : (P:ℝ)/Q < cut w.toNat := by
    unfold cut; rw [div_lt_div_iff₀ q (by positivity)]; exact hi
  refine ⟨by omega, fun i _ => ⟨fun lt => .inl (lt_of_le_of_lt (order (by omega)) lower), ?_⟩⟩
  intro o
  by_contra n
  have := order (not_lt.mp n)
  rcases o with o | o <;> linarith [o]

/-! Softsign. -/

open AsIf.Softsign AsIf.Sweep

/-- The floor of a quotient of natural numbers. -/
theorem floor_real (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((n/d : ℕ) : ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d : ℕ) : ℝ) + 1 := by
  have D : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · exact Nat.cast_div_le
  · rw [div_le_iff₀ D]
    have := Nat.lt_mul_div_succ n hd
    have : (n:ℝ) ≤ (d * (n/d+1) : ℕ) := by exact_mod_cast this.le
    push_cast at this; linarith

/-- The cubic of the sweep against the function: rounded coefficients and the Taylor remainder. -/
theorem taylor {one C U Z i : ℕ} {c0 c1 c2 c3 : ℤ} (hC : 0 < C) (hZ : 2 ≤ Z)
    (g : Good one C U Z c0 c1 c2 c3) :
    |(cubicAt c0 c1 c2 c3 i : ℝ) - one * ((U*(Z+i) : ℝ)/(C + U*(Z+i)))| ≤
      2*(1 + i + i*i + i*i*i) + one*C*(U*i)^4/(C+U*Z)^5 := by
  obtain ⟨q0, q1, q2, q3, e0, e1, e2, e3, rfl, rfl, rfl, rfl⟩ := g
  have hd : 0 < C+U*Z := by omega
  have f0 := floor_real (C*one) hd
  have f1 := floor_real (U*q0) hd
  have f2 := floor_real (U*q1) hd
  have f3 := floor_real (U*q2) hd
  rw [← e0] at f0; rw [← e1] at f1; rw [← e2] at f2; rw [← e3] at f3
  have d : (0:ℝ) < C+U*Z := by exact_mod_cast hd
  have cp : (0:ℝ) < C := by exact_mod_cast hC
  push_cast at f0 f1 f2 f3 ⊢
  -- `r` is the relative step and `A` the value of `1-y`.
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = U/(C+U*Z) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C*one/(C+U*Z) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 1/2 := by
    rw [hr, div_le_div_iff₀ d (by norm_num)]
    have z : (2:ℝ) ≤ Z := by exact_mod_cast hZ
    have := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) U)
    linarith
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  rw [← hA] at f0
  rw [mul_div_right_comm, ← hr] at f1 f2 f3
  have g1 : 0 ≤ r*A - q1 ∧ r*A - q1 ≤ 3/2 := by constructor <;> nlinarith [f0.1, f0.2, f1.1, f1.2]
  have g2 : 0 ≤ r*(r*A) - q2 ∧ r*(r*A) - q2 ≤ 2 := by
    constructor <;> nlinarith [g1.1, g1.2, f2.1, f2.2]
  have g3 : 0 ≤ r*(r*(r*A)) - q3 ∧ r*(r*(r*A)) - q3 ≤ 2 := by
    constructor <;> nlinarith [g2.1, g2.2, f3.1, f3.2]
  have v0 : 0 ≤ r*i := mul_nonneg r0 i0
  have exact : (one:ℝ) * (U*(Z+i)/(C+U*(Z+i))) = one - A/(1+r*i) := by
    rw [hA, hr]
    have : (C + U*(Z+i) : ℝ) ≠ 0 := by positivity
    have : (C + U*Z + U*i : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have series : A/(1+r*i) = A*(1 - r*i + (r*i)^2 - (r*i)^3) + A*(r*i)^4/(1+r*i) := by
    have : 1+r*i ≠ 0 := by positivity
    field_simp
    ring
  have rem : A*(r*i)^4/(1+r*i) ≤ one*C*(U*i)^4/(C+U*Z)^5 := by
    calc A*(r*i)^4/(1+r*i) ≤ A*(r*i)^4 := div_le_self (by positivity) (by linarith)
      _ = _ := by rw [hA, hr]; field_simp
  have rem0 : 0 ≤ A*(r*i)^4/(1+r*i) := by positivity
  have k0 : 0 ≤ (A - q0) := by linarith [f0.1]
  have k1 : A - q0 ≤ 1 := by linarith [f0.2]
  have ii : (0:ℝ) ≤ i*i := by positivity
  have iii : (0:ℝ) ≤ i*i*i := by positivity
  have p1 := mul_le_mul_of_nonneg_right g1.2 i0
  have p2 := mul_le_mul_of_nonneg_right g2.2 ii
  have p3 := mul_le_mul_of_nonneg_right g3.2 iii
  have n1 := mul_nonneg g1.1 i0
  have n2 := mul_nonneg g2.1 ii
  have n3 := mul_nonneg g3.1 iii
  have split : (cubicAt (one - q0) q1 (-q2) q3 i : ℝ) - one * (U*(Z+i)/(C+U*(Z+i))) =
      (A - q0) - (r*A - q1)*i + (r*(r*A) - q2)*(i*i) - (r*(r*(r*A)) - q3)*(i*i*i) +
        A*(r*i)^4/(1+r*i) := by
    rw [exact, series]; unfold cubicAt; push_cast; ring
  rw [split, abs_le]
  constructor <;> linarith

/-- The result of softsign in terms of the fields of the input. -/
noncomputable def ratio (b m : ℕ) : ℝ := (unitOf b*m : ℝ)/(baseOf b + unitOf b*m)

theorem base_pos (b : ℕ) : 0 < baseOf b := Nat.two_pow_pos _
theorem unit_pos (b : ℕ) : 0 < unitOf b := Nat.two_pow_pos _

theorem ratio_pos {b m : ℕ} (hm : 0 < m) : 0 < ratio b m := by
  have := unit_pos b
  have := base_pos b
  unfold ratio; positivity

/-- **The function stays away from every midpoint**, by more than the arithmetic error, on all
significands that the sweep does not skip. -/
theorem separated {b m : ℕ} (b0 : 102 ≤ b) (b1 : b < 152) (lo : 2^23 ≤ m) (hi : m < 2^24)
    (skip : ∀ u ∈ runs, u.b = b → m ∉ u.skip) (i : ℕ) :
    31/10/2^48 * ratio b m ≤ |ratio b m - cut i| := by
  obtain ⟨u, hu, rfl, ge, lt, low, high⟩ := run_of b0 b1 lo hi
  obtain ⟨Z, c0, c1, c2, c3, Z0, Zm, mZ, good, far⟩ := run_far (run_clear hu) ge lt (skip u hu rfl)
  obtain ⟨room1, room2⟩ := run_room hu
  have hh := List.all_eq_true.mp runs_h u hu
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hh
  have low : baseOf u.b ≤ m*(unitOf u.b*(2^(u.h-24)-1)) := of_decide_eq_true low
  have high : m*(unitOf u.b*(2^(u.h-24)-2)) ≤ 2*baseOf u.b := of_decide_eq_true high
  have Zs : 2^23 ≤ u.start := Nat.le_add_right _ _
  have tay := taylor (i := m-Z) (base_pos u.b) (by omega) good
  have pows : 2^(26+3*u.k+u.h) = 2^(26+3*u.k)*2^u.h := Nat.pow_add 2 _ _
  have hpow : (2:ℝ)^u.h = 2^24*2^(u.h-24) := by rw [← pow_add]; congr 1; omega
  have pw : 2^(3*u.k+3) * 2^23 = 2^(26+3*u.k) := by rw [← Nat.pow_add]; congr 1; omega
  have steps : 2 ≤ 2^(u.h-24) := by
    calc 2 = 2^1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have cast : (Z:ℝ) + ((m-Z : ℕ) : ℝ) = m := by exact_mod_cast (by omega : Z + (m-Z) = m)
  rw [cast] at tay
  have B0 := base_pos u.b
  have U0 := unit_pos u.b
  unfold ratio
  generalize baseOf u.b = C at *
  generalize unitOf u.b = U at *
  generalize 2^u.k = K at *
  generalize 2^(3*u.k+3) = Q at *
  have ik : m - Z ≤ K := by omega
  generalize m - Z = n at *
  -- The two error terms are inside the margin.
  have small : 2*powers n ≤ 2*powers K := by
    unfold powers
    have := Nat.mul_le_mul ik ik
    have := Nat.mul_le_mul this ik
    omega
  have CR : (0:ℝ) < C := by exact_mod_cast B0
  have UR : (0:ℝ) < U := by exact_mod_cast U0
  have mR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have dR : (0:ℝ) < C + U*m := by positivity
  have margin : (2*(1 + n + n*n + n*n*n) + (2^(26+3*u.k+u.h) : ℕ)*C*(U*n)^4/(C+U*Z)^5 : ℝ) ≤
      u.D - 31/10*Q := by
    have rest : ((2^(26+3*u.k+u.h) : ℕ)*C*(U*n)^4/(C+U*Z)^5 : ℝ) ≤ u.D - 31/10*Q - 2*powers K := by
      have r2 : 10*(2^(26+3*u.k+u.h)*C*(U*n)^4) ≤ (10*u.D - 31*Q - 10*(2*powers K))*(C+U*Z)^5 := by
        refine Nat.le_trans ?_ (Nat.le_trans room2 ?_)
        · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ik) 4))
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ Z0) _) 5)
      have pos : (0:ℝ) < (C+U*Z)^5 := by positivity
      rw [div_le_iff₀ pos]
      have r2 : ((10*(2^(26+3*u.k+u.h)*C*(U*n)^4) : ℕ) : ℝ) ≤
          (((10*u.D - 31*Q - 10*(2*powers K))*(C+U*Z)^5 : ℕ) : ℝ) := by exact_mod_cast r2
      rw [Nat.cast_mul (10*u.D - 31*Q - 10*(2*powers K)), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)] at r2
      push_cast at r2 ⊢
      linarith
    have small : ((2*powers n : ℕ) : ℝ) ≤ ((2*powers K : ℕ) : ℝ) := by exact_mod_cast small
    unfold powers at small rest
    push_cast at small rest ⊢
    linarith
  have tay := tay.trans margin
  rw [pows] at tay
  have TR : (0:ℝ) < 2^(26+3*u.k) := by positivity
  have qT : (Q:ℝ) * 2^23 = 2^(26+3*u.k) := by exact_mod_cast pw
  -- The result on the scale of its binade.
  have GR : ((2^(u.h-24) - 1 : ℕ) : ℝ) = 2^(u.h-24) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have GR2 : ((2^(u.h-24) - 2 : ℕ) : ℝ) = 2^(u.h-24) - 2 := by
    rw [Nat.cast_sub steps]; push_cast; ring
  have low : (C:ℝ) ≤ m*(U*(2^(u.h-24) - 1)) := by
    rw [← GR]; exact_mod_cast low
  have high : (m*(U*(2^(u.h-24) - 2)) : ℝ) ≤ 2*C := by
    rw [← GR2]; exact_mod_cast high
  have l1 : 2^24 ≤ (U*m : ℝ)/(C+U*m)*2^u.h := by
    rw [hpow, div_mul_eq_mul_div, le_div_iff₀ dR]
    generalize (2:ℝ)^(u.h-24) = G at *
    nlinarith
  have l2 : (U*m : ℝ)/(C+U*m)*2^u.h ≤ 2^25 := by
    rw [hpow, div_mul_eq_mul_div, div_le_iff₀ dR]
    generalize (2:ℝ)^(u.h-24) = G at *
    nlinarith
  generalize (U*m : ℝ)/(C+U*m) = y at *
  have all := far_all (δ := 31/10/2^23) hh.2 l1 l2 (by norm_num) (fun z odd => by
    have f := far z odd
    have f : (u.D : ℝ) ≤ |((cubicAt c0 c1 c2 c3 n - z*2^(26+3*u.k) : ℤ) : ℝ)| := by
      rw [abs_int]; exact_mod_cast f
    have t := abs_add_le ((cubicAt c0 c1 c2 c3 n : ℝ) - ((2^(26+3*u.k)*2^u.h : ℕ) : ℝ)*y)
      ((y*2^u.h - z)*2^(26+3*u.k))
    rw [show (cubicAt c0 c1 c2 c3 n : ℝ) - ((2^(26+3*u.k)*2^u.h : ℕ) : ℝ)*y +
      (y*2^u.h - z)*2^(26+3*u.k) = ((cubicAt c0 c1 c2 c3 n - z*2^(26+3*u.k) : ℤ) : ℝ) by
        push_cast; ring, abs_mul, abs_of_pos TR] at t
    have : 31/10*(Q:ℝ) ≤ |y*2^u.h - z| * 2^(26+3*u.k) := by linarith
    rw [← qT] at this
    have QR : (0:ℝ) < Q := by nlinarith
    rw [div_le_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ QR
    linarith) i
  have H : (0:ℝ) < 2^u.h := by positivity
  apply le_of_mul_le_mul_right _ H
  refine le_trans ?_ all
  norm_num at l2 ⊢
  linarith

/-- The magnitude of a word in terms of its fields. -/
theorem abs_real {x : W} (h : 2^23 ≤ x.toNat % 2^31) :
    |real x| = (unitOf (x.toNat % 2^31 / 2^23) : ℝ)*(2^23 + x.toNat % 2^23 : ℕ) /
      baseOf (x.toNat % 2^31 / 2^23) := by
  unfold real
  rw [abs_div, abs_int, (val_code x).1, value_fields h, abs_of_pos (by positivity : (0:ℝ) < 2^149),
    show x.toNat % 2^31 % 2^23 = x.toNat % 2^23 by omega]
  generalize hb : x.toNat % 2^31 / 2^23 = b
  have b1 : 1 ≤ b := by omega
  unfold unitOf baseOf
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_right_comm, ← Nat.pow_add, Nat.mul_comm (2^_)]
  congr 2
  omega

theorem target {x : W} (h : 2^23 ≤ x.toNat % 2^31) :
    |real x|/(1+|real x|) = ratio (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23) := by
  rw [abs_real h]
  unfold ratio
  have := base_pos (x.toNat % 2^31 / 2^23)
  have : (0:ℝ) < baseOf (x.toNat % 2^31 / 2^23) := by exact_mod_cast this
  field_simp

theorem abs_target (t : ℝ) : |t/(1+|t|)| = |t|/(1+|t|) := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1+|t|)]

theorem target_sign (t : ℝ) (h : t ≠ 0) : (0 < t ∧ 0 < t/(1+|t|)) ∨ (t < 0 ∧ t/(1+|t|) < 0) := by
  have p : 0 < 1+|t| := by positivity
  rcases lt_or_gt_of_ne h with n | n
  · exact .inr ⟨n, div_neg_of_neg_of_pos n p⟩
  · exact .inl ⟨n, div_pos n p⟩

theorem real_sign (x : W) : (0 < real x → x.toNat < 2^31) ∧ (real x < 0 → 2^31 ≤ x.toNat) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have c := (val_code x).2
  constructor <;> intro h <;> unfold real at h
  · have h : (0:ℝ) < val x := by rwa [div_pos_iff_of_pos_right p] at h
    have h : 0 < val x := by exact_mod_cast h
    by_contra n; have := c.2 (by omega); omega
  · have h : (val x : ℝ) < 0 := by
      by_contra n; linarith [div_nonneg (not_lt.mp n) p.le]
    have h : val x < 0 := by exact_mod_cast h
    by_contra n; have := c.1 (by omega); omega

/-- A statement about the magnitude of the result, and its sign. -/
theorem rounds_of_abs {t : ℝ} {x y : W} (h : (0 < real x ∧ 0 < t) ∨ (real x < 0 ∧ t < 0))
    (sign : y.toNat / 2^31 = x.toNat / 2^31) (n : Nearest |t| (y &&& 0x7fffffff#32)) :
    Rounds t y := by
  have s := real_sign x
  have := y.isLt
  rcases h with ⟨hx, ht⟩ | ⟨hx, ht⟩
  · have := s.1 hx
    rw [abs_of_pos ht, mag_word, show y.toNat % 2^31 = y.toNat by omega, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] at n
    exact .inl ⟨ht, n⟩
  · have := s.2 hx
    rw [abs_of_neg ht] at n
    exact .inr ⟨ht, by omega, n⟩

/-- The arithmetic on an input that the sweep covers. -/
theorem arithmetic {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4c000000)
    (hard : x ∉ hardWords)
    (skip : ∀ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 → 2^23 + x.toNat % 2^23 ∉ u.skip) :
    Rounds (real x/(1+|real x|)) (as_if_softsignf_cr x) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have fa : finite (x &&& 0x7fffffff#32) := by unfold finite; rw [F_sign, F_inf, mag_eq]; omega
  have ra : real (x &&& 0x7fffffff#32) = |real x| := by
    unfold real
    rw [val_signed, mag_eq, ite_eq_right (by omega), abs_div, abs_int, (val_code x).1,
      abs_of_pos (by positivity : (0:ℝ) < 2^149), show x.toNat % 2^31 % 2^31 = x.toNat % 2^31 by omega]
    rfl
  -- The size of the input.
  have size : 1/2^25 ≤ |real x| ∧ |real x| ≤ 2^25 := by
    have p : (0:ℝ) < 2^149 := by positivity
    have v1 : value F.n 0x33000000 = 2^124 := by decide +kernel
    have v2 : value F.n 0x4c000000 = 2^174 := by decide +kernel
    have m1 : 2^124 ≤ value F.n (x.toNat % 2^31) := by rw [← v1]; exact value_le.mpr lo
    have m2 : value F.n (x.toNat % 2^31) ≤ 2^174 := by rw [← v2]; exact value_le.mpr (by omega)
    have m1 : (2:ℝ)^124 ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast m1
    have m2 : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^174 := by exact_mod_cast m2
    unfold real
    rw [abs_div, abs_int, (val_code x).1, abs_of_pos p]
    constructor
    · rw [le_div_iff₀ p]; refine le_trans (le_of_eq ?_) m1; norm_num
    · rw [div_le_iff₀ p]; refine m2.trans (le_of_eq ?_); norm_num
  have one : finite 0x3f800000#32 := by unfold finite; decide +kernel
  have r1 : real 0x3f800000#32 = 1 := by
    unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; push_cast; norm_num
  obtain ⟨od, ed⟩ := two_real one fa (by rw [r1, ra, abs_abs, abs_one]; norm_num at size ⊢; linarith)
  rw [r1, ra] at ed
  have fz : finite 0#32 := by unfold finite; decide +kernel
  have dh : |real (asif_df_2sum 0x3f800000#32 (x &&& 0x7fffffff#32)).hi - (1 + |real x|)| ≤
      1/2^23 * (1 + |real x|) := by
    have := (add_real one fa (by
      rw [r1, ra, abs_of_pos (by positivity)]; norm_num at size ⊢; linarith)).2
    rw [r1, ra] at this
    change |real (fadd _ _) - _| ≤ _
    have n := abs_near this
    rw [abs_of_pos (by positivity : 0 < 1+|real x|)] at n
    norm_num [-abs_nonneg] at this n ⊢; linarith
  have dh := abs_le.mp dh
  obtain ⟨ov, ev⟩ := df_div_real (z := 0#32) fx fz (by decide +kernel) od
    (by norm_num at dh size ⊢; linarith) (by norm_num at dh size ⊢; linarith)
    (by norm_num at size ⊢; linarith) (by norm_num at size ⊢; linarith)
  rw [ordinary lo hi hard]
  change |_ * dv (core x) - _| ≤ _ at ev
  change Ok (core x) at ov
  rw [ed] at ev
  generalize core x = V at *
  have D : 0 < 1 + |real x| := by positivity
  have x0 : real x ≠ 0 := by intro z; rw [z, abs_zero] at size; norm_num at size
  have y0 : 0 < |real x|/(1+|real x|) := div_pos (abs_pos.mpr x0) D
  -- The relative error of the pair.
  have err : |dv V - real x/(1+|real x|)| ≤ (3/2^48 + 1/2^54) * (|real x|/(1+|real x|)) := by
    rw [← mul_div_assoc, le_div_iff₀ D, ← abs_of_pos D, ← abs_mul, abs_of_pos D]
    refine le_trans (le_of_eq (congrArg abs ?_)) ev
    field_simp
  have lt : |dv V - real x/(1+|real x|)| < 31/10/2^48 * (|real x|/(1+|real x|)) := by
    refine lt_of_le_of_lt err (mul_lt_mul_of_pos_right (by norm_num) y0)
  have ne : dv V ≠ 0 := by
    intro z
    rw [z, zero_sub, abs_neg, abs_target] at lt
    norm_num at lt; linarith
  refine rounds_far (nearest_sum ov.hi ov.lo ne) lt (fun i => ?_) ?_
  · rw [abs_target, target (by omega)]
    exact separated (by omega) (by omega) (by omega) (by omega) skip i
  · rw [abs_target]; norm_num; linarith

theorem listed {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4c000000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip) :
    Rounds (real x/(1+|real x|)) (as_if_softsignf_cr x) := by
  have b := point_of lo hi h
  dsimp only at b
  unfold between at b
  dsimp only at b
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq,
    Nat.blt_eq, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq] at b
  obtain ⟨⟨⟨⟨s, w0⟩, w1⟩, l⟩, r⟩ := b
  have x0 : real x ≠ 0 := by
    intro z
    have e := abs_real (x := x) (by omega)
    rw [z, abs_zero] at e
    have := base_pos (x.toNat % 2^31 / 2^23)
    have := unit_pos (x.toNat % 2^31 / 2^23)
    have : (0:ℝ) < (unitOf (x.toNat % 2^31 / 2^23) : ℝ)*(2^23 + x.toNat % 2^23 : ℕ) /
      baseOf (x.toNat % 2^31 / 2^23) := by positivity
    linarith
  refine rounds_of_abs (x := x) (target_sign _ x0) ?_ ?_
  · rw [s]
    have := x.isLt
    by_cases g : 2^31 ≤ x.toNat
    · rw [ite_eq_left (decide_eq_true g)]; omega
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact g)]; omega
  · have := base_pos (x.toNat % 2^31 / 2^23)
    have n := nearest_between (w := as_if_softsignf_cr x &&& 0x7fffffff#32) (Nat.add_pos_left this _)
      (by rw [mag_eq]; exact w0) (by rw [mag_eq]; exact w1) (by rw [mag_eq]; exact l)
      (by rw [mag_eq]; exact r)
    rw [abs_target, target (by omega)]
    convert n using 1
    unfold ratio; push_cast; ring

/-- The branches at both ends return a word whose value is close enough. -/
theorem ends {x y : W} {c : ℕ} (x0 : real x ≠ 0) (c0 : 0 < c) (c1 : c < 0x7f800000)
    (sign : y.toNat / 2^31 = x.toNat / 2^31) (mag : y.toNat % 2^31 = c)
    (near : |(|real x|/(1+|real x|)) - (value F.n c : ℝ)/2^149| < 1/2^25 * ((value F.n c : ℝ)/2^149)) :
    Rounds (real x/(1+|real x|)) y := by
  refine rounds_of_abs (x := x) (target_sign _ x0) sign ?_
  rw [mag_word, mag, abs_target]
  exact nearest_close c0 c1 near

/-- **`as_if_softsignf_cr` is correctly rounded.** For every finite input, normal or subnormal, the
result is the binary32 number nearest to the real number `x/(1+|x|)`, ties to even. A zero gives
the same zero. -/
theorem _root_.AsIfReal.softsignf_correct {x : W} (fx : finite x) :
    (real x = 0 ∧ as_if_softsignf_cr x = x) ∨
      Rounds (real x/(1+|real x|)) (as_if_softsignf_cr x) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have mag : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_int, (val_code x).1, abs_of_pos p]
  by_cases x0 : real x = 0
  · left
    refine ⟨x0, of_small ?_⟩
    have z : value F.n (x.toNat % 2^31) = 0 := by
      rw [x0, abs_zero, eq_comm, div_eq_zero_iff] at mag
      exact_mod_cast mag.resolve_right p.ne'
    by_contra n
    have := value_le.mpr (show 1 ≤ x.toNat % 2^31 by omega)
    rw [z, show value F.n 1 = 1 by decide +kernel] at this
    omega
  right
  by_cases small : x.toNat % 2^31 < 0x33000000
  · rw [of_small small]
    refine ends x0 (c := x.toNat % 2^31) ?_ fin rfl rfl ?_
    · by_contra n
      rw [show x.toNat % 2^31 = 0 by omega, show value F.n 0 = 0 by decide +kernel] at mag
      exact x0 (abs_eq_zero.mp (by rw [mag]; simp))
    · rw [← mag]
      have lt : |real x| < 1/2^25 := by
        have v : value F.n (x.toNat % 2^31) < 2^124 := by
          rw [← show value F.n 0x33000000 = 2^124 by decide +kernel]; exact value_strict small
        have v : (value F.n (x.toNat % 2^31) : ℝ) < 2^124 := by exact_mod_cast v
        rw [mag, div_lt_iff₀ p]; refine lt_of_lt_of_eq v ?_; norm_num
      have a0 : 0 < |real x| := abs_pos.mpr x0
      generalize |real x| = t at *
      rw [show t/(1+t) - t = -(t*(t/(1+t))) by field_simp; ring, abs_neg,
        abs_of_pos (by positivity), mul_comm (1/2^25)]
      refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ lt) a0
      exact div_le_self a0.le (by linarith)
  by_cases large : 0x4c000000 ≤ x.toNat % 2^31
  · rw [of_large large fin]
    have y : ((x &&& 0x80000000#32) ||| 0x3f800000#32).toNat = x.toNat / 2^31 * 2^31 + 0x3f800000 := by
      rw [BitVec.toNat_or, sign_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by decide)]
      rfl
    have lx := x.isLt
    refine ends x0 (c := 0x3f800000) (by decide) (by decide) (by rw [y]; omega) (by rw [y]; omega) ?_
    have ge : 2^25 ≤ |real x| := by
      have v : 2^174 ≤ value F.n (x.toNat % 2^31) := by
        rw [← show value F.n 0x4c000000 = 2^174 by decide +kernel]; exact value_le.mpr large
      have v : (2:ℝ)^174 ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast v
      rw [mag, le_div_iff₀ p]; refine le_trans (le_of_eq ?_) v; norm_num
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat,
      div_self p.ne']
    generalize |real x| = t at *
    have t0 : (0:ℝ) < 1+t := by norm_num at ge; linarith
    rw [show t/(1+t) - 1 = -(1/(1+t)) by field_simp; ring, abs_neg, abs_of_pos (by positivity),
      mul_one]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · exact listed (by omega) (by omega) h
  · push Not at h
    exact arithmetic (by omega) (by omega) h.1 h.2

/-- The remaining inputs: an infinity gives `1` with its sign, and a NaN gives a NaN. -/
theorem _root_.AsIfReal.softsignf_special : as_if_softsignf_cr 0x7f800000#32 = 0x3f800000#32 ∧
    as_if_softsignf_cr 0xff800000#32 = 0xbf800000#32 ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_softsignf_cr x).toNat % 2^31 := by
  refine ⟨of_infinity.1, of_infinity.2, fun x h => ?_⟩
  rw [of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel


end AsIfReal.Softsign
