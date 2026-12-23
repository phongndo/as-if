import AsIfReal.Math64.Exact

/-!
Sums and products of double-doubles, with relative errors. A double-double is an unevaluated sum of
two words. `Low κ x` says that both words of `x` are finite and the low word is at most `κ` times
the high one. FastTwoSum leaves `κ = 2^-53`. The operations below do not renormalize: each theorem
says for which `κ` the result is `Low κ` again, and `ddNorm` brings it back to `2^-53` without an
error. `u` in the comments is `2^-53`.

The definitions follow the usual C code, given with each. A C function with the same operations is
the same Lean term, so the theorems apply to it by `rfl`.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x y : Sdd} {a b : W64} {κ C : ℝ}

/-- Finite words, and a low word of at most `κ` times the high one. -/
def Low (κ : ℝ) (x : Sdd) : Prop := finiteDD x ∧ |real64 x.lo| ≤ κ * |real64 x.hi|

/-- `s = fast_two_sum(x.hi, x.lo)`. -/
def ddNorm (x : Sdd) : Sdd := asif_m64_fast_two_sum x.hi x.lo

/-- `s = two_sum(x.hi, a); {s.hi, s.lo + x.lo}`. -/
def ddAddD (x : Sdd) (a : W64) : Sdd :=
  let s := asif_m64_two_sum x.hi a
  ⟨s.hi, dadd s.lo x.lo⟩

/-- `s = fast_two_sum(a, x.hi); {s.hi, s.lo + x.lo}`, for a leading word `a`. -/
def ddFastAddD (a : W64) (x : Sdd) : Sdd :=
  let s := asif_m64_fast_two_sum a x.hi
  ⟨s.hi, dadd s.lo x.lo⟩

/-- `s = two_sum(x.hi, y.hi); {s.hi, s.lo + (x.lo + y.lo)}`. -/
def ddAdd (x y : Sdd) : Sdd :=
  let s := asif_m64_two_sum x.hi y.hi
  ⟨s.hi, dadd s.lo (dadd x.lo y.lo)⟩

/-- `s = fast_two_sum(x.hi, y.hi); {s.hi, s.lo + (x.lo + y.lo)}`, for a leading `x`. -/
def ddFastAdd (x y : Sdd) : Sdd :=
  let s := asif_m64_fast_two_sum x.hi y.hi
  ⟨s.hi, dadd s.lo (dadd x.lo y.lo)⟩

/-- `p = two_prod(x.hi, a); {p.hi, fma(x.lo, a, p.lo)}`. -/
def ddMulD (x : Sdd) (a : W64) : Sdd :=
  let p := asif_m64_two_prod x.hi a
  ⟨p.hi, dfma x.lo a p.lo⟩

/-- `p = two_prod(x.hi, y.hi); {p.hi, fma(x.hi, y.lo, fma(x.lo, y.hi, p.lo))}`. -/
def ddMul (x y : Sdd) : Sdd :=
  let p := asif_m64_two_prod x.hi y.hi
  ⟨p.hi, dfma x.hi y.lo (dfma x.lo y.hi p.lo)⟩

private theorem tiny_one : tiny ≤ 1 := by simpa using tiny_le (k := 0) (by norm_num)

/-- A product that is no smaller than `2^-900` hides every underflow. -/
private theorem tiny_part {P : ℝ} (h : (2:ℝ)^(-900:ℤ) ≤ P) : tiny ≤ P/2^150 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  rw [tiny, show 1075 = 1025+50 from rfl, zpow_neg, show (900:ℤ) = (900:ℕ) from rfl, zpow_natCast,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem tri (p q : ℝ) : |p + q| ≤ |p| + |q| := abs_add_le p q

/-- What a word of a sum or product may be, given its exact value and the error. -/
private theorem near_le {w v e : ℝ} (h : |w - v| ≤ e) : |w| ≤ |v| + e ∧ |v| ≤ |w| + e := by
  have a := abs_sub_abs_le_abs_sub w v
  have b := abs_sub_abs_le_abs_sub v w
  rw [abs_sub_comm v w] at b
  constructor <;> linarith

/-! Normalization. -/

/-- The high word of a sum is at least `2^53` times its error. -/
private theorem sum_low (ha : finite a) (hb : finite b) (ra : |real64 a + real64 b| ≤ 2^1023)
    {r : Sdd} (h : r.hi = dadd a b) (e : realDD r = real64 a + real64 b) :
    |real64 r.lo| ≤ 1/2^53 * |real64 r.hi| := by
  have d := dadd_rounded ha hb
  have g := d.error_int_result (d.finite ra) (n := Float64.val a + Float64.val b) (by
    rw [real64, real64, Int.cast_add, add_div])
  rw [← h] at g
  rw [show real64 r.lo = -(real64 r.hi - (real64 a + real64 b)) by rw [← e, realDD]; ring, abs_neg]
  linarith

/-- **TwoSum and FastTwoSum give a low word of at most `u` times the high one.** -/
theorem two_sum_low (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1020)
    (rb : |real64 b| ≤ 2^1020) : Low (1/2^53) (asif_m64_two_sum a b) := by
  obtain ⟨f, h, e, -⟩ := two_sum ha hb ra rb
  exact ⟨f, sum_low ha hb ((add_abs ra rb).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h e⟩

theorem fast_two_sum_low (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1020)
    (rb : |real64 b| ≤ 2^1020) (order : |real64 b| ≤ |real64 a| ∨ real64 a = 0) :
    Low (1/2^53) (asif_m64_fast_two_sum a b) := by
  obtain ⟨f, h, e, -⟩ := fast_two_sum ha hb ra rb order
  exact ⟨f, sum_low ha hb ((add_abs ra rb).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h e⟩

/-- **Normalization is exact** when the low word is not the larger one. -/
theorem ddNorm_spec (h : Low κ x) (k : κ ≤ 1) (r : |real64 x.hi| ≤ 2^1020) :
    Low (1/2^53) (ddNorm x) ∧ realDD (ddNorm x) = realDD x := by
  have le : |real64 x.lo| ≤ |real64 x.hi| :=
    h.2.trans (mul_le_of_le_one_left (abs_nonneg _) k)
  exact ⟨fast_two_sum_low h.1.1 h.1.2 r (le.trans r) (.inl le),
    (fast_two_sum h.1.1 h.1.2 r (le.trans r) (.inl le)).2.2.1⟩

/-- The value of a double-double is close to its high word. -/
theorem Low.near (h : Low κ x) : |realDD x| ≤ (1+κ) * |real64 x.hi| ∧
    (1-κ) * |real64 x.hi| ≤ |realDD x| := by
  have := near_le (w := realDD x) (v := real64 x.hi) (e := κ * |real64 x.hi|) (by
    rw [realDD, add_sub_cancel_left]; exact h.2)
  constructor <;> linarith

theorem Low.mono {ν : ℝ} (h : Low κ x) (le : κ ≤ ν) : Low ν x :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

/-! Sums, with the errors in terms of the words. -/

private theorem widen {v : ℝ} (h : |v| ≤ 2^1000 + 2^1000) : |v| ≤ 2^1023 := by
  refine h.trans ?_
  rw [← two_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem big : (2:ℝ)^1000 ≤ 2^1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- What both sums do with the words of the operands. -/
private structure Head (s : Sdd) (a b : W64) : Prop where
  fin : finiteDD s
  hi : s.hi = dadd a b
  sum : realDD s = real64 a + real64 b
  lo : |real64 s.lo| ≤ |real64 a + real64 b|/2^53
  err : |real64 s.hi - (real64 a + real64 b)| ≤ |real64 a + real64 b|/2^53

private theorem head (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1000)
    (rb : |real64 b| ≤ 2^1000) : Head (asif_m64_two_sum a b) a b := by
  obtain ⟨f, h, e, l⟩ := two_sum ha hb (ra.trans big) (rb.trans big)
  exact ⟨f, h, e, l, h ▸ (dadd_spec ha hb (widen ((tri _ _).trans (add_le_add ra rb)))).2⟩

private theorem fast_head (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1000)
    (rb : |real64 b| ≤ 2^1000) (o : |real64 b| ≤ |real64 a| ∨ real64 a = 0) :
    Head (asif_m64_fast_two_sum a b) a b := by
  obtain ⟨f, h, e, l⟩ := fast_two_sum ha hb (ra.trans big) (rb.trans big) o
  exact ⟨f, h, e, l, h ▸ (dadd_spec ha hb (widen ((tri _ _).trans (add_le_add ra rb)))).2⟩

/-- A word `l` near `v` added to the low part. -/
private theorem Head.tail {s : Sdd} {l : W64} {v d L : ℝ} (h : Head s a b)
    (ra : |real64 a| ≤ 2^1000) (rb : |real64 b| ≤ 2^1000) (hl : finite l)
    (near : |real64 l - v| ≤ d) (le : |real64 l| ≤ L) (rl : L ≤ 2^1000) :
    finiteDD ⟨s.hi, dadd s.lo l⟩ ∧
      |realDD ⟨s.hi, dadd s.lo l⟩ - (real64 a + real64 b + v)| ≤
        d + (|real64 a + real64 b|/2^53 + L)/2^53 ∧
      |real64 (dadd s.lo l)| ≤ (1 + 1/2^53)*(|real64 a + real64 b|/2^53 + L) := by
  have t : |real64 s.lo + real64 l| ≤ |real64 a + real64 b|/2^53 + L :=
    (tri _ _).trans (add_le_add h.lo le)
  have r : |real64 a + real64 b|/2^53 ≤ 2^1000 := by
    have := (tri (real64 a) (real64 b)).trans (add_le_add ra rb)
    have : (0:ℝ) < 2^1000 := by positivity
    generalize (2:ℝ)^1000 = R at *
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨f, e⟩ := dadd_spec h.fin.2 hl (widen (t.trans (add_le_add r rl)))
  have e' := e.trans (div_le_div_of_nonneg_right t (by positivity))
  refine ⟨⟨h.fin.1, f⟩, ?_, by have := (near_le e').1; linarith⟩
  have sum := h.sum
  unfold realDD at sum ⊢
  dsimp only
  rw [show real64 s.hi + real64 (dadd s.lo l) - (real64 a + real64 b + v) =
    (real64 (dadd s.lo l) - (real64 s.lo + real64 l)) + (real64 l - v) by linarith]
  exact (tri _ _).trans (by linarith)

private theorem Head.add_d {s : Sdd} (h : Head s a b) (ra : |real64 a| ≤ 2^1000)
    (rb : |real64 b| ≤ 2^1000) {l : W64} (hl : finite l) (rl : |real64 l| ≤ 2^1000) :
    finiteDD ⟨s.hi, dadd s.lo l⟩ ∧
      |realDD ⟨s.hi, dadd s.lo l⟩ - (real64 a + real64 b + real64 l)| ≤
        (|real64 a + real64 b|/2^53 + |real64 l|)/2^53 ∧
      |real64 (dadd s.lo l)| ≤ (1 + 1/2^53)*(|real64 a + real64 b|/2^53 + |real64 l|) := by
  have := h.tail ra rb hl (v := real64 l) (d := 0) (by simp) le_rfl rl
  rwa [zero_add] at this

/-- **Double-double plus double.** No hypothesis relates the operands: the error is small against
`|x.hi + a|` and `|x.lo|`, but not against the sum when that cancels. -/
theorem ddAddD_error (hx : finiteDD x) (ha : finite a) (rx : |real64 x.hi| ≤ 2^1000)
    (rl : |real64 x.lo| ≤ 2^1000) (ra : |real64 a| ≤ 2^1000) :
    let r := ddAddD x a
    finiteDD r ∧ |realDD r - (realDD x + real64 a)| ≤
        (|real64 x.hi + real64 a|/2^53 + |real64 x.lo|)/2^53 ∧
      |real64 r.lo| ≤ (1 + 1/2^53)*(|real64 x.hi + real64 a|/2^53 + |real64 x.lo|) := by
  obtain ⟨f, e, l⟩ := (head hx.1 ha rx ra).add_d rx ra hx.2 rl
  refine ⟨f, ?_, l⟩
  rwa [show realDD x + real64 a = real64 x.hi + real64 a + real64 x.lo by unfold realDD; ring]

/-- **A leading double plus a double-double.** -/
theorem ddFastAddD_error (ha : finite a) (hx : finiteDD x) (ra : |real64 a| ≤ 2^1000)
    (rx : |real64 x.hi| ≤ 2^1000) (rl : |real64 x.lo| ≤ 2^1000)
    (order : |real64 x.hi| ≤ |real64 a| ∨ real64 a = 0) :
    let r := ddFastAddD a x
    finiteDD r ∧ |realDD r - (real64 a + realDD x)| ≤
        (|real64 a + real64 x.hi|/2^53 + |real64 x.lo|)/2^53 ∧
      |real64 r.lo| ≤ (1 + 1/2^53)*(|real64 a + real64 x.hi|/2^53 + |real64 x.lo|) := by
  obtain ⟨f, e, l⟩ := (fast_head ha hx.1 ra rx order).add_d ra rx hx.2 rl
  refine ⟨f, ?_, l⟩
  rwa [show real64 a + realDD x = real64 a + real64 x.hi + real64 x.lo by unfold realDD; ring]

private theorem Head.add {s : Sdd} (hx : finiteDD x) (hy : finiteDD y) (h : Head s x.hi y.hi)
    (rx : |real64 x.hi| ≤ 2^1000) (ry : |real64 y.hi| ≤ 2^1000)
    (rl : |real64 x.lo + real64 y.lo| ≤ 2^999) :
    finiteDD ⟨s.hi, dadd s.lo (dadd x.lo y.lo)⟩ ∧
      |realDD ⟨s.hi, dadd s.lo (dadd x.lo y.lo)⟩ - (realDD x + realDD y)| ≤
        (|real64 x.hi + real64 y.hi|/2^53 + (2 + 1/2^53)*|real64 x.lo + real64 y.lo|)/2^53 ∧
      |real64 (dadd s.lo (dadd x.lo y.lo))| ≤ (1 + 1/2^53)*(|real64 x.hi + real64 y.hi|/2^53 +
        (1 + 1/2^53)*|real64 x.lo + real64 y.lo|) := by
  obtain ⟨f, e⟩ := dadd_spec hx.2 hy.2 (rl.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have m := (near_le e).1
  have p := abs_nonneg (real64 x.lo + real64 y.lo)
  have := h.tail rx ry f e (L := (1 + 1/2^53)*|real64 x.lo + real64 y.lo|) (by linarith) (by
    rw [show (2:ℝ)^1000 = 2*2^999 by rw [← pow_succ']]
    generalize (2:ℝ)^999 = R at *
    linarith)
  refine ⟨this.1, ?_, this.2.2⟩
  rw [show realDD x + realDD y = real64 x.hi + real64 y.hi + (real64 x.lo + real64 y.lo) by
    unfold realDD; ring]
  exact this.2.1.trans (by linarith)

/-- **Double-double plus double-double**, without the second TwoSum that a cancelling sum needs for
a relative error. -/
theorem ddAdd_error (hx : finiteDD x) (hy : finiteDD y) (rx : |real64 x.hi| ≤ 2^1000)
    (ry : |real64 y.hi| ≤ 2^1000) (rl : |real64 x.lo + real64 y.lo| ≤ 2^999) :
    let r := ddAdd x y
    finiteDD r ∧ |realDD r - (realDD x + realDD y)| ≤
        (|real64 x.hi + real64 y.hi|/2^53 + (2 + 1/2^53)*|real64 x.lo + real64 y.lo|)/2^53 ∧
      |real64 r.lo| ≤ (1 + 1/2^53)*(|real64 x.hi + real64 y.hi|/2^53 +
        (1 + 1/2^53)*|real64 x.lo + real64 y.lo|) :=
  Head.add hx hy (head hx.1 hy.1 rx ry) rx ry rl

theorem ddFastAdd_error (hx : finiteDD x) (hy : finiteDD y) (rx : |real64 x.hi| ≤ 2^1000)
    (ry : |real64 y.hi| ≤ 2^1000) (rl : |real64 x.lo + real64 y.lo| ≤ 2^999)
    (order : |real64 y.hi| ≤ |real64 x.hi| ∨ real64 x.hi = 0) :
    let r := ddFastAdd x y
    finiteDD r ∧ |realDD r - (realDD x + realDD y)| ≤
        (|real64 x.hi + real64 y.hi|/2^53 + (2 + 1/2^53)*|real64 x.lo + real64 y.lo|)/2^53 ∧
      |real64 r.lo| ≤ (1 + 1/2^53)*(|real64 x.hi + real64 y.hi|/2^53 +
        (1 + 1/2^53)*|real64 x.lo + real64 y.lo|) :=
  Head.add hx hy (fast_head hx.1 hy.1 rx ry order) rx ry rl

/-! Sums, with relative errors. `C` measures cancellation: it is 1 for operands of one sign. -/

/-- From an error against the high word to one against the sum. -/
private theorem relative {S V H E l c m q : ℝ} (S0 : 0 ≤ S) (q0 : 0 ≤ q) (c0 : 0 ≤ c) (m0 : m ≤ 1/2^21)
    (hV : S - m*S ≤ V) (hH : S ≤ H + S/2^53) (hE : E ≤ (1+1/2^30)*c*S)
    (hl : l ≤ (1+1/2^30)*q*S) :
    E ≤ (1+1/2^20)*c*V ∧ l ≤ (1+1/2^20)*q*H := by
  have a : m*S ≤ 1/2^21*S := mul_le_mul_of_nonneg_right m0 S0
  have v : S ≤ (1+1/2^20-1/2^29)*V := by linarith
  have h : S ≤ (1+1/2^20-1/2^29)*H := by linarith
  have V0 : 0 ≤ V := by linarith
  have H0 : 0 ≤ H := by linarith
  have e1 := mul_le_mul_of_nonneg_left v c0
  have e2 := mul_le_mul_of_nonneg_left h q0
  have p1 := mul_nonneg c0 V0
  have p2 := mul_nonneg q0 H0
  constructor <;> linarith

private theorem Head.hi_le {s : Sdd} (h : Head s a b) :
    |real64 a + real64 b| ≤ |real64 s.hi| + |real64 a + real64 b|/2^53 := (near_le h.err).2

private theorem Head.rel_d {s : Sdd} (h : Head s a b) (ra : |real64 a| ≤ 2^1000)
    (rb : |real64 b| ≤ 2^1000) {l : W64} (hl : finite l) {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1/2^21)
    (le : |real64 l| ≤ m*|real64 a + real64 b|) :
    Low ((1+1/2^20)*(1/2^53 + m)) ⟨s.hi, dadd s.lo l⟩ ∧
      |realDD ⟨s.hi, dadd s.lo l⟩ - (real64 a + real64 b + real64 l)| ≤
        (1+1/2^20)*((1/2^53 + m)/2^53) * |real64 a + real64 b + real64 l| := by
  have S0 := abs_nonneg (real64 a + real64 b)
  have r := (tri (real64 a) (real64 b)).trans (add_le_add ra rb)
  have mS := mul_le_mul_of_nonneg_right m1 S0
  have mS0 := mul_nonneg m0 S0
  obtain ⟨f, e, k⟩ := h.add_d ra rb hl (by
    have : (0:ℝ) < 2^1000 := by positivity
    generalize (2:ℝ)^1000 = R at *
    linarith)
  have V := (near_le (w := real64 a + real64 b + real64 l) (v := real64 a + real64 b)
    (e := m*|real64 a + real64 b|) (by rwa [add_sub_cancel_left])).2
  have := relative (H := |real64 s.hi|) (c := (1/2^53 + m)/2^53) (q := 1/2^53 + m) S0
    (by positivity) (by positivity) m1 (sub_le_iff_le_add.mpr V) h.hi_le
    (e.trans (by linarith)) (k.trans (by linarith))
  exact ⟨⟨f, this.2⟩, this.1⟩

/-- **The relative error of double-double plus double.** With `κ = u` and no cancellation it is
`2u²`, and `r.lo` is at most `2u` times `r.hi`. -/
theorem ddAddD_spec (hx : Low κ x) (ha : finite a) (rx : |real64 x.hi| ≤ 2^1000)
    (ra : |real64 a| ≤ 2^1000) (κ0 : 0 ≤ κ) (C0 : 0 ≤ C) (small : κ*C ≤ 1/2^21)
    (far : |real64 x.hi| ≤ C*|real64 x.hi + real64 a|) :
    let r := ddAddD x a
    Low ((1+1/2^20)*(1/2^53 + κ*C)) r ∧ |realDD r - (realDD x + real64 a)| ≤
      (1+1/2^20)*((1/2^53 + κ*C)/2^53) * |realDD x + real64 a| := by
  rw [show realDD x + real64 a = real64 x.hi + real64 a + real64 x.lo by unfold realDD; ring]
  exact (head hx.1.1 ha rx ra).rel_d rx ra hx.1.2 (mul_nonneg κ0 C0) small
    (hx.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left far κ0))

theorem ddFastAddD_spec (ha : finite a) (hx : Low κ x) (ra : |real64 a| ≤ 2^1000)
    (rx : |real64 x.hi| ≤ 2^1000) (order : |real64 x.hi| ≤ |real64 a| ∨ real64 a = 0)
    (κ0 : 0 ≤ κ) (C0 : 0 ≤ C) (small : κ*C ≤ 1/2^21)
    (far : |real64 x.hi| ≤ C*|real64 a + real64 x.hi|) :
    let r := ddFastAddD a x
    Low ((1+1/2^20)*(1/2^53 + κ*C)) r ∧ |realDD r - (real64 a + realDD x)| ≤
      (1+1/2^20)*((1/2^53 + κ*C)/2^53) * |real64 a + realDD x| := by
  rw [show real64 a + realDD x = real64 a + real64 x.hi + real64 x.lo by unfold realDD; ring]
  exact (fast_head ha hx.1.1 ra rx order).rel_d ra rx hx.1.2 (mul_nonneg κ0 C0) small
    (hx.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left far κ0))

private theorem Head.rel {s : Sdd} (hx : Low κ x) (hy : Low κ y) (h : Head s x.hi y.hi)
    (rx : |real64 x.hi| ≤ 2^1000) (ry : |real64 y.hi| ≤ 2^1000) (κ0 : 0 ≤ κ) (C0 : 0 ≤ C)
    (small : κ*C ≤ 1/2^21)
    (far : |real64 x.hi| + |real64 y.hi| ≤ C*|real64 x.hi + real64 y.hi|) :
    Low ((1+1/2^20)*(1/2^53 + κ*C)) ⟨s.hi, dadd s.lo (dadd x.lo y.lo)⟩ ∧
      |realDD ⟨s.hi, dadd s.lo (dadd x.lo y.lo)⟩ - (realDD x + realDD y)| ≤
        (1+1/2^20)*((1/2^53 + 2*(κ*C))/2^53) * |realDD x + realDD y| := by
  have S0 := abs_nonneg (real64 x.hi + real64 y.hi)
  have m0 := mul_nonneg κ0 C0
  have mS0 := mul_nonneg m0 S0
  have mS := mul_le_mul_of_nonneg_right small S0
  have le : |real64 x.lo + real64 y.lo| ≤ κ*C*|real64 x.hi + real64 y.hi| := by
    refine (tri _ _).trans ((add_le_add hx.2 hy.2).trans ?_)
    rw [← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left far κ0
  have r := (tri (real64 x.hi) (real64 y.hi)).trans (add_le_add rx ry)
  obtain ⟨f, e, k⟩ := Head.add hx.1 hy.1 h rx ry (by
    have t : (2:ℝ)^1000 = 2*2^999 := by rw [← pow_succ']
    have : (0:ℝ) < 2^999 := by positivity
    rw [t] at r
    generalize (2:ℝ)^999 = R at *
    linarith)
  have V := (near_le (w := realDD x + realDD y) (v := real64 x.hi + real64 y.hi)
    (e := κ*C*|real64 x.hi + real64 y.hi|) (by
      rwa [show realDD x + realDD y - (real64 x.hi + real64 y.hi) = real64 x.lo + real64 y.lo by
        unfold realDD; ring])).2
  have := relative (H := |real64 s.hi|) (c := (1/2^53 + 2*(κ*C))/2^53) (q := 1/2^53 + κ*C) S0
    (by positivity) (by positivity) small (sub_le_iff_le_add.mpr V) h.hi_le
    (e.trans (by linarith)) (k.trans (by linarith))
  exact ⟨⟨f, this.2⟩, this.1⟩

/-- **The relative error of double-double plus double-double.** With `κ = u` it is `3u²` for
operands of one sign, where `C = 1`. -/
theorem ddAdd_spec (hx : Low κ x) (hy : Low κ y) (rx : |real64 x.hi| ≤ 2^1000)
    (ry : |real64 y.hi| ≤ 2^1000) (κ0 : 0 ≤ κ) (C0 : 0 ≤ C) (small : κ*C ≤ 1/2^21)
    (far : |real64 x.hi| + |real64 y.hi| ≤ C*|real64 x.hi + real64 y.hi|) :
    let r := ddAdd x y
    Low ((1+1/2^20)*(1/2^53 + κ*C)) r ∧ |realDD r - (realDD x + realDD y)| ≤
      (1+1/2^20)*((1/2^53 + 2*(κ*C))/2^53) * |realDD x + realDD y| :=
  Head.rel hx hy (head hx.1.1 hy.1.1 rx ry) rx ry κ0 C0 small far

theorem ddFastAdd_spec (hx : Low κ x) (hy : Low κ y) (rx : |real64 x.hi| ≤ 2^1000)
    (ry : |real64 y.hi| ≤ 2^1000) (order : |real64 y.hi| ≤ |real64 x.hi| ∨ real64 x.hi = 0)
    (κ0 : 0 ≤ κ) (C0 : 0 ≤ C) (small : κ*C ≤ 1/2^21)
    (far : |real64 x.hi| + |real64 y.hi| ≤ C*|real64 x.hi + real64 y.hi|) :
    let r := ddFastAdd x y
    Low ((1+1/2^20)*(1/2^53 + κ*C)) r ∧ |realDD r - (realDD x + realDD y)| ≤
      (1+1/2^20)*((1/2^53 + 2*(κ*C))/2^53) * |realDD x + realDD y| :=
  Head.rel hx hy (fast_head hx.1.1 hy.1.1 rx ry order) rx ry κ0 C0 small far

/-- Operands of one sign do not cancel. -/
theorem far_same_sign {p q : ℝ} (h : 0 ≤ p*q) : |p| + |q| ≤ 1*|p + q| := by
  rw [one_mul, abs_add_eq_add_abs_iff p q |>.mpr]
  rcases mul_nonneg_iff.mp h with h | h
  exacts [.inl h, .inr h]

/-- A first operand that is `k` times as large does not cancel either. -/
theorem far_larger {p q k : ℝ} (k1 : 1 < k) (h : k*|q| ≤ |p|) :
    |p| + |q| ≤ (k+1)/(k-1)*|p + q| := by
  have t : |p| - |q| ≤ |p + q| := by
    have := abs_sub_abs_le_abs_sub p (-q)
    rwa [abs_neg, sub_neg_eq_add] at this
  have d : 0 < k - 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ d]
  have := mul_le_mul_of_nonneg_left t (show 0 ≤ k+1 by linarith)
  linarith

/-! Products, with the errors in terms of the words. -/

/-- One fused operation in a wide range. -/
private theorem fma_near {c d : W64} {P Q : ℝ} (hc : finite c) (hd : finite d) (ha : finite a)
    (p : |real64 c * real64 d| ≤ P) (q : |real64 a| ≤ Q) (rP : P ≤ 2^1002) (rQ : Q ≤ 2^1002) :
    finite (dfma c d a) ∧
      |real64 (dfma c d a) - (real64 c * real64 d + real64 a)| ≤ (P+Q)/2^53 + tiny ∧
      |real64 (dfma c d a)| ≤ (1+1/2^53)*(P+Q) + tiny := by
  have t := (tri (real64 c * real64 d) (real64 a)).trans (add_le_add p q)
  have r : P + Q ≤ 2^1023 := by
    refine (add_le_add rP rQ).trans ?_
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := dfma_spec hc hd ha (t.trans r)
  have e' := e.trans (add_le_add_left (div_le_div_of_nonneg_right t (by positivity)) tiny)
  exact ⟨f, e', by have := (near_le e').1; linarith⟩

/-- **Double-double times double.** -/
theorem ddMulD_error (hx : finiteDD x) (ha : finite a) (rh : |real64 x.hi * real64 a| ≤ 2^1000)
    (rl : |real64 x.lo * real64 a| ≤ 2^1000) :
    let r := ddMulD x a
    finiteDD r ∧ |realDD r - realDD x * real64 a| ≤
        (|real64 x.lo * real64 a| + |real64 x.hi * real64 a|/2^53)/2^53 + 3*tiny ∧
      |real64 r.lo| ≤
        (1+1/2^53)*(|real64 x.lo * real64 a| + |real64 x.hi * real64 a|/2^53) + 4*tiny := by
  have t0 := tiny_pos
  have t1 := tiny_one
  obtain ⟨fp, hp, ep, lp⟩ := two_prod hx.1 ha
    (rh.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have w : (2:ℝ)^1000 + 2^1000 + 2 ≤ 2^1002 := by
    have : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num)
    rw [show (1002:ℕ) = 1000 + 2 from rfl, pow_add]
    linarith
  have one : (0:ℝ) < 2^1000 := by positivity
  obtain ⟨f, e, l⟩ := fma_near (P := |real64 x.lo * real64 a|)
    (Q := |real64 x.hi * real64 a|/2^53 + 2*tiny) hx.2 ha fp.2 le_rfl lp
    (by generalize (2:ℝ)^1000 = R at *; linarith)
    (by have := abs_nonneg (real64 x.hi * real64 a); generalize (2:ℝ)^1000 = R at *; linarith)
  refine ⟨⟨fp.1, f⟩, ?_, l.trans (by linarith)⟩
  rw [show realDD (ddMulD x a) - realDD x * real64 a =
    (real64 (dfma x.lo a (asif_m64_two_prod x.hi a).lo) -
      (real64 x.lo * real64 a + real64 (asif_m64_two_prod x.hi a).lo)) +
    (realDD (asif_m64_two_prod x.hi a) - real64 x.hi * real64 a) by
      unfold realDD ddMulD; dsimp only; ring]
  exact (tri _ _).trans (by linarith)

/-- **Double-double times double-double.** -/
theorem ddMul_error (hx : finiteDD x) (hy : finiteDD y)
    (r1 : |real64 x.hi * real64 y.hi| ≤ 2^1000) (r2 : |real64 x.lo * real64 y.hi| ≤ 2^1000)
    (r3 : |real64 x.hi * real64 y.lo| ≤ 2^1000) :
    let r := ddMul x y
    finiteDD r ∧ |realDD r - realDD x * realDD y| ≤ |real64 x.lo * real64 y.lo| +
        (|real64 x.hi * real64 y.lo| + (2+1/2^53)*(|real64 x.lo * real64 y.hi| +
          |real64 x.hi * real64 y.hi|/2^53))/2^53 + 4*tiny ∧
      |real64 r.lo| ≤ (1+1/2^53)*(|real64 x.hi * real64 y.lo| +
        (1+1/2^53)*(|real64 x.lo * real64 y.hi| + |real64 x.hi * real64 y.hi|/2^53)) + 6*tiny := by
  have t0 := tiny_pos
  have t1 := tiny_one
  obtain ⟨fp, hp, ep, lp⟩ := two_prod hx.1 hy.1
    (r1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have w : (2:ℝ)^1000*4 = 2^1002 := by
    rw [show (1002:ℕ) = 1000 + 2 from rfl, pow_add]; norm_num
  have one : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num)
  have n1 := abs_nonneg (real64 x.hi * real64 y.hi)
  have n2 := abs_nonneg (real64 x.lo * real64 y.hi)
  obtain ⟨f, e, l⟩ := fma_near (P := |real64 x.lo * real64 y.hi|)
    (Q := |real64 x.hi * real64 y.hi|/2^53 + 2*tiny) hx.2 hy.1 fp.2 le_rfl lp
    (by generalize (2:ℝ)^1000 = R at *; linarith) (by generalize (2:ℝ)^1000 = R at *; linarith)
  obtain ⟨g, d, m⟩ := fma_near (P := |real64 x.hi * real64 y.lo|) hx.1 hy.2 f le_rfl l
    (by generalize (2:ℝ)^1000 = R at *; linarith) (by generalize (2:ℝ)^1000 = R at *; linarith)
  refine ⟨⟨fp.1, g⟩, ?_, m.trans (by linarith)⟩
  rw [show realDD (ddMul x y) - realDD x * realDD y =
    (real64 (dfma x.hi y.lo (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo)) -
      (real64 x.hi * real64 y.lo + real64 (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo))) +
    (real64 (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo) -
      (real64 x.lo * real64 y.hi + real64 (asif_m64_two_prod x.hi y.hi).lo)) +
    (realDD (asif_m64_two_prod x.hi y.hi) - real64 x.hi * real64 y.hi) +
    -(real64 x.lo * real64 y.lo) by unfold realDD ddMul; dsimp only; ring]
  refine (tri _ _).trans ?_
  rw [abs_neg]
  have := tri (real64 (dfma x.hi y.lo (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo)) -
      (real64 x.hi * real64 y.lo + real64 (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo)) +
    (real64 (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo) -
      (real64 x.lo * real64 y.hi + real64 (asif_m64_two_prod x.hi y.hi).lo)))
    (realDD (asif_m64_two_prod x.hi y.hi) - real64 x.hi * real64 y.hi)
  have := tri (real64 (dfma x.hi y.lo (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo)) -
      (real64 x.hi * real64 y.lo + real64 (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo)))
    (real64 (dfma x.lo y.hi (asif_m64_two_prod x.hi y.hi).lo) -
      (real64 x.lo * real64 y.hi + real64 (asif_m64_two_prod x.hi y.hi).lo))
  linarith

/-! Products, with relative errors. -/

private theorem prod_hi (ha : finite a) (hb : finite b) (r : |real64 a * real64 b| ≤ 2^1000)
    (n : (2:ℝ)^(-900:ℤ) ≤ |real64 a * real64 b|) :
    |real64 a * real64 b| ≤ |real64 (dmul a b)| + |real64 a * real64 b|/2^52 := by
  have := (near_le (dmul_spec ha hb (r.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))).2).2
  have := tiny_part n
  have := abs_nonneg (real64 a * real64 b)
  linarith

/-- From an error against the product of the high words to one against the product. -/
private theorem relative_mul {P V H E l c q : ℝ} (P0 : 0 ≤ P) (c0 : 0 ≤ c) (q0 : 0 ≤ q)
    (hV : (1-1/2^29)*P ≤ V) (hH : P ≤ H + P/2^52) (hE : E ≤ (1+1/2^24)*c*P)
    (hl : l ≤ (1+1/2^24)*q*P) : E ≤ (1+1/2^20)*c*V ∧ l ≤ (1+1/2^20)*q*H := by
  have v : P ≤ (1+1/2^28)*V := by linarith
  have h : P ≤ (1+1/2^28)*H := by linarith
  have V0 : 0 ≤ V := by linarith
  have H0 : 0 ≤ H := by linarith
  have e1 := mul_le_mul_of_nonneg_left v c0
  have e2 := mul_le_mul_of_nonneg_left h q0
  have p1 := mul_nonneg c0 V0
  have p2 := mul_nonneg q0 H0
  constructor <;> linarith

/-- **The relative error of double-double times double** is `2u²` for `κ = u`. The product of the
high words must not come near underflow. For a zero operand see `ddMulD_error`. -/
theorem ddMulD_spec (hx : Low κ x) (ha : finite a) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2^30)
    (r : |real64 x.hi * real64 a| ≤ 2^1000) (n : (2:ℝ)^(-900:ℤ) ≤ |real64 x.hi * real64 a|) :
    let r := ddMulD x a
    Low ((1+1/2^20)*(1/2^53 + κ)) r ∧ |realDD r - realDD x * real64 a| ≤
      (1+1/2^20)*((1/2^53 + κ)/2^53) * |realDD x * real64 a| := by
  have P0 := abs_nonneg (real64 x.hi * real64 a)
  have t := tiny_part n
  have l : |real64 x.lo * real64 a| ≤ κ*|real64 x.hi * real64 a| := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
  have kP := mul_le_mul_of_nonneg_right κ1 P0
  have kP0 := mul_nonneg κ0 P0
  obtain ⟨f, e, m⟩ := ddMulD_error hx.1 ha r (l.trans (by linarith))
  have V : (1-1/2^29)*|real64 x.hi * real64 a| ≤ |realDD x * real64 a| := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hx.near.2) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have := relative_mul (H := |real64 (dmul x.hi a)|) (c := (1/2^53 + κ)/2^53) (q := 1/2^53 + κ) P0
    (by positivity) (by positivity) V (prod_hi hx.1.1 ha r n)
    (e.trans (by linarith)) (m.trans (by linarith))
  exact ⟨⟨f, this.2⟩, this.1⟩

/-- **The relative error of double-double times double-double** is `6u²` for `κ = ν = u`: the
product of the low words, which is left out, and the two fused operations. -/
theorem ddMul_spec {ν : ℝ} (hx : Low κ x) (hy : Low ν y) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2^30)
    (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1/2^30) (r : |real64 x.hi * real64 y.hi| ≤ 2^1000)
    (n : (2:ℝ)^(-900:ℤ) ≤ |real64 x.hi * real64 y.hi|) :
    let r := ddMul x y
    Low ((1+1/2^20)*(1/2^53 + κ + ν)) r ∧ |realDD r - realDD x * realDD y| ≤
      (1+1/2^20)*(κ*ν + (2*(1/2^53) + 2*κ + ν)/2^53) * |realDD x * realDD y| := by
  have P0 := abs_nonneg (real64 x.hi * real64 y.hi)
  have t := tiny_part n
  have l1 : |real64 x.lo * real64 y.hi| ≤ κ*|real64 x.hi * real64 y.hi| := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
  have l2 : |real64 x.hi * real64 y.lo| ≤ ν*|real64 x.hi * real64 y.hi| := by
    rw [abs_mul, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
  have l3 : |real64 x.lo * real64 y.lo| ≤ κ*ν*|real64 x.hi * real64 y.hi| := by
    rw [abs_mul, abs_mul, mul_mul_mul_comm]
    exact mul_le_mul hx.2 hy.2 (abs_nonneg _) (mul_nonneg κ0 (abs_nonneg _))
  have kP := mul_le_mul_of_nonneg_right κ1 P0
  have kP0 := mul_nonneg κ0 P0
  have nP := mul_le_mul_of_nonneg_right ν1 P0
  have nP0 := mul_nonneg ν0 P0
  have knP0 := mul_nonneg (mul_nonneg κ0 ν0) P0
  obtain ⟨f, e, m⟩ := ddMul_error hx.1 hy.1 r (l1.trans (by linarith)) (l2.trans (by linarith))
  have V : (1-1/2^29)*|real64 x.hi * real64 y.hi| ≤ |realDD x * realDD y| := by
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (mul_le_mul hx.near.2 hy.near.2 (mul_nonneg (by linarith) (abs_nonneg _))
      (abs_nonneg _))
    rw [mul_mul_mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    nlinarith [mul_nonneg κ0 ν0]
  have := relative_mul (H := |real64 (dmul x.hi y.hi)|)
    (c := κ*ν + (2*(1/2^53) + 2*κ + ν)/2^53) (q := 1/2^53 + κ + ν) P0
    (by positivity) (by positivity) V (prod_hi hx.1.1 hy.1.1 r n)
    (e.trans (by linarith)) (m.trans (by linarith))
  exact ⟨⟨f, this.2⟩, this.1⟩

/-! The same with normalized operands and a normalized result. -/

private theorem norm_of {r : Sdd} {v c d : ℝ} (h : Low κ r ∧ |realDD r - v| ≤ c*|v|)
    (k : κ ≤ 1) (t : |real64 r.hi| ≤ 2^1001) (le : c ≤ d) :
    Low (1/2^53) (ddNorm r) ∧ |realDD (ddNorm r) - v| ≤ d*|v| := by
  obtain ⟨l, e⟩ := ddNorm_spec h.1 k (t.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [e]
  exact ⟨l, h.2.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

theorem ddAddD_norm (hx : Low (1/2^53) x) (ha : finite a) (rx : |real64 x.hi| ≤ 2^1000)
    (ra : |real64 a| ≤ 2^1000) (far : |real64 x.hi| ≤ 1*|real64 x.hi + real64 a|) :
    let r := ddNorm (ddAddD x a)
    Low (1/2^53) r ∧ |realDD r - (realDD x + real64 a)| ≤ 2.01/2^106 * |realDD x + real64 a| :=
  norm_of (ddAddD_spec hx ha rx ra (by norm_num) (by norm_num) (by norm_num) far) (by norm_num)
    ((dadd_rounded hx.1.1 ha).below (e := 1001) (by norm_num) (add_abs rx ra)).2 (by norm_num)

theorem ddAdd_norm (hx : Low (1/2^53) x) (hy : Low (1/2^53) y) (rx : |real64 x.hi| ≤ 2^1000)
    (ry : |real64 y.hi| ≤ 2^1000) (sign : 0 ≤ real64 x.hi * real64 y.hi) :
    let r := ddNorm (ddAdd x y)
    Low (1/2^53) r ∧ |realDD r - (realDD x + realDD y)| ≤ 3.01/2^106 * |realDD x + realDD y| :=
  norm_of (ddAdd_spec hx hy rx ry (by norm_num) (by norm_num) (by norm_num) (far_same_sign sign))
    (by norm_num) ((dadd_rounded hx.1.1 hy.1.1).below (e := 1001) (by norm_num) (add_abs rx ry)).2
    (by norm_num)

theorem ddMulD_norm (hx : Low (1/2^53) x) (ha : finite a)
    (r : |real64 x.hi * real64 a| ≤ 2^1000) (n : (2:ℝ)^(-900:ℤ) ≤ |real64 x.hi * real64 a|) :
    let r := ddNorm (ddMulD x a)
    Low (1/2^53) r ∧ |realDD r - realDD x * real64 a| ≤ 2.01/2^106 * |realDD x * real64 a| :=
  norm_of (ddMulD_spec hx ha (by norm_num) (by norm_num) r n) (by norm_num)
    ((dmul_rounded hx.1.1 ha).below (e := 1001) (by norm_num)
      (r.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))).2 (by norm_num)

theorem ddMul_norm (hx : Low (1/2^53) x) (hy : Low (1/2^53) y)
    (r : |real64 x.hi * real64 y.hi| ≤ 2^1000) (n : (2:ℝ)^(-900:ℤ) ≤ |real64 x.hi * real64 y.hi|) :
    let r := ddNorm (ddMul x y)
    Low (1/2^53) r ∧ |realDD r - realDD x * realDD y| ≤ 6.01/2^106 * |realDD x * realDD y| :=
  norm_of (ddMul_spec hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num) r n)
    (by norm_num) ((dmul_rounded hx.1.1 hy.1.1).below (e := 1001) (by norm_num)
      (r.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))).2 (by norm_num)

end AsIfReal.Math64
