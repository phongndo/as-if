import AsIfReal.Math64.SinePoly
import AsIfReal.Math64.SineTable
import AsIfReal.Math64.Exact

/-!
`asif_m64_sine_core`: the sine of `π j/512 + x + y` as a pair of words, with a relative error below
`4/5 * 2^-66`.

With `S` and `C` for the sine and the cosine of `π j/512`, every error is a multiple of `S` or of
`C|x|`. Both are at most about twice the result (`sizes`). The largest parts are `S x²` and
`C|x| x²`.
-/

namespace AsIfReal.Math64.SineCore
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem mul_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `w` is within `d` of `v`, which is at most `V`. -/
theorem size {w v d V : ℝ} (h : |w - v| ≤ d) (hv : |v| ≤ V) : |w| ≤ V + d := by
  have := abs_sum h hv
  rw [sub_add_cancel] at this
  linarith

theorem chain {a b c d e : ℝ} (h : |a - b| ≤ d) (g : |b - c| ≤ e) : |a - c| ≤ d + e := by
  have := abs_sum h g
  rwa [sub_add_sub_cancel] at this

/-- The two words of an entry of the table, next to its value `S`. -/
structure Entry (h l : W64) (S : ℝ) : Prop where
  fh : finite h
  fl : finite l
  s0 : 0 ≤ S
  s1 : S ≤ 1
  high : |real64 h| ≤ 1.0001*S
  err : |real64 h - S| ≤ S*(1.01/2^53)
  low : |real64 l| ≤ S*(1.0001/2^53)
  sum : |real64 h + real64 l - S| ≤ S/2^105

theorem entry {j : ℕ} (h : j ≤ 256) :
    Entry (SineTable.hi j) (SineTable.lo j) (SineTable.sine j) := by
  obtain ⟨fh, fl, h0, -, l, e⟩ := SineTable.entry h
  have s0 := SineTable.sine_nonneg h
  obtain ⟨l1, l2⟩ := abs_le.mp l
  obtain ⟨e1, e2⟩ := abs_le.mp e
  norm_num at l1 l2 e1 e2
  refine ⟨fh, fl, s0, SineTable.sine_le_one j, ?_, ?_, ?_, e⟩
  · rw [abs_of_nonneg h0]; norm_num; linarith
  · rw [abs_le]; norm_num; constructor <;> linarith
  · rw [abs_le]; norm_num; constructor <;> linarith

theorem cos_sub {x : ℝ} : |cos x - 1| ≤ x^2 * (1/2) := by
  have := one_sub_sq_div_two_le_cos (x := x)
  have := cos_le_one x
  rw [abs_le]; constructor <;> linarith

theorem sin_sub {x : ℝ} (h : |x| ≤ 0.003068) : |sin x - x| ≤ |x| * (x^2 * 0.16667) := by
  have p := sin_poly h
  have q : x^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  have q0 := sq_nonneg x
  have v : |x^2*(x^2*(x^2*(-1/5040) + 1/120) + -1/6)| ≤ x^2 * (1/6) := by
    rw [abs_mul, abs_of_nonneg q0]
    refine mul_le_mul_of_nonneg_left ?_ q0
    rw [abs_le]; constructor <;> norm_num at q ⊢ <;> nlinarith
  refine (size p (mul_abs_le le_rfl v)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
  norm_num; linarith

variable {x y sh sl ch cl : W64} {S C : ℝ}

/-- The part `S (cos(x) - 1) + C (sin(x) - x)`. -/
def lead (sh ch x : W64) : W64 :=
  dfma sh (polyA (square x)) (dmul ch (dmul x (polyB (square x))))

theorem lead_spec (s : Entry sh sl S) (c : Entry ch cl C) (fx : finite x)
    (hx : |real64 x| ≤ 0.003068) :
    finite (lead sh ch x) ∧
      |real64 (lead sh ch x) - (S*(cos (real64 x) - 1) + C*(sin (real64 x) - real64 x))| ≤
        (S*(real64 x)^2*2.52 + C * |real64 x| * (real64 x)^2*1.32)/2^53 + 40*tiny ∧
      |S*(cos (real64 x) - 1) + C*(sin (real64 x) - real64 x)| ≤
        S*(real64 x)^2*(1/2) + C * |real64 x| * (real64 x)^2*0.16667 := by
  have q : (real64 x)^2 ≤ 1/100000 := by
    rw [← sq_abs]; calc _ ≤ (0.003068:ℝ)^2 := by gcongr
      _ ≤ _ := by norm_num
  have q0 := sq_nonneg (real64 x)
  obtain ⟨fa, ea⟩ := polyA_spec fx hx
  obtain ⟨fb, eb⟩ := polyB_spec fx hx
  have hA := cos_sub (x := real64 x)
  have hB := sin_sub hx
  have t0 := tiny_pos
  have t1 := tiny_small
  have x0 := abs_nonneg (real64 x)
  have x1 : |real64 x| ≤ 1 := hx.trans (by norm_num)
  unfold lead
  generalize polyA (square x) = a at *
  generalize polyB (square x) = b at *
  generalize cos (real64 x) - 1 = A at *
  generalize sin (real64 x) - real64 x = B at *
  generalize (real64 x)^2 = Q at *
  have s0 := s.s0
  have c0 := c.s0
  -- the product x*b
  have xb := size eb hB
  have small : |real64 x| * (Q*0.16667) + |real64 x| * (Q*(0.64/2^53) + 4*tiny) ≤ 2^20 := by
    have : |real64 x| * (Q*0.16667 + (Q*(0.64/2^53) + 4*tiny)) ≤ 1*1 := by
      gcongr; norm_num at t1 ⊢; linarith
    rw [mul_add] at this; linarith
  obtain ⟨fv, ev⟩ := dmul_spec fx fb (in_range (xb.trans small))
  have ev := ev.trans (add_le_add_left (div_le_div_of_nonneg_right xb (by positivity)) _)
  have ev := chain ev eb
  generalize hX : |real64 x| = X at *
  generalize dmul x b = v at *
  have XQ : X*Q ≤ Q := mul_le_of_le_one_left q0 x1
  have Xt : X*tiny ≤ tiny := mul_le_of_le_one_left t0.le x1
  have XQ0 : 0 ≤ X*Q := by positivity
  have ev : |real64 v - B| ≤ X*Q*(0.81/2^53) + 6*tiny := by
    refine ev.trans ?_
    norm_num; linarith
  have hv := size ev hB
  have hv : |real64 v| ≤ X*Q*0.16668 + 6*tiny := by
    refine hv.trans ?_
    norm_num; linarith
  -- the product ch*v
  have split (h w H V : ℝ) : h*w - H*V = (h - H)*w + H*(w - V) := by ring
  have ew : |real64 ch * real64 v - C*B| ≤
      C*(1.01/2^53)*(X*Q*0.16668 + 6*tiny) + C*(X*Q*(0.81/2^53) + 6*tiny) := by
    rw [split]
    exact abs_sum (mul_abs_le c.err hv) (mul_abs_le (abs_of_nonneg c0).le ev)
  have CB := mul_abs_le (abs_of_nonneg c0).le hB
  have Ct : C*tiny ≤ tiny := mul_le_of_le_one_left t0.le c.s1
  have CXQ : C*(X*Q) ≤ X*Q := mul_le_of_le_one_left XQ0 c.s1
  have CXQ0 : 0 ≤ C*(X*Q) := by positivity
  have ew : |real64 ch * real64 v - C*B| ≤ C*(X*Q)*(0.98/2^53) + 7*tiny := by
    refine ew.trans ?_
    norm_num; linarith
  have cv := size ew CB
  have cv : |real64 ch * real64 v| ≤ C*(X*Q)*0.16668 + 7*tiny := by
    refine cv.trans ?_
    norm_num; linarith
  obtain ⟨fw, rw'⟩ := dmul_spec c.fh fv (in_range (cv.trans (by norm_num at t1 ⊢; linarith)))
  have rw' := rw'.trans (add_le_add_left (div_le_div_of_nonneg_right cv (by positivity)) _)
  have ew := chain rw' ew
  generalize dmul ch v = w at *
  -- the product sh*a
  have ha := size ea hA
  have ha : |real64 a| ≤ Q*0.501 + 4*tiny := by
    refine ha.trans ?_
    norm_num; linarith
  have es : |real64 sh * real64 a - S*A| ≤
      S*(1.01/2^53)*(Q*0.501 + 4*tiny) + S*(Q*(1.502/2^53) + 4*tiny) := by
    rw [split]
    exact abs_sum (mul_abs_le s.err ha) (mul_abs_le (abs_of_nonneg s0).le ea)
  have SA := mul_abs_le (abs_of_nonneg s0).le hA
  have St : S*tiny ≤ tiny := mul_le_of_le_one_left t0.le s.s1
  have SQ : S*Q ≤ Q := mul_le_of_le_one_left q0 s.s1
  have SQ0 : 0 ≤ S*Q := by positivity
  have main := abs_sum SA CB
  have err := abs_sum es ew
  rw [show real64 sh * real64 a - S*A + (real64 w - C*B) =
    real64 sh * real64 a + real64 w - (S*A + C*B) by ring] at err
  have all := size err main
  have all : |real64 sh * real64 a + real64 w| ≤ S*Q*0.501 + C*(X*Q)*0.16669 + 20*tiny := by
    refine all.trans ?_
    norm_num; linarith
  obtain ⟨f, r⟩ := dfma_spec s.fh fa fw (in_range (all.trans (by norm_num at t1 ⊢; linarith)))
  have r := r.trans (add_le_add_left (div_le_div_of_nonneg_right all (by positivity)) _)
  refine ⟨f, (chain r err).trans ?_, main.trans (le_of_eq (by ring))⟩
  norm_num; linarith

/-- The part `(C - S x) y` and the low words. -/
def tail (sh sl ch cl x y pl hl : W64) : W64 :=
  dadd (dfma y (dfma (dneg sh) x ch) (dfma cl x sl)) (dadd pl hl)

theorem tail_spec {pl hl : W64} (s : Entry sh sl S) (c : Entry ch cl C) (fx : finite x)
    (fy : finite y) (hx : |real64 x| ≤ 0.003068) (hy : |real64 y| ≤ |real64 x| /2^51)
    (fp : finite pl) (fh : finite hl) (hp : |real64 pl| ≤ C * |real64 x| * (1.001/2^53) + 3*tiny)
    (hh : |real64 hl| ≤ (S + C * |real64 x|) * (1.001/2^53) + 3*tiny) :
    finite (tail sh sl ch cl x y pl hl) ∧
      |real64 (tail sh sl ch cl x y pl hl) - (real64 y * (C - S*real64 x) +
        (real64 cl * real64 x + real64 sl) + (real64 pl + real64 hl))| ≤
        (S + C * |real64 x|)*(40/2^106) + 20*tiny ∧
      |real64 (tail sh sl ch cl x y pl hl)| ≤ (S + C * |real64 x|)*(10/2^53) + 20*tiny := by
  have t0 := tiny_pos
  have t1 := tiny_small
  have x0 := abs_nonneg (real64 x)
  have x1 : |real64 x| ≤ 1 := hx.trans (by norm_num)
  have s0 := s.s0
  have c0 := c.s0
  have s1 := s.s1
  have c1 := c.s1
  have fs := finite_dneg.mpr s.fh
  have ns : |real64 (dneg sh) - -S| ≤ S*(1.01/2^53) := by
    rw [real64_dneg, neg_sub_neg, abs_sub_comm]; exact s.err
  have hs : |real64 (dneg sh)| ≤ 1.0001*S := by rw [real64_dneg, abs_neg]; exact s.high
  unfold tail
  generalize hX : |real64 x| = X at *
  have Xle : |real64 x| ≤ X := hX.le
  have SX : S*X ≤ S := mul_le_of_le_one_right s0 x1
  have SX0 : 0 ≤ S*X := by positivity
  have CX : C*X ≤ X := mul_le_of_le_one_left x0 c1
  have CX0 : 0 ≤ C*X := by positivity
  have SXX : X*(S*X) ≤ S/100000 := by
    have : X*X ≤ 0.003068*0.003068 := by gcongr
    norm_num at this; nlinarith
  have SXX0 : 0 ≤ X*(S*X) := by positivity
  have Xt : X*tiny ≤ tiny := mul_le_of_le_one_left t0.le x1
  have Xt0 : 0 ≤ X*tiny := by positivity
  -- the factor of y
  have vm := abs_sum (mul_abs_le hs Xle) c.high
  obtain ⟨fm, em⟩ := dfma_spec fs fx c.fh (in_range (vm.trans (by norm_num; linarith)))
  have em := em.trans (add_le_add_left (div_le_div_of_nonneg_right vm (by positivity)) _)
  have dm : |real64 (dneg sh) * real64 x + real64 ch - (C - S*real64 x)| ≤
      S*(1.01/2^53)*X + C*(1.01/2^53) := by
    rw [show real64 (dneg sh) * real64 x + real64 ch - (C - S*real64 x) =
      (real64 (dneg sh) - -S)*real64 x + (real64 ch - C) by ring]
    exact abs_sum (mul_abs_le ns Xle) c.err
  have dm := chain em dm
  have vm := size em vm
  generalize dfma (dneg sh) x ch = m at *
  have ym := mul_abs_le hy vm
  have dym := mul_abs_le hy dm
  rw [mul_sub] at dym
  have ym : |real64 y * real64 m| ≤ (C*X)*(4.01/2^53) + S/2^53/1000 + tiny := by
    refine ym.trans ?_
    norm_num; linarith
  have dym : |real64 y * real64 m - real64 y * (C - S*real64 x)| ≤
      (C*X)*(9/2^106) + S/2^106 + tiny := by
    refine dym.trans ?_
    norm_num; linarith
  -- the low words of the table
  have vn := abs_sum (mul_abs_le c.low Xle) s.low
  have vn : |real64 cl * real64 x + real64 sl| ≤ (C*X)*(1.0001/2^53) + S*(1.0001/2^53) :=
    vn.trans (le_of_eq (by ring))
  obtain ⟨fn, en⟩ := dfma_spec c.fl fx s.fl (in_range (vn.trans (by norm_num; linarith)))
  have en := en.trans (add_le_add_left (div_le_div_of_nonneg_right vn (by positivity)) _)
  have vn := size en vn
  generalize dfma cl x sl = n at *
  have v1 := abs_sum ym vn
  have v1 : |real64 y * real64 m + real64 n| ≤ (C*X)*(5.02/2^53) + S*(1.01/2^53) + 3*tiny := by
    refine v1.trans ?_
    norm_num; linarith
  obtain ⟨f1, e1⟩ := dfma_spec fy fm fn (in_range (v1.trans (by norm_num at t1 ⊢; linarith)))
  have e1 := e1.trans (add_le_add_left (div_le_div_of_nonneg_right v1 (by positivity)) _)
  have v1 := size e1 v1
  generalize dfma y m n = l1 at *
  have v2 := abs_sum hp hh
  obtain ⟨f2, e2⟩ := dadd_spec fp fh (in_range (v2.trans (by norm_num at t1 ⊢; linarith)))
  have e2 := e2.trans (div_le_div_of_nonneg_right v2 (by positivity))
  have v2 := size e2 v2
  generalize dadd pl hl = l2 at *
  have v3 := abs_sum v1 v2
  have v3 : |real64 l1 + real64 l2| ≤ (C*X)*(7.1/2^53) + S*(2.1/2^53) + 14*tiny := by
    refine v3.trans ?_
    norm_num; linarith
  obtain ⟨f3, e3⟩ := dadd_spec f1 f2 (in_range (v3.trans (by norm_num at t1 ⊢; linarith)))
  have e3 := e3.trans (div_le_div_of_nonneg_right v3 (by positivity))
  refine ⟨f3, ?_, (size e3 v3).trans ?_⟩
  · have d1 := abs_sum e1 (abs_sum dym en)
    have d2 := abs_sum e3 (abs_sum d1 e2)
    have e : real64 (dadd l1 l2) - (real64 l1 + real64 l2) +
        (real64 l1 - (real64 y * real64 m + real64 n) + (real64 y * real64 m -
          real64 y * (C - S*real64 x) + (real64 n - (real64 cl * real64 x + real64 sl))) +
        (real64 l2 - (real64 pl + real64 hl))) =
        real64 (dadd l1 l2) - (real64 y * (C - S*real64 x) +
        (real64 cl * real64 x + real64 sl) + (real64 pl + real64 hl)) := by ring
    rw [e] at d2
    refine d2.trans ?_
    norm_num; linarith
  · norm_num; linarith

/-- The sine of `T + x + y` next to its part that is linear in `y`. -/
theorem sine_split {S C x y : ℝ} (s0 : 0 ≤ S) (c0 : 0 ≤ C)
    (hx : |x| ≤ 0.003068) (hy : |y| ≤ |x| /2^51) :
    |S*cos (x + y) + C*sin (x + y) - (S*cos x + C*sin x + y*(C - S*x))| ≤
      (S*x^2*(1/1000) + C * |x| * x^2 * 2.01)/2^53 := by
  have x0 := abs_nonneg x
  have y1 : |y| ≤ 0.003068 := hy.trans ((div_le_self x0 (by norm_num)).trans hx)
  have cx := cos_sub (x := x)
  have cy := cos_sub (x := y)
  have sx := sin_sub hx
  have sy := sin_sub y1
  have y2 : y^2 ≤ x^2/2^102 := by
    rw [← sq_abs y, ← sq_abs x]
    calc |y|^2 ≤ (|x| /2^51)^2 := by gcongr
      _ = _ := by rw [div_pow, ← pow_mul]
  have q : x^2 ≤ 1/100000 := by
    rw [← sq_abs]; calc _ ≤ (0.003068:ℝ)^2 := by gcongr
      _ ≤ _ := by norm_num
  have q0 := sq_nonneg x
  have cy : |cos y - 1| ≤ x^2/2^103 := cy.trans (by norm_num at y2 ⊢; linarith)
  have sy : |sin y - y| ≤ |x| * (x^2/2^150) := by
    refine sy.trans ?_
    calc |y| * (y^2*0.16667) ≤ |x| /2^51 * (x^2/2^102*0.16667) := by gcongr
      _ = |x| * (x^2 * (0.16667/2^153)) := by ring
      _ ≤ |x| * (x^2 * (1/2^150)) := by
        have : (0.16667/2^153 : ℝ) ≤ 1/2^150 := by norm_num
        gcongr
      _ = _ := by ring
  have a : |cos x*(cos y - 1) - sin x*(sin y - y) - y*(sin x - x)| ≤ x^2*(1/1000)/2^53 := by
    have h1 := mul_abs_le (abs_cos_le_one x) cy
    have h2 := mul_abs_le (abs_sin_le_one x) sy
    have h3 := mul_abs_le hy sx
    have := abs_dif (abs_dif h1 h2) h3
    refine this.trans ?_
    have k1 : |x| * (x^2/2^150) ≤ 1 * (x^2/2^150) := by gcongr; exact hx.trans (by norm_num)
    have k2 : |x| /2^51 * (|x| * (x^2*0.16667)) = x^2*(x^2*(0.16667/2^51)) := by
      rw [show |x| /2^51 * (|x| * (x^2*0.16667)) = |x|^2*(x^2*(0.16667/2^51)) by ring, sq_abs]
    have k3 : x^2*(x^2*(0.16667/2^51)) ≤ x^2*(1/100000*(0.16667/2^51)) := by gcongr
    rw [k2]
    norm_num at k1 k3 ⊢
    linarith
  have b : |sin x*(cos y - 1) + cos x*(sin y - y) + y*(cos x - 1)| ≤ |x| * x^2 * 2.01/2^53 := by
    have h1 := mul_abs_le (abs_sin_le_abs (x := x)) cy
    have h2 := mul_abs_le (abs_cos_le_one x) sy
    have h3 := mul_abs_le hy cx
    have := abs_sum (abs_sum h1 h2) h3
    refine this.trans ?_
    have : 0 ≤ |x| * x^2 := by positivity
    norm_num
    linarith
  rw [cos_add, sin_add, show S*(cos x*cos y - sin x*sin y) + C*(sin x*cos y + cos x*sin y) -
      (S*cos x + C*sin x + y*(C - S*x)) =
      S*(cos x*(cos y - 1) - sin x*(sin y - y) - y*(sin x - x)) +
      C*(sin x*(cos y - 1) + cos x*(sin y - y) + y*(cos x - 1)) by ring]
  refine (abs_sum (mul_abs_le (abs_of_nonneg s0).le a) (mul_abs_le (abs_of_nonneg c0).le b)).trans
    (le_of_eq (by ring))

/-- **The parts of the sum are at most about twice the result.** -/
theorem sizes {j : ℕ} {x y : ℝ} (hj : j ≤ 256) (hx : |x| ≤ 0.003068) (hy : |y| ≤ |x| /2^51)
    (h0 : j = 0 → 0 ≤ x) :
    let R := SineTable.sine j*cos (x + y) + SineTable.sine (256-j)*sin (x + y)
    SineTable.sine j ≤ 2.002*R ∧ SineTable.sine (256-j) * |x| ≤ 1.002*R := by
  intro R
  have s0 := SineTable.sine_nonneg hj
  have c0 := SineTable.sine_nonneg (show 256-j ≤ 256 by omega)
  have c1 := SineTable.sine_le_one (256-j)
  have x0 := abs_nonneg x
  have z : |x + y| ≤ 1.0001 * |x| := (abs_sum le_rfl hy).trans (by norm_num; linarith)
  have z1 : |x + y| ≤ 0.00307 := z.trans (by norm_num at hx ⊢; linarith)
  have cz : 0.99999 ≤ cos (x + y) := by
    have := one_sub_sq_div_two_le_cos (x := x + y)
    have : (x+y)^2 ≤ 0.00307^2 := by rw [← sq_abs]; gcongr
    norm_num at *; linarith
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · have x' := h0 rfl
    have s : SineTable.sine 0 = 0 := by simp [SineTable.sine]
    have c : SineTable.sine (256-0) = 1 := by
      rw [SineTable.sine_other (by norm_num)]; simp
    have e : R = sin (x + y) := by simp only [R]; rw [s, c]; ring
    rw [abs_of_nonneg x'] at *
    have y' := (abs_le.mp hy).1
    have p : 0 ≤ x + y := by norm_num at y'; linarith
    rw [abs_of_nonneg p] at z1
    have low : (x + y)*0.99999 ≤ sin (x + y) := by
      rcases p.eq_or_lt with z | p
      · rw [← z]; simp
      · have l := sin_gt_sub_cube p
        have : (x+y)^3 ≤ (x+y)*(1/100000) := by
          rw [show (x+y)^3 = (x+y)*(x+y)^2 by ring]
          gcongr
          calc (x+y)^2 ≤ 0.00307^2 := by gcongr
            _ ≤ _ := by norm_num
        norm_num at *; linarith
    rw [s, c, e]
    norm_num at y' low ⊢
    constructor <;> linarith
  · have s := SineTable.sine_ge hj j0
    have c : SineTable.sine (256-j) * |x| ≤ 1 * |x| := by gcongr
    have a := mul_abs_le (abs_of_nonneg c0).le ((abs_sin_le_abs (x := x + y)).trans z)
    have a := (abs_le.mp a).1
    have b : SineTable.sine j*0.99999 ≤ SineTable.sine j*cos (x + y) := by gcongr
    have r : R = SineTable.sine j*cos (x + y) + SineTable.sine (256-j)*sin (x + y) := rfl
    generalize SineTable.sine (256-j)*sin (x + y) = G at *
    generalize SineTable.sine j*cos (x + y) = H at *
    norm_num at *
    constructor <;> linarith

/-- **The core.** The pair is within `4/5 * 2^-66` of the sine, relative to it. -/
theorem core_spec {j : W} (hj : j.toNat ≤ 256) (fx : finite x) (fy : finite y)
    (hx : |real64 x| ≤ 0.003068) (hy : |real64 y| ≤ |real64 x| /2^51)
    (h0 : j.toNat = 0 → 1/2^64 ≤ real64 x) :
    let r := asif_m64_sine_core x y j
    let R := sin (π * j.toNat/512 + real64 x + real64 y)
    finiteDD r ∧ 0 < R ∧ |realDD r - R| ≤ R*(4/5/2^66) ∧ |real64 r.lo| ≤ R*(1106/10^8) := by
  have c := entry (show 256 - j.toNat ≤ 256 by omega)
  have s := entry hj
  have sz := sizes (y := real64 y) hj hx hy
    (fun h => (show (0:ℝ) ≤ 1/2^64 by positivity).trans (h0 h))
  have low : 1/2^64 ≤ SineTable.sine j.toNat + SineTable.sine (256 - j.toNat) * |real64 x| := by
    rcases Nat.eq_zero_or_pos j.toNat with z | p
    · have e : SineTable.sine (256 - j.toNat) = 1 := by
        rw [SineTable.sine_other hj, z]; simp
      rw [e, one_mul]
      have := le_abs_self (real64 x)
      have := h0 z
      have := s.s0
      linarith
    · have a := SineTable.sine_ge hj p
      have b : 0 ≤ SineTable.sine (256 - j.toNat) * |real64 x| := mul_nonneg c.s0 (abs_nonneg _)
      norm_num at a ⊢; linarith
  intro r R
  have eR : R = SineTable.sine j.toNat * cos (real64 x + real64 y) +
      SineTable.sine (256 - j.toNat) * sin (real64 x + real64 y) := by
    rw [SineTable.sine_other hj, SineTable.sine, ← sin_add, ← add_assoc]
  rw [← eR] at sz
  have sp := sine_split s.s0 c.s0 hx hy
  rw [← eR] at sp
  have pos : SineTable.sine j.toNat = 0 ∨ 6134/1000000 ≤ SineTable.sine j.toNat := by
    rcases Nat.eq_zero_or_pos j.toNat with z | p
    · left; rw [z]; simp [SineTable.sine]
    · exact .inr (SineTable.sine_ge hj p)
  obtain ⟨z1, z2⟩ := sz
  have er : r = asif_m64_sine_core x y j := rfl
  clear_value r R
  unfold asif_m64_sine_core at er
  simp only [SineTable.clamp hj, SineTable.get_hi, SineTable.get_lo, SineTable.other hj] at er
  generalize SineTable.hi j.toNat = sh at *
  generalize SineTable.lo j.toNat = sl at *
  generalize SineTable.hi (256 - j.toNat) = ch at *
  generalize SineTable.lo (256 - j.toNat) = cl at *
  generalize SineTable.sine j.toNat = S at *
  generalize SineTable.sine (256 - j.toNat) = C at *
  have x0 := abs_nonneg (real64 x)
  have x1 : |real64 x| ≤ 1 := hx.trans (by norm_num)
  have s0 := s.s0
  have c0 := c.s0
  have s1 := s.s1
  have c1 := c.s1
  have t0 := tiny_pos
  have Z0 : 0 ≤ C * |real64 x| := by positivity
  have Z1 : C * |real64 x| ≤ 0.003068 := (mul_le_of_le_one_left x0 c1).trans hx
  have t1 : tiny ≤ (S + C * |real64 x|)/2^200 := by
    refine (tiny_le (k := 264) (by norm_num)).trans ?_
    calc (1:ℝ)/2^264 = 1/2^64/2^200 := by norm_num
      _ ≤ _ := by gcongr
  have q : (real64 x)^2 ≤ 9.412624/1000000 := by
    rw [← sq_abs]; calc _ ≤ (0.003068:ℝ)^2 := by gcongr
      _ ≤ _ := by norm_num
  have q0 := sq_nonneg (real64 x)
  have P1 : S*(real64 x)^2 ≤ S*(9.412624/1000000) := by gcongr
  have W1 : C * |real64 x| * (real64 x)^2 ≤ C * |real64 x| * (9.412624/1000000) := by gcongr
  have P0 : 0 ≤ S*(real64 x)^2 := by positivity
  have W0 : 0 ≤ C * |real64 x| * (real64 x)^2 := by positivity
  -- the product
  have cx := mul_abs_le c.high (le_refl |real64 x|)
  have cx : |real64 ch * real64 x| ≤ C * |real64 x| * 1.0001 := cx.trans (le_of_eq (by ring))
  obtain ⟨⟨fph, fpl⟩, -, ep, lp⟩ := two_prod c.fh fx
    (in_range (cx.trans (by norm_num at Z1 ⊢; linarith)))
  have lp := lp.trans (add_le_add_left (div_le_div_of_nonneg_right cx (by positivity)) _)
  unfold realDD at ep
  generalize asif_m64_two_prod ch x = p at *
  have hp : |real64 p.hi| ≤ C * |real64 x| * 1.0002 + 3*tiny := by
    have := abs_dif (size ep cx) lp
    rw [add_sub_cancel_right] at this
    refine this.trans ?_
    norm_num; linarith
  -- the sum
  have order : |real64 p.hi| ≤ |real64 sh| ∨ real64 sh = 0 := by
    rcases pos with z | g
    · right
      have := s.high
      rw [z, mul_zero] at this
      exact abs_nonpos_iff.mp this
    · left
      refine hp.trans ?_
      have a := (abs_le.mp s.err).1
      have b := le_abs_self (real64 sh)
      norm_num at a g Z1 t1 ⊢
      linarith
  have m1020 {v : ℝ} (h : |v| ≤ 2) : |v| ≤ 2^1020 :=
    h.trans (le_self_pow₀ (by norm_num) (by norm_num))
  obtain ⟨⟨fhh, fhl⟩, -, eh, lh⟩ := fast_two_sum s.fh fph
    (m1020 (s.high.trans (by norm_num; linarith)))
    (m1020 (hp.trans (by norm_num at Z1 t1 ⊢; linarith))) order
  have lh := lh.trans (div_le_div_of_nonneg_right (abs_sum s.high hp) (by positivity))
  unfold realDD at eh
  generalize asif_m64_fast_two_sum sh p.hi = h at *
  -- the two low parts
  obtain ⟨fe, ee, be⟩ := lead_spec s c fx hx
  obtain ⟨fw, ew, bw⟩ := tail_spec s c fx fy hx hy fpl fhl
    (lp.trans (by norm_num; linarith)) (lh.trans (by norm_num; linarith))
  have er : r = ⟨h.hi, dadd (lead sh ch x) (tail sh sl ch cl x y p.lo h.lo)⟩ := er
  generalize lead sh ch x = e at *
  generalize tail sh sl ch cl x y p.lo h.lo = w at *
  have be := size ee be
  have b := abs_sum be bw
  have b : |real64 e + real64 w| ≤ S*(real64 x)^2*0.501 + C * |real64 x| * (real64 x)^2*0.1668 +
      (S + C * |real64 x|)*(11/2^53) := by
    refine b.trans ?_
    norm_num at t1 ⊢; linarith
  obtain ⟨fl, el⟩ := dadd_spec fe fw (in_range (b.trans (by norm_num at Z1 ⊢; linarith)))
  have el := el.trans (div_le_div_of_nonneg_right b (by positivity))
  have bl := size el b
  generalize dadd e w = lo at *
  have cs := mul_abs_le c.sum (le_refl |real64 x|)
  rw [abs_sub_comm] at sp
  subst er
  refine ⟨⟨fhh, fl⟩, by norm_num at low; linarith, ?_, bl.trans ?_⟩
  · have d := abs_sum (abs_sum (abs_sum el ee) (abs_sum ew ep)) (abs_sum (abs_sum s.sum cs) sp)
    have hh : real64 h.hi = real64 sh + real64 p.hi - real64 h.lo := by linarith
    have e : realDD ⟨h.hi, lo⟩ - R = real64 lo - (real64 e + real64 w) +
        (real64 e - (S*(cos (real64 x) - 1) + C*(sin (real64 x) - real64 x))) +
        (real64 w - (real64 y * (C - S*real64 x) + (real64 cl * real64 x + real64 sl) +
          (real64 p.lo + real64 h.lo)) +
          (real64 p.hi + real64 p.lo - real64 ch * real64 x)) +
        (real64 sh + real64 sl - S + (real64 ch + real64 cl - C)*real64 x +
          (S*cos (real64 x) + C*sin (real64 x) + real64 y*(C - S*real64 x) - R)) := by
      unfold realDD; simp only; rw [hh]; ring
    rw [e]
    refine d.trans ?_
    norm_num at t1 P1 W1 z1 z2 ⊢
    linarith
  · norm_num at t1 P1 W1 z1 z2 ⊢
    linarith

end AsIfReal.Math64.SineCore
