import AsIfReal.Math64.Near
import AsIfReal.Pi
import AsIf.Math64.Source.TrigCore

/-!
The two polynomials of `asif_m64_sine_core`: `cos(x) - 1` and `(sin(x) - x)/x` for small `x`.
-/

namespace AsIfReal.Math64.SineCore
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

def square (x : W64) : W64 := dmul x x

def polyA (q : W64) : W64 := dmul q (dfma q (dfma q (dneg 0x3f56c16c16c16c17#64)
  0x3fa5555555555555#64) (dneg 0x3fe0000000000000#64))

def polyB (q : W64) : W64 := dmul q (dfma q (dfma q (dneg 0x3f2a01a01a01a01a#64)
  0x3f81111111111111#64) (dneg 0x3fc5555555555555#64))

theorem cos_poly {x : ℝ} (h : |x| ≤ 0.003068) :
    |cos x - 1 - x^2*(x^2*(x^2*(-1/720) + 1/24) + -1/2)| ≤ x^2 * (1/2^64) := by
  have b := trig_near true (x := x) (n := 8) (by
    rw [div_le_iff₀ (by norm_num)]; exact h.trans (by norm_num))
  have e : series true 8 x = 1 + x^2*(x^2*(x^2*(-1/720) + 1/24) + -1/2) := by
    simp [series, coeff, Finset.sum_range_succ, Nat.factorial]; ring
  rw [e, show trig true x = cos x from rfl, ← sub_sub] at b
  refine b.trans ?_
  have q : x^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  rw [show |x|^8 = x^2 * (x^2)^3 by rw [← sq_abs]; ring]
  calc x^2*(x^2)^3/((Nat.factorial 8 : ℕ) : ℝ)*2 ≤
        x^2*(0.003068^2)^3/((Nat.factorial 8 : ℕ) : ℝ)*2 := by gcongr
    _ = x^2*((0.003068^2)^3/((Nat.factorial 8 : ℕ) : ℝ)*2) := by ring
    _ ≤ _ := by gcongr; norm_num [Nat.factorial]

theorem sin_poly {x : ℝ} (h : |x| ≤ 0.003068) :
    |sin x - x - x*(x^2*(x^2*(x^2*(-1/5040) + 1/120) + -1/6))| ≤ |x| * (x^2 * (1/2^64)) := by
  have b := trig_near false (x := x) (n := 9) (by
    rw [div_le_iff₀ (by norm_num)]; exact h.trans (by norm_num))
  have e : series false 9 x = x + x*(x^2*(x^2*(x^2*(-1/5040) + 1/120) + -1/6)) := by
    simp [series, coeff, Finset.sum_range_succ, Nat.factorial]; ring
  rw [e, show trig false x = sin x from rfl, ← sub_sub] at b
  refine b.trans ?_
  have q : x^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  rw [show |x|^9 = |x| * (x^2 * (x^2)^3) by rw [← sq_abs]; ring]
  calc |x| * (x^2*(x^2)^3)/((Nat.factorial 9 : ℕ) : ℝ)*2 ≤
        |x| * (x^2*(0.003068^2)^3)/((Nat.factorial 9 : ℕ) : ℝ)*2 := by gcongr
    _ = |x| * (x^2*((0.003068^2)^3/((Nat.factorial 9 : ℕ) : ℝ)*2)) := by ring
    _ ≤ _ := by gcongr; norm_num [Nat.factorial]

/-- The product of `q` near `Q` and a factor `c` near `v`, with errors relative to `Q`. -/
theorem times_square {q c : W64} {Q v d V : ℝ} (fq : finite q) (hq : |real64 q - Q| ≤ Q/2^53 + tiny)
    (hc : Near c v d) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1) (hv : |v| ≤ V) (hd : d ≤ 1/2^53) (V1 : V ≤ 1) :
    finite (dmul q c) ∧ |real64 (dmul q c) - Q*v| ≤ Q*(d + 2*V/2^53 + 4/2^106) + 4*tiny := by
  have t := tiny_pos
  have t1 := tiny_small
  have V0 := (abs_nonneg _).trans hv
  have d0 := (abs_nonneg _).trans hc.2
  have c1 : |real64 c| ≤ V + d := hc.bound hv
  have a : |real64 q * real64 c - Q*v| ≤ (Q/2^53 + tiny)*(V + d) + Q*d := by
    rw [show real64 q * real64 c - Q*v = (real64 q - Q)*real64 c + Q*(real64 c - v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg Q0]
    have := hc.2
    gcongr
  have qv : |Q*v| ≤ Q*V := by rw [abs_mul, abs_of_nonneg Q0]; gcongr
  have qd : Q*d ≤ Q*(1/2^53) := by gcongr
  have qV : Q*V ≤ Q := by nlinarith
  have tv : tiny*(V + d) ≤ tiny*2 := by
    gcongr
    calc V + d ≤ 1 + 1/2^53 := add_le_add V1 hd
      _ ≤ 2 := by norm_num
  have s : |real64 q * real64 c| ≤ Q*V + ((Q/2^53 + tiny)*(V + d) + Q*d) := by
    have := abs_sum a qv
    rw [sub_add_cancel] at this
    linarith
  have x1 : (Q/2^53 + tiny)*(V + d) = Q*V/2^53 + Q*d/2^53 + tiny*(V + d) := by ring
  rw [x1] at a s
  have big : Q*V + (Q*V/2^53 + Q*d/2^53 + tiny*(V + d) + Q*d) ≤ 2^20 := by
    norm_num at t1 qd ⊢; linarith
  obtain ⟨f, e⟩ := dmul_spec fq hc.1 (in_range (s.trans big))
  refine ⟨f, ?_⟩
  have := abs_sum e a
  rw [sub_add_sub_cancel] at this
  refine this.trans ?_
  have := div_le_div_of_nonneg_right s (show (0:ℝ) ≤ 2^53 by positivity)
  norm_num at this qd ⊢
  linarith

variable {x : W64}

theorem square_spec (fx : finite x) (h : |real64 x| ≤ 0.003068) :
    finite (square x) ∧ |real64 (square x) - (real64 x)^2| ≤ (real64 x)^2/2^53 + tiny := by
  have q : (real64 x)^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  have := dmul_spec fx fx (in_range (by
    rw [← pow_two, abs_of_nonneg (sq_nonneg (real64 x))]; exact q.trans (by norm_num)))
  rwa [← pow_two, abs_of_nonneg (sq_nonneg (real64 x))] at this

theorem square_near (fx : finite x) (h : |real64 x| ≤ 0.003068) :
    Near (square x) ((real64 x)^2) (1/2^69) := by
  have q : (real64 x)^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  obtain ⟨f, e⟩ := square_spec fx h
  have t := tiny_small
  refine ⟨f, e.trans ?_⟩
  norm_num at *
  linarith

theorem polyA_spec (fx : finite x) (h : |real64 x| ≤ 0.003068) :
    finite (polyA (square x)) ∧
      |real64 (polyA (square x)) - (cos (real64 x) - 1)| ≤
        (real64 x)^2 * (1.502/2^53) + 4*tiny := by
  have q : (real64 x)^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  have q0 := sq_nonneg (real64 x)
  have nq := square_near fx h
  obtain ⟨fq, eq⟩ := square_spec fx h
  have p := cos_poly h
  generalize (real64 x)^2 = Q at *
  have c6 : Near (dneg 0x3f56c16c16c16c17#64) (-1/720) (1/2^60) :=
    Near.const (-1/720) (1/2^60) (by decide +kernel) (by norm_num) (by norm_num)
  have c4 : Near 0x3fa5555555555555#64 (1/24) (1/2^57) :=
    Near.const (1/24) (1/2^57) (by decide +kernel) (by norm_num) (by norm_num)
  have c2 : Near (dneg 0x3fe0000000000000#64) (-1/2) 0 :=
    Near.const (-1/2) 0 (by decide +kernel) (by norm_num) (by norm_num)
  have Qa : |Q| ≤ 1/2^16 := by rw [abs_of_nonneg q0]; exact q.trans (by norm_num)
  have a2 := nq.fma c6 c4 (X := 1/2^16) (Y := 1/720) (V := 1/20) (E := 1/2^56) Qa
    (by norm_num [abs_of_nonneg]) (by rw [abs_le]; constructor <;> norm_num at * <;> linarith)
    (by norm_num) (by norm_num)
  have v2 : |Q*(-1/720) + 1/24| ≤ 1/20 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have v1 : |Q*(Q*(-1/720) + 1/24) + -1/2| ≤ 1/2 := by
    have l := abs_le.mp v2
    rw [abs_le]
    constructor <;> norm_num at * <;> nlinarith
  have a1 := nq.fma a2 c2 (X := 1/2^16) (Y := 1/20) (V := 1/2) (E := 0.501/2^53) Qa v2 v1
    (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := times_square fq eq a1 q0 (q.trans (by norm_num)) v1 (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  rw [abs_sub_comm] at p
  have s := abs_sum e p
  rw [sub_add_sub_cancel] at s
  refine s.trans ?_
  norm_num at *
  linarith

theorem polyB_spec (fx : finite x) (h : |real64 x| ≤ 0.003068) :
    finite (polyB (square x)) ∧
      |real64 x * real64 (polyB (square x)) - (sin (real64 x) - real64 x)| ≤
        |real64 x| * ((real64 x)^2 * (0.64/2^53) + 4*tiny) := by
  have q : (real64 x)^2 ≤ 0.003068^2 := by rw [← sq_abs]; gcongr
  have q0 := sq_nonneg (real64 x)
  have nq := square_near fx h
  obtain ⟨fq, eq⟩ := square_spec fx h
  have p := sin_poly h
  have x0 := abs_nonneg (real64 x)
  generalize (real64 x)^2 = Q at *
  have c7 : Near (dneg 0x3f2a01a01a01a01a#64) (-1/5040) (1/2^60) :=
    Near.const (-1/5040) (1/2^60) (by decide +kernel) (by norm_num) (by norm_num)
  have c5 : Near 0x3f81111111111111#64 (1/120) (1/2^57) :=
    Near.const (1/120) (1/2^57) (by decide +kernel) (by norm_num) (by norm_num)
  have c3 : Near (dneg 0x3fc5555555555555#64) (-1/6) (1/2^56) :=
    Near.const (-1/6) (1/2^56) (by decide +kernel) (by norm_num) (by norm_num)
  have Qa : |Q| ≤ 1/2^16 := by rw [abs_of_nonneg q0]; exact q.trans (by norm_num)
  have b2 := nq.fma c7 c5 (X := 1/2^16) (Y := 1/5040) (V := 1/100) (E := 1/2^56) Qa
    (by norm_num [abs_of_nonneg]) (by rw [abs_le]; constructor <;> norm_num at * <;> linarith)
    (by norm_num) (by norm_num)
  have v2 : |Q*(-1/5040) + 1/120| ≤ 1/100 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have v1 : |Q*(Q*(-1/5040) + 1/120) + -1/6| ≤ 1/6 := by
    have l := abs_le.mp v2
    rw [abs_le]
    constructor <;> norm_num at * <;> nlinarith
  have b1 := nq.fma b2 c3 (X := 1/2^16) (Y := 1/100) (V := 1/6) (E := 0.3/2^53) Qa v2 v1
    (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := times_square fq eq b1 q0 (q.trans (by norm_num)) v1 (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  rw [abs_sub_comm] at p
  have e' := mul_le_mul_of_nonneg_left e x0
  rw [← abs_mul, mul_sub] at e'
  have s := abs_sum e' p
  rw [sub_add_sub_cancel] at s
  refine s.trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ x0
  have t := tiny_pos
  norm_num
  linarith

end AsIfReal.Math64.SineCore
