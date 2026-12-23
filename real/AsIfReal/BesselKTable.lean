import AsIfReal.BesselKCells
import AsIfReal.BesselKNear
import AsIf.MathCore.BesselKTable

/-!
The start of the chain of cells at `2^52`, from the polynomials in `1/x`, and what the chain gives: on every cell the
polynomials are within `2^-72` of `e^x*K_n x` or `K_n x`.
-/

namespace AsIfReal.BesselK
open Real Set
open AsIf AsIf.Erf AsIf.BesselK AsIf.Poly AsIfReal.Erf
open AsIf.Sweep (forceNat_eq)
open AsIf.EFT.Lane (finite forceInt_eq)
open AsIfReal.BesselI (sqrt_shift abs_le_pair real_of_val)
open AsIf.Arc (lineFrom)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Constants -/

/-- `√(π/2)` to 127 bits. -/
def halfRoot : ℕ := 426480701141192509810874357198839672367

theorem root_near : |√(π/2) - (halfRoot:ℝ)/2^128| ≤ 1/2^127 := by
  have p := abs_le.mp Trig.pi_near
  have h : (((halfRoot:ℚ)-2)/2^128)^2*2 ≤ Trig.piT - 1/2^320 ∧ Trig.piT + 1/2^320 ≤ (((halfRoot:ℚ)+2)/2^128)^2*2 := by
    decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h1 h2
  generalize (Trig.piT : ℝ) = q at *
  generalize (halfRoot : ℝ) = c at *
  have lo : (c-2)/2^128 ≤ √(π/2) := le_sqrt_of_sq_le (by linarith [p.1])
  have c0 : 0 ≤ (c+2)/2^128 := by
    by_contra h
    have := (sqrt_nonneg (π/2)).trans' (le_of_lt (not_le.mp h))
    have : (c-2)/2^128 ≤ (c+2)/2^128 := by gcongr; linarith
    have l2 : (c+2)/2^128 < 0 := not_le.mp h
    have l3 : ((c+2)/2^128)^2 ≤ ((c-2)/2^128)^2 := by nlinarith
    have : (0:ℝ) < 1/2^320 := by positivity
    linarith
  have hi : √(π/2) ≤ (c+2)/2^128 := by rw [sqrt_le_left c0]; linarith [p.2]
  have e : (2:ℝ)/2^128 = 1/2^127 := by norm_num
  rw [sub_div] at lo
  rw [add_div] at hi
  rw [abs_le]; constructor <;> linarith

/-- `e^(-1)` as a sum. -/
def expSum : ℚ := ∑ m ∈ Finset.range 40, (-1)^m/(m.factorial : ℚ)

theorem expTop_near : (expTop:ℝ) ≤ 2^288*exp (-104) ∧ 2^288*exp (-104) ≤ expTop+2 := by
  have b := Real.exp_bound (x := -1) (by norm_num) (n := 40) (by norm_num)
  have e : ∑ m ∈ Finset.range 40, (-1:ℝ)^m/(m.factorial:ℝ) = (expSum:ℝ) := by unfold expSum; push_cast; rfl
  have t : |(-1:ℝ)|^40*((40:ℕ).succ/((40:ℕ).factorial*(40:ℕ))) = ((41/((Nat.factorial 40 : ℕ)*40) : ℚ) : ℝ) := by
    push_cast; norm_num
  rw [e, t] at b
  have pw : exp (-104:ℝ) = exp (-1)^104 := by rw [← exp_natCast_mul]; norm_num
  have h : (0:ℚ) ≤ expSum - 41/((Nat.factorial 40 : ℕ)*40) ∧
      (expTop:ℚ) ≤ 2^288*(expSum - 41/((Nat.factorial 40 : ℕ)*40))^104 ∧
      2^288*(expSum + 41/((Nat.factorial 40 : ℕ)*40))^104 ≤ expTop+2 := by decide +kernel
  generalize (41/((Nat.factorial 40 : ℕ)*40) : ℚ) = δ at *
  have h0 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.2.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2.2
  push_cast at h0 h1 h2
  have b := abs_le.mp b
  rw [pw]
  constructor
  · refine h1.trans ?_
    gcongr; linarith
  · refine le_trans ?_ h2
    gcongr; linarith

/-! ### The start at 2^52 -/

/-- The polynomial in `1/x` at `2^52`, in units of `2^-1828`. -/
def starAt (n : ℕ) : ℤ := eval (lineFrom 48 36 (star n 0)) (1-2^48)

theorem starAt_near : ∀ n < 2, (star n 0).length ≤ 37 ∧ (starAt n).natAbs ≤ 2^1829 ∧
    ((cond (Nat.beq n 0) top0 top1)*2^1822 - starAt n*halfRoot).natAbs ≤ 2^36*2^1822 := by decide +kernel

/-- Used for exponents that are too large for `positivity`. -/
theorem two_pow (n : ℕ) : (0:ℝ) < 2^n := by positivity

theorem top_split {s T c Q : ℝ} (Q0 : 0 < Q) (a1 : |s| ≤ 2^7*Q) (a2 : |T*Q - s*c| ≤ 2^36*Q) :
    |s/(2^6*Q)| ≤ 2 ∧ |T - 2^134*(s/(2^6*Q)*(c/2^128))| ≤ 2^36 := by
  have P0 : 0 < 2^6*Q := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = s/(2^6*Q) := ⟨_, rfl⟩
  have e1 : s = σ*(2^6*Q) := by rw [hσ]; field_simp
  rw [← hσ]
  rw [e1] at a1 a2
  constructor
  · rw [abs_mul, abs_of_pos P0] at a1
    exact le_of_mul_le_mul_right (a1.trans (le_of_eq (by ring))) P0
  · rw [show T*Q - σ*(2^6*Q)*c = (T - 2^134*(σ*(c/2^128)))*Q by ring, abs_mul, abs_of_pos Q0] at a2
    exact le_of_mul_le_mul_right a2 Q0

theorem S_at {n : ℕ} (hn : n < 2) : S n 0 (2^52) = starAt n/2^1828 := by
  have h := ev_line 48 36 (star n 0) ((1-2^48 : ℤ) : ℝ) (starAt_near n hn).1
  rw [ev_int] at h
  unfold S starAt
  rw [h]
  rw [show starC 0 = 16 from rfl, show starS 0 = 1 from rfl]
  rw [show ((1-2^48 : ℤ) : ℝ)/2^48 = 16/2^52-1 by push_cast; norm_num]
  rw [show ((16:ℕ):ℝ)/2^52-((1:ℕ):ℝ) = 16/2^52-1 by norm_num, show (2:ℝ)^1828 = 2^(48*36)*2^100 by rw [show (1828:ℕ) = 48*36+100 by norm_num, pow_add]]
  field_simp

theorem top_near {n : ℕ} (hn : n < 2) : |((cond (Nat.beq n 0) top0 top1 : ℤ) : ℝ) - 2^160*Y true n (2^52)| ≤ 2^37 := by
  obtain ⟨-, a1, a2⟩ := starAt_near n hn
  have s := ((star_near hn (x := 2^52)).1 (by norm_num))
  rw [S_at hn, show (2:ℝ)^1828 = 2^6*2^1822 by rw [show (1828:ℕ) = 6+1822 from rfl, pow_add]] at s
  have y : Y true n (2^52) = G n (2^52)*√(π/2)/2^26 := by
    unfold Y
    rw [Bool.cond_true, G_eq n (by positivity), show (2:ℝ)^52 = (2^26)^2 by norm_num, sqrt_sq (by positivity)]
  rw [y]
  have r := root_near
  have r0 := root_pos
  have r1 : √(π/2) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have a1 : |(starAt n : ℝ)| ≤ 2^7*2^1822 := by
    rw [show (1829:ℕ) = 7+1822 from rfl, pow_add] at a1
    have : ((starAt n).natAbs : ℝ) ≤ (2^7*2^1822 : ℕ) := Nat.cast_le.mpr a1
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have a2 : |((cond (Nat.beq n 0) top0 top1 : ℤ) : ℝ)*2^1822 - starAt n*halfRoot| ≤ 2^36*2^1822 := by
    have : ((((cond (Nat.beq n 0) top0 top1)*2^1822 - starAt n*halfRoot).natAbs : ℕ) : ℝ) ≤ (2^36*2^1822 : ℕ) := Nat.cast_le.mpr a2
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  generalize ((cond (Nat.beq n 0) top0 top1 : ℤ) : ℝ) = T at *
  generalize (halfRoot : ℝ) = c at *
  generalize √(π/2) = ρ at *
  generalize G n (2^52) = g at *
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 1822 := ⟨_, rfl⟩
  rw [← hN] at s a1 a2
  obtain ⟨σ2, b2⟩ := top_split (two_pow N) a1 a2
  generalize (starAt n : ℝ)/(2^6*2^N) = σ at *
  have b3 : |(g - σ)*ρ| ≤ 1/2^83/2^52*2 := by
    rw [abs_mul, abs_of_pos r0]; gcongr
  have b4 : |σ*(ρ - c/2^128)| ≤ 2*(1/2^127) := by rw [abs_mul]; gcongr
  have b2 := abs_le.mp b2
  have b3 := abs_le.mp b3
  have b4 := abs_le.mp b4
  have e2 : T - 2^160*(g*ρ/2^26) = (T - 2^134*(σ*(c/2^128))) - 2^134*((g-σ)*ρ) - 2^134*(σ*(ρ - c/2^128)) := by
    field_simp; ring
  rw [e2, abs_le]
  constructor <;> norm_num at b2 b3 b4 ⊢ <;> linarith

theorem hold_of {low v : Bool} {U : ℕ} {x : ℝ} {P Q : ℤ} {E : ℕ} {a b : ℝ} (h0 : |P - 2^U*Y v 0 x| ≤ a)
    (h1 : |cond low (4*x) 1*(Q - 2^U*Y v 1 x)| ≤ b) (h : a+b ≤ E) : Hold low v U x P Q E := by
  have := sqrt_shift 0 0 (P - 2^U*Y v 0 x) (cond low (4*x) 1*(Q - 2^U*Y v 1 x))
  simp only [zero_add] at this
  unfold Hold
  refine this.trans ?_
  rw [show √((0:ℝ)^2+0^2) = 0 by norm_num, zero_add]
  linarith

theorem top_hold : Hold false true 160 (wid (cellS true 815)*(cellA true 815+1)/2) top0 top1 (2^38) := by
  have e : wid (cellS true 815)*((cellA true 815 : ℕ)+1)/2 = (2:ℝ)^52 := by
    rw [show cellS true 815 = 101 by decide, show cellA true 815 = 31 by decide]; unfold wid; norm_num
  rw [e]
  have h0 := top_near (n := 0) (by norm_num)
  have h1 := top_near (n := 1) (by norm_num)
  refine hold_of h0 (b := 2^37) ?_ (by norm_num)
  rw [Bool.cond_false, one_mul]; exact h1

/-! ### The other starts -/

theorem scaled_small {n : ℕ} (hn : n < 2) : 0 ≤ Y true n 104 ∧ Y true n 104 ≤ 1 := by
  have r : real 0x42d00000#32 = 104 := by have := real_of_val (w := 0x42d00000#32) (z := 104) (by decide +kernel); rw [this]; norm_num
  obtain ⟨A, g⟩ := far_poly (n := n) (r := 0) hn (a := 0x42d00000#32) (by unfold finite; decide +kernel)
    (.inl ⟨rfl, by rw [r]; norm_num⟩) (by rw [r]; norm_num)
  have m := g.most
  have l := g.least
  rw [r] at m l
  have r0 := root_pos
  have r1 : √(π/2) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have s : 10 ≤ √(104:ℝ) := le_sqrt_of_sq_le (by norm_num)
  unfold Y
  rw [Bool.cond_true, G_eq n (by norm_num)]
  have p : 0 < √(104:ℝ) := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_one p]
  calc G n 104*√(π/2) ≤ 1.2*2 := by gcongr
    _ ≤ √104 := by linarith

theorem floor_two (a : ℤ) (k : ℕ) : |((a/2^k : ℤ) : ℝ) - a/2^k| ≤ 1 := by
  have := floor_near a (Nat.two_pow_pos k); push_cast at this; exact this

/-- From `e^x*K_n x` to `K_n x` at 104. -/
theorem plain_hold {P Q : ℤ} {E : ℕ} (h : Hold false true 160 104 P Q E) :
    Hold false false 288 104 (P*expTop/2^160) (Q*expTop/2^160) (E*expTop.toNat/2^160+2^32) := by
  obtain ⟨t0, t1⟩ := expTop_near
  have T0 : 0 ≤ expTop := by decide +kernel
  have Tn : ((expTop.toNat : ℕ) : ℝ) = expTop := by exact_mod_cast Int.toNat_of_nonneg T0
  have T0' : (0:ℝ) ≤ expTop := by exact_mod_cast T0
  have y (n : ℕ) : 2^288*Y false n 104 = 2^288*exp (-104)*Y true n 104 := by
    unfold Y
    rw [Bool.cond_false, Bool.cond_true, one_mul, ← mul_assoc (2^288*exp (-104)), mul_assoc (2^288 : ℝ) (exp (-104)), ← exp_add]
    norm_num
  have part (R : ℤ) {n : ℕ} (hn : n < 2) : |((R*expTop/2^160 : ℤ) : ℝ) - 2^288*Y false n 104 - (R - 2^160*Y true n 104)*(expTop/2^160)| ≤ 3 := by
    obtain ⟨y0, y1⟩ := scaled_small hn
    have f := abs_le.mp (floor_two (R*expTop) 160)
    rw [y]
    rw [Int.cast_mul] at f
    generalize Y true n 104 = Y at *
    generalize 2^288*exp (-104) = W at *
    generalize ((R*expTop/2^160 : ℤ) : ℝ) = F at *
    generalize (expTop : ℝ) = T at *
    have e : F - W*Y - (R - 2^160*Y)*(T/2^160) = (F - R*T/2^160) - (W-T)*Y := by field_simp; ring
    have b0 : 0 ≤ (W-T)*Y := mul_nonneg (by linarith) y0
    have b1 : (W-T)*Y ≤ 2*1 := mul_le_mul (by linarith) y1 y0 (by norm_num)
    rw [e, abs_le]; constructor <;> linarith
  have p0 := part P (n := 0) (by norm_num)
  have p1 := part Q (n := 1) (by norm_num)
  unfold Hold at h ⊢
  simp only [Bool.cond_false, one_mul] at h ⊢
  generalize ((P*expTop/2^160 : ℤ) : ℝ) - 2^288*Y false 0 104 = a at *
  generalize ((Q*expTop/2^160 : ℤ) : ℝ) - 2^288*Y false 1 104 = b at *
  generalize (P:ℝ) - 2^160*Y true 0 104 = c at *
  generalize (Q:ℝ) - 2^160*Y true 1 104 = d at *
  have s := sqrt_shift (c*(expTop/2^160)) (d*(expTop/2^160)) (a - c*(expTop/2^160)) (b - d*(expTop/2^160))
  have q : √((c*(expTop/2^160))^2 + (d*(expTop/2^160))^2) = √(c^2+d^2)*((expTop:ℝ)/2^160) := by
    rw [show (c*((expTop:ℝ)/2^160))^2 + (d*(expTop/2^160))^2 = (c^2+d^2)*(expTop/2^160)^2 by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
  rw [q, add_sub_cancel, add_sub_cancel] at s
  have k : √(c^2+d^2)*((expTop:ℝ)/2^160) ≤ E*(expTop/2^160) := by gcongr
  have n := nat_div_lt (E*expTop.toNat) (2^160) (by positivity)
  push_cast at n ⊢
  rw [Tn, mul_div_assoc] at n
  linarith

theorem widen {a b E : ℝ} (h : √(a^2+b^2) ≤ E) : √(a^2+(8*b)^2) ≤ 8*E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  have S := sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  rw [sqrt_le_left (by positivity), mul_pow 8 (√(a^2+b^2)), S]
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- The weight below 2 is `4x`. -/
theorem low_scaled {P Q : ℤ} {E : ℕ} (h : Hold false true 160 2 P Q E) : Hold true true 160 2 P Q (8*E) := by
  unfold Hold at h ⊢
  rw [Bool.cond_false, one_mul] at h
  rw [Bool.cond_true, show (4*2:ℝ) = 8 by norm_num]
  push_cast
  exact widen h

theorem low_plain {P Q : ℤ} {E : ℕ} (h : Hold false false 288 2 P Q E) :
    Hold true false 160 2 (P/2^128) (Q/2^128) (8*(E/2^128+3)) := by
  unfold Hold at h ⊢
  rw [Bool.cond_false, one_mul] at h
  rw [Bool.cond_true, show (4*2:ℝ) = 8 by norm_num]
  have f0 := floor_two P 128
  have f1 := floor_two Q 128
  generalize ((P/2^128 : ℤ) : ℝ) = F at *
  generalize ((Q/2^128 : ℤ) : ℝ) = H at *
  generalize Y false 0 2 = y at *
  generalize Y false 1 2 = z at *
  have s := sqrt_shift ((P-2^288*y)/2^128) (8*((Q-2^288*z)/2^128)) (F-P/2^128) (8*(H-Q/2^128))
  rw [show ((P:ℝ)-2^288*y)/2^128 + (F-P/2^128) = F-2^160*y by field_simp; ring,
    show 8*(((Q:ℝ)-2^288*z)/2^128) + 8*(H-Q/2^128) = 8*(H-2^160*z) by field_simp; ring,
    abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num)] at s
  have w : √(((P-2^288*y)/2^128)^2+(8*((Q-2^288*z)/2^128))^2) ≤ 8*(E/2^128) := by
    refine widen ?_
    rw [div_pow, div_pow, ← add_div, sqrt_div (by positivity), sqrt_sq (by positivity)]
    gcongr
  have n := nat_div_lt E (2^128) (by positivity)
  push_cast at n ⊢
  linarith

/-! ### The cells -/

theorem cell_low (v : Bool) {j : ℕ} (h : j < 424) : cellA v j = 17+2*(j%8) ∧ cellS v j = j/8 := by
  have : Nat.blt j 424 = true := Nat.blt_eq.mpr h
  unfold cellA cellS; rw [this, Bool.or_true]; exact ⟨rfl, rfl⟩

theorem cell_high {j : ℕ} (h : 424 ≤ j) : cellA false j = 2*(j-416)+1 ∧ cellS false j = 53 := by
  have : Nat.blt j 424 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  unfold cellA cellS; rw [this]; exact ⟨rfl, rfl⟩

theorem shape_far {v : Bool} {a s : ℕ} (h1 : 17 ≤ a) (h2 : 51 ≤ s) (h3 : v = true ∨ s ≤ 53) : Shape false v a s :=
  And.intro h1 (And.intro h2 h3)

theorem shape_low {v : Bool} {a s : ℕ} (h1 : 17 ≤ a) (h2 : a ≤ 31) (h3 : s ≤ 50) : Shape true v a s :=
  And.intro h1 (And.intro h2 h3)

/-- Every cell of the list is good; the first is the cell `i`. -/
def Cells (v : Bool) (U i : ℕ) (l : List (ℤ × ℤ)) : Prop :=
  ∀ j c, l[j]? = some c → CellOk v U (cellA v (i-j)) (cellS v (i-j)) c.1 c.2

theorem seg_sound {low v : Bool} {U i k : ℕ} {l : List (ℤ × ℤ)} {m : ℕ → Mark} (h : seg low v U i l m k = true) (k1 : 40*k < l.length)
    (len : l.length ≤ i+1) (sh : ∀ j ≤ i, i < j + l.length → Shape low v (cellA v j) (cellS v j)) (hv : v = false → i < 520)
    (start : Hold low v U (wid (cellS v (i-40*k))*(cellA v (i-40*k)+1)/2) (m k).P (m k).Q (m k).E) :
    (∀ j c, 40*k ≤ j → j < 40*k+40 → l[j]? = some c → CellOk v U (cellA v (i-j)) (cellS v (i-j)) c.1 c.2) ∧
    Hold low v U (wid (cellS v (i-40*k+1-min 40 (l.length-40*k)))*(cellA v (i-40*k+1-min 40 (l.length-40*k))-1)/2)
      (m (k+1)).P (m (k+1)).Q (m (k+1)).E := by
  simp only [seg, forceInt_eq, forceNat_eq] at h
  have L : ((l.drop (40*k)).take 40).length = min 40 (l.length-40*k) := by rw [List.length_take, List.length_drop]
  obtain ⟨c, P, Q, E, e, H⟩ := cells_sound h (by rw [L]; omega) (fun j a b => sh j (by omega) (by rw [L] at b; omega))
    (fun e => by have := hv e; omega) start
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at e
  obtain ⟨⟨rfl, rfl⟩, e⟩ := e
  refine ⟨fun j x a b hx => ?_, ?_⟩
  · have := c (j-40*k) x (by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 40*k+(j-40*k) = j by omega]; exact hx)
    rwa [show i-40*k-(j-40*k) = i-j by omega] at this
  · rcases H with H | H
    · have := congrArg List.length H
      rw [L, List.length_nil] at this
      omega
    · rw [L] at H
      unfold Hold at H ⊢
      exact H.trans (by exact_mod_cast e)

/-- The parts of a chain give the whole chain. -/
theorem segs_sound {low v : Bool} {U i K : ℕ} {l : List (ℤ × ℤ)} {m : ℕ → Mark} (h : ∀ k < K, seg low v U i l m k = true)
    (K1 : 40*(K-1) < l.length) (K2 : l.length ≤ 40*K)
    (len : l.length ≤ i+1) (sh : ∀ j ≤ i, i < j + l.length → Shape low v (cellA v j) (cellS v j)) (hv : v = false → i < 520)
    (start : Hold low v U (wid (cellS v i)*(cellA v i+1)/2) (m 0).P (m 0).Q (m 0).E) :
    Cells v U i l ∧ Hold low v U (wid (cellS v (i+1-l.length))*(cellA v (i+1-l.length)-1)/2) (m K).P (m K).Q (m K).E := by
  have all : ∀ k < K, Hold low v U (wid (cellS v (i-40*k))*(cellA v (i-40*k)+1)/2) (m k).P (m k).Q (m k).E := by
    intro k
    induction k with
    | zero => exact fun _ => start
    | succ k ih =>
      intro hk
      have s := (seg_sound (h k (by omega)) (by omega) len sh hv (ih (by omega))).2
      rw [show i-40*k+1-min 40 (l.length-40*k) = i-40*(k+1)+1 by omega] at s
      rwa [cell_next v (fun e => by have := hv e; omega)] at s
  constructor
  · intro j c hc
    have hj : j < l.length := (List.getElem?_eq_some_iff.mp hc).1
    have := Nat.div_add_mod j 40
    have := Nat.mod_lt j (show 0 < 40 by norm_num)
    exact (seg_sound (h (j/40) (by omega)) (by omega) len sh hv (all _ (by omega))).1 j c (by omega) (by omega) hc
  · obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
    have s := (seg_sound (h k (by omega)) (by omega) len sh hv (all k (by omega))).2
    rwa [show i-40*k+1-min 40 (l.length-40*k) = i+1-l.length by omega] at s

theorem hold_at {low v : Bool} {U a s i n k : ℕ} {P Q : ℤ} {E : ℕ} {l : List (ℤ × ℤ)} (len : l.length = n)
    (h : Hold low v U (wid (cellS v (i+1-l.length))*(cellA v (i+1-l.length)-1)/2) P Q E)
    (hs : cellS v (i+1-n) = s) (ha : cellA v (i+1-n) = a) (e : wid s*(a-1)/2 = k) : Hold low v U k P Q E := by
  rw [len, hs, ha, e] at h; exact h

theorem lengths : vFar.length = 363 ∧ vMid.length = 45 ∧ vLow.length = 408 ∧ kTop.length = 112 ∧ kLow.length = 408 := by decide +kernel

/-- **The polynomials of all cells are near `e^x*K_n x`, or `K_n x`, for `n = 0` and `n = 1`.** -/
theorem all_cells : (Cells true 160 815 vFar ∧ Cells true 160 452 vMid ∧ Cells true 160 407 vLow) ∧
    Cells false 288 519 kTop ∧ Cells false 160 407 kLow := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lengths
  have shape1 (j : ℕ) (h : 408 ≤ j) : Shape false true (cellA true j) (cellS true j) :=
    shape_far (by change 17 ≤ 17+2*(j%8); omega) (by change 51 ≤ j/8; omega) (.inl rfl)
  have shape2 (v : Bool) (j : ℕ) (h : j ≤ 407) : Shape true v (cellA v j) (cellS v j) := by
    obtain ⟨a, s⟩ := cell_low v (j := j) (by omega)
    rw [a, s]; exact shape_low (by omega) (by omega) (by omega)
  obtain ⟨c1, H1⟩ := segs_sound far_ok (by rw [l1]; norm_num) (by rw [l1]; norm_num) (by rw [l1]; norm_num)
    (fun j _ h => shape1 j (by rw [l1] at h; omega)) (by simp) top_hold
  have H1 := hold_at (k := 104) l1 H1 (s := 56) (a := 27) (by decide) (by decide) (by unfold wid; norm_num)
  obtain ⟨c2, H2⟩ := segs_sound mid_ok (by rw [l2]; norm_num) (by rw [l2]; norm_num) (by rw [l2]; norm_num)
    (fun j _ h => shape1 j (by rw [l2] at h; omega)) (by simp)
    (by rw [show cellS true 452 = 56 by decide, show cellA true 452 = 25 by decide,
          show wid 56*((25:ℕ)+1)/2 = ((104:ℕ):ℝ) by unfold wid; norm_num]; exact H1)
  have H2 := hold_at (k := 2) l2 H2 (s := 51) (a := 17) (by decide) (by decide) (by unfold wid; norm_num)
  obtain ⟨c3, -⟩ := segs_sound low_ok (by rw [l3]; norm_num) (by rw [l3]; norm_num) (by rw [l3])
    (fun j h _ => shape2 true j h) (by simp)
    (by rw [show cellS true 407 = 50 by decide, show cellA true 407 = 31 by decide,
          show wid 50*((31:ℕ)+1)/2 = (2:ℝ) by unfold wid; norm_num]; exact low_scaled (by exact_mod_cast H2))
  obtain ⟨c4, H4⟩ := segs_sound top_ok (by rw [l4]; norm_num) (by rw [l4]; norm_num) (by rw [l4]; norm_num) (fun j h5 h => by
      rw [l4] at h
      rcases Nat.lt_or_ge j 424 with c | c
      · obtain ⟨a, s⟩ := cell_low false c
        rw [a, s]; exact shape_far (by omega) (by omega) (.inr (by omega))
      · obtain ⟨a, s⟩ := cell_high c
        rw [a, s]; exact shape_far (by omega) (by omega) (.inr (by omega))) (by simp)
    (by rw [show cellS false 519 = 53 by decide, show cellA false 519 = 207 by decide,
          show wid 53*((207:ℕ)+1)/2 = (104:ℝ) by unfold wid; norm_num]; exact plain_hold (by exact_mod_cast H1))
  have H4 := hold_at (k := 2) l4 H4 (s := 51) (a := 17) (by decide) (by decide) (by unfold wid; norm_num)
  obtain ⟨c5, -⟩ := segs_sound plain_ok (by rw [l5]; norm_num) (by rw [l5]; norm_num) (by rw [l5])
    (fun j h _ => shape2 false j h) (by simp)
    (by rw [show cellS false 407 = 50 by decide, show cellA false 407 = 31 by decide,
          show wid 50*((31:ℕ)+1)/2 = (2:ℝ) by unfold wid; norm_num]; exact low_plain (by exact_mod_cast H4))
  exact ⟨⟨c1, c2, c3⟩, c4, c5⟩

end AsIfReal.BesselK
