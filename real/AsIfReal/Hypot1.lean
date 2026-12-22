import AsIfReal.Softsign
import AsIf.MathCore.Hypot1Points
import AsIf.MathCore.Hypot1Clear

/-!
`sqrt(1+x^2)` on real numbers. The first part turns a sweep of a square root of a quadratic into
distances from the midpoints. `sqrt1pm1f`, `rsqrt1pf` and `lorentz_gammaf` use it too.
-/

namespace AsIfReal.Hypot1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- `y` is the function of the significand `m` that the curve describes. -/
def Curved (q : Curve) (m : ℕ) (y : ℝ) : Prop :=
  if q.inv = true then y^2 * q.S m = q.C
  else if q.neg = true then (q.shift - y)^2 * q.C = q.S m ∧ y ≤ q.shift
  else (y + q.shift)^2 * q.C = q.S m

/-- The binade of `y`, and the lower bound of the root. -/
theorem curve_binade {q : Curve} {u : CurveRun} {m : ℕ} {y : ℝ} (hC : 0 < q.C) (hy : 0 < y)
    (big : q.neg = true → 2^65 ≤ q.shift*2^u.h) (c : Curved q m y)
    (i : u.inside q (q.S m) = true) :
    2^24 ≤ y*(2^u.h/2^40) ∧ y*(2^u.h/2^40) ≤ 2^25 := by
  suffices 2^64 ≤ y*2^u.h ∧ y*2^u.h ≤ 2^65 by
    generalize (2:ℝ)^u.h = H at *
    constructor <;> norm_num at * <;> linarith
  have H : (0:ℝ) < 2^u.h := by positivity
  have C0 : (0:ℝ) < q.C := by exact_mod_cast hC
  have sq : (2:ℝ)^(2*u.h) = 2^u.h*2^u.h := by rw [two_mul, pow_add]
  unfold Curved at c
  unfold CurveRun.inside at i
  rw [Bool.and_eq_true] at i
  have i := i.2
  split at c
  · rename_i inv
    rw [ite_eq_left inv, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq] at i
    obtain ⟨⟨S0, i0⟩, i1⟩ := i
    have S0 : (0:ℝ) < q.S m := by exact_mod_cast S0
    have i0 : (2^128 * q.S m : ℝ) ≤ q.C*2^(2*u.h) := by exact_mod_cast i0
    have i1 : (q.C*2^(2*u.h) : ℝ) ≤ 2^130 * q.S m := by exact_mod_cast i1
    rw [← c, sq] at i0 i1
    have i0 : (2^64:ℝ)^2 ≤ (y*2^u.h)^2 := by
      apply le_of_mul_le_mul_right _ S0
      calc (2^64:ℝ)^2 * q.S m = 2^128 * q.S m := by norm_num
        _ ≤ _ := i0
        _ = _ := by ring
    have i1 : (y*2^u.h)^2 ≤ (2^65:ℝ)^2 := by
      apply le_of_mul_le_mul_right _ S0
      calc (y*2^u.h)^2 * q.S m = y^2 * q.S m * (2^u.h*2^u.h) := by ring
        _ ≤ _ := i1
        _ = _ := by norm_num
    exact ⟨le_of_sq_le_sq i0 (by positivity), le_of_sq_le_sq i1 (by positivity)⟩
  rename_i inv
  rw [ite_eq_right inv] at i
  split at c
  · rename_i neg
    rw [ite_eq_left neg, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at i
    obtain ⟨i0, i1⟩ := i
    obtain ⟨c, le⟩ := c
    have i0 : (q.C*(q.shift*2^u.h - 2^65)^2 : ℝ) ≤ q.S m*2^(2*u.h) := by exact_mod_cast i0
    have i1 : (q.S m*2^(2*u.h) : ℝ) ≤ q.C*(q.shift*2^u.h - 2^64)^2 := by exact_mod_cast i1
    rw [← c, sq] at i0 i1
    have big : (2^65:ℝ) ≤ q.shift*2^u.h := by exact_mod_cast big neg
    have i0 : (q.shift*2^u.h - 2^65 : ℝ)^2 ≤ ((q.shift-y)*2^u.h)^2 := by
      apply le_of_mul_le_mul_left _ C0
      refine i0.trans (le_of_eq ?_); ring
    have i1 : ((q.shift-y)*2^u.h)^2 ≤ (q.shift*2^u.h - 2^64 : ℝ)^2 := by
      apply le_of_mul_le_mul_left _ C0
      refine le_trans (le_of_eq ?_) i1; ring
    have i0 := le_of_sq_le_sq i0 (mul_nonneg (by linarith) H.le)
    have i1 := le_of_sq_le_sq i1 (by norm_num at big ⊢; linarith)
    constructor <;> linarith
  · rename_i neg
    rw [ite_eq_right neg, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at i
    obtain ⟨i0, i1⟩ := i
    have i0 : (q.C*(2^64+q.shift*2^u.h)^2 : ℝ) ≤ q.S m*2^(2*u.h) := by exact_mod_cast i0
    have i1 : (q.S m*2^(2*u.h) : ℝ) ≤ q.C*(2^65+q.shift*2^u.h)^2 := by exact_mod_cast i1
    rw [← c, sq] at i0 i1
    have s0 : (0:ℝ) ≤ q.shift := Nat.cast_nonneg _
    have i0 : (2^64+q.shift*2^u.h : ℝ)^2 ≤ ((y+q.shift)*2^u.h)^2 := by
      apply le_of_mul_le_mul_left _ C0
      refine i0.trans (le_of_eq ?_); ring
    have i1 : ((y+q.shift)*2^u.h)^2 ≤ (2^65+q.shift*2^u.h : ℝ)^2 := by
      apply le_of_mul_le_mul_left _ C0
      refine le_trans (le_of_eq ?_) i1; ring
    have i0 := le_of_sq_le_sq i0 (by positivity)
    have i1 := le_of_sq_le_sq i1 (by positivity)
    constructor <;> linarith

/-- Two square roots with a small difference of their squares. -/
theorem root_close {P Y E : ℝ} (hP : 0 ≤ P) (hY : 0 < Y) (h : |P^2 - Y^2| ≤ E*Y) : |P - Y| ≤ E := by
  have e : |P^2 - Y^2| = |P-Y| * (P+Y) := by
    rw [show P^2 - Y^2 = (P-Y)*(P+Y) by ring, abs_mul, abs_of_pos (by linarith : 0 < P+Y)]
  rw [e] at h
  have := mul_le_mul_of_nonneg_left (by linarith : Y ≤ P+Y) (abs_nonneg (P-Y))
  exact le_of_mul_le_mul_right (this.trans h) hY

/-- The sign of the curve. -/
noncomputable def curveSign (q : Curve) : ℝ := if q.neg = true then -1 else 1

/-- The checked cubic is close to `y`. -/
theorem curve_near {q : Curve} {u : CurveRun} {m n X : ℕ} {y : ℝ} {c0 c1 c2 c3 : ℤ}
    (hC : 0 < q.C) (hy : 0 < y) (low0 : 0 < u.low)
    (exact : q.inv = false → u.one*u.one/q.C*q.C = u.one*u.one)
    (neg : q.neg = true → q.inv = false) (c : Curved q m y) (i : u.inside q (q.S m) = true)
    (Xn : X + n = m) (nB : n ≤ 2^u.k-1)
    (good : if q.inv = true then
        InvGood q (u.one*u.one*q.C) (2^u.k-1) (u.R*u.low) 0 X c0 c1 c2 c3
      else RootGood q (u.one*u.one/q.C) (2^u.k-1) (u.R*u.low)
        ((q.shift*u.one : ℕ) : ℤ) X c0 c1 c2 c3) :
    |(cubicAt c0 c1 c2 c3 n : ℝ) - curveSign q * (y*u.one)| ≤ u.R := by
  have C0 : (0:ℝ) < q.C := by exact_mod_cast hC
  have o0 : (0:ℝ) < u.one := by unfold CurveRun.one; positivity
  have R0 : (0:ℝ) ≤ u.R := Nat.cast_nonneg _
  have L0 : (0:ℝ) < u.low := by exact_mod_cast low0
  have Sm : q.S (X + n) = q.S m := by rw [← Xn]; push_cast; rfl
  unfold CurveRun.inside CurveRun.scale at i
  rw [Bool.and_eq_true, decide_eq_true_eq] at i
  have i := i.1
  unfold Curved at c
  split at good
  · rename_i inv
    rw [ite_eq_left inv] at c i
    have sign : curveSign q = 1 := by
      unfold curveSign
      exact ite_eq_right fun n => by rw [neg n] at inv; cases inv
    obtain ⟨pos, g⟩ := good n nB
    rw [Sm] at g
    rw [Int.add_zero] at pos g
    have pos : (0:ℝ) ≤ (cubicAt c0 c1 c2 c3 n : ℝ) := by exact_mod_cast pos
    have S0 : (0:ℝ) < q.S m := by
      have : 0 < y^2 := by positivity
      by_contra neg
      have := mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.mp neg)
      linarith
    have g : (((cubicAt c0 c1 c2 c3 n*cubicAt c0 c1 c2 c3 n*q.S m -
        ((u.one*u.one*q.C : ℕ) : ℤ)).natAbs : ℕ) : ℝ) ≤ (u.R*u.low : ℕ) := by exact_mod_cast g
    rw [← abs_int] at g
    have i : ((u.low*u.low : ℕ) : ℝ) ≤ (u.one*u.one*q.C : ℕ)*q.S m := by exact_mod_cast i
    push_cast at g i
    generalize (cubicAt c0 c1 c2 c3 n : ℝ) = P at *
    have L : (u.low:ℝ) ≤ y*u.one*q.S m := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [← c] at i
      calc (u.low:ℝ)^2 = u.low*u.low := by ring
        _ ≤ _ := i
        _ = _ := by ring
    rw [sign, one_mul]
    refine root_close pos (by positivity) ?_
    apply le_of_mul_le_mul_right _ S0
    calc |P^2 - (y*u.one)^2| * q.S m = |P*P*q.S m - u.one*u.one*q.C| := by
          rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, ← c]; congr 1; ring
      _ ≤ u.R*u.low := g
      _ ≤ u.R*(y*u.one*q.S m) := mul_le_mul_of_nonneg_left L R0
      _ = _ := by ring
  · rename_i inv
    rw [ite_eq_right inv] at c i
    obtain ⟨pos, g⟩ := good n nB
    rw [Sm] at g
    have W : ((u.one*u.one/q.C : ℕ) : ℝ)*q.C = u.one*u.one := by
      exact_mod_cast exact (Bool.eq_false_iff.mpr inv)
    have pos : (0:ℝ) ≤ (cubicAt c0 c1 c2 c3 n : ℝ) + q.shift*u.one := by exact_mod_cast pos
    have g : ((((cubicAt c0 c1 c2 c3 n + ((q.shift*u.one : ℕ) : ℤ))*(cubicAt c0 c1 c2 c3 n +
        ((q.shift*u.one : ℕ) : ℤ)) - ((u.one*u.one/q.C : ℕ) : ℤ)*q.S m).natAbs : ℕ) : ℝ) ≤
          (u.R*u.low : ℕ) := by exact_mod_cast g
    have i : ((u.low*u.low : ℕ) : ℝ) ≤ ((u.one*u.one/q.C : ℕ) : ℝ)*q.S m := by
      have i := (Int.cast_le (R := ℝ)).mpr i
      rwa [Int.cast_natCast, Int.cast_mul, Int.cast_natCast] at i
    rw [← abs_int, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_mul] at g
    rw [Nat.cast_mul] at i
    generalize (cubicAt c0 c1 c2 c3 n : ℝ) = P at *
    generalize ((u.one*u.one/q.C : ℕ) : ℝ) = w at *
    -- `Y` is the root that the cubic with its shift approximates.
    have main (Y : ℝ) (Y0 : 0 ≤ Y) (e : w*q.S m = Y^2) : |P + q.shift*u.one - Y| ≤ u.R := by
      rw [e] at i g
      have L : (u.low:ℝ) ≤ Y := le_of_sq_le_sq (by linarith [i, sq (u.low:ℝ)]) Y0
      refine root_close pos (by linarith) ?_
      calc |(P+q.shift*u.one)^2 - Y^2| = |(P+q.shift*u.one)*(P+q.shift*u.one) - Y^2| := by
            rw [sq (P+q.shift*u.one)]
        _ ≤ u.R*u.low := g
        _ ≤ _ := mul_le_mul_of_nonneg_left L R0
    split at c
    · rename_i n1
      have r := main ((q.shift - y)*u.one) (mul_nonneg (by linarith [c.2]) o0.le) (by
        rw [← c.1, show w*((q.shift-y)^2*q.C) = (q.shift-y)^2*(w*q.C) by ring, W]; ring)
      rw [show P - curveSign q * (y*u.one) = P + q.shift*u.one - (q.shift - y)*u.one by
        unfold curveSign; rw [ite_eq_left n1]; ring]
      exact r
    · rename_i n1
      have r := main ((y+q.shift)*u.one) (by positivity) (by
        rw [← c, show w*((y+q.shift)^2*q.C) = (y+q.shift)^2*(w*q.C) by ring, W]; ring)
      rw [show P - curveSign q * (y*u.one) = P + q.shift*u.one - (y+q.shift)*u.one by
        unfold curveSign; rw [ite_eq_right n1]; ring]
      exact r

/-- **The curve stays away from every midpoint** on all significands that the sweep covers. -/
theorem curve_far {q : Curve} {e : ℕ} {u : CurveRun} (ok : u.ok q e = true) (he : e ≤ 10000)
    (clear : u.clear q (Packed.moments (33+6*u.k) u.k) = true) {m : ℕ} (lo : u.a ≤ m) (hi : m < u.z)
    (hl : m ∉ u.skip) {y : ℝ} (hy : 0 < y) (c : Curved q m y) (i : ℕ) :
    (e:ℝ)/10/2^48 * y ≤ |y - cut i| := by
  obtain ⟨hh, margin, hC, low0, exact, neg⟩ := ok_facts ok
  have inside := inside_all ok lo hi
  obtain ⟨l1, l2⟩ := curve_binade hC hy (fun n => (neg n).2) c inside
  obtain ⟨c0, c1, c2, c3, n, X, Xn, nB, far, good⟩ := curve_run ok clear lo hi hl
  have near := curve_near hC hy low0 exact (fun n => (neg n).1) c inside Xn nB good
  have TR : (0:ℝ) < 2^(26+3*u.k) := by positivity
  have oneR : (u.one : ℝ) = 2^(26+3*u.k)*(2^u.h/2^40) := by
    unfold CurveRun.one
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, eq_div_iff (by positivity), ← pow_add, ← pow_add]
    congr 1; omega
  have H : (0:ℝ) < 2^u.h/2^40 := by positivity
  have unit : (2:ℝ)^u.h/2^40*2^(190-u.h) = 2^150 := by
    rw [div_mul_eq_mul_div, ← pow_add, show u.h+(190-u.h) = 150+40 by omega, pow_add]; field_simp
  generalize (2:ℝ)^u.h/2^40 = U at *
  have margin : (10*u.R + e*2^(3*u.k+3) : ℝ) ≤ 10*u.D := by exact_mod_cast margin
  have pw : (2:ℝ)^(26+3*u.k) = 2^(3*u.k+3)*2^23 := by rw [← pow_add]; congr 1; omega
  have Q0 : (0:ℝ) < 2^(3*u.k+3) := by positivity
  have he : (e:ℝ) ≤ 10000 := by exact_mod_cast he
  have all := far_unit (δ := (e:ℝ)/10/2^23) H unit l1 l2 (by norm_num; linarith) (fun z odd => by
    -- A negative curve is compared with the negative midpoint.
    obtain ⟨s, sv, s1, so⟩ : ∃ s : ℤ, curveSign q = s ∧ (s:ℝ)*s = 1 ∧ (s*z)%2 = 1 := by
      unfold curveSign
      split
      · exact ⟨-1, by norm_num, by norm_num, by omega⟩
      · exact ⟨1, by norm_num, by norm_num, by omega⟩
    have f : (u.D : ℝ) ≤ |((cubicAt c0 c1 c2 c3 n - (s*z)*2^(26+3*u.k) : ℤ) : ℝ)| := by
      rw [abs_int]; exact_mod_cast far (s*z) so
    have t := abs_add_le ((cubicAt c0 c1 c2 c3 n : ℝ) - curveSign q * (y*u.one))
      (s*((y*U - z)*2^(26+3*u.k)))
    rw [show (cubicAt c0 c1 c2 c3 n : ℝ) - curveSign q * (y*u.one) +
      s*((y*U - z)*2^(26+3*u.k)) = ((cubicAt c0 c1 c2 c3 n - (s*z)*2^(26+3*u.k) : ℤ) : ℝ) by
        rw [oneR, sv]; push_cast; ring, abs_mul, abs_mul, abs_of_pos TR,
        show |(s:ℝ)| = 1 by
          have : |(s:ℝ)| * |(s:ℝ)| = 1 := by rw [← abs_mul, s1, abs_one]
          nlinarith [abs_nonneg (s:ℝ)], one_mul] at t
    have : (e:ℝ)/10*2^(3*u.k+3) ≤ |y*U - z| * 2^(26+3*u.k) := by linarith
    rw [pw] at this
    rw [div_le_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_right ?_ Q0
    linarith) i
  apply le_of_mul_le_mul_right _ H
  refine le_trans ?_ all
  have e0 : (0:ℝ) ≤ e := Nat.cast_nonneg _
  calc (e:ℝ)/10/2^48 * y * U = (e:ℝ)/10/2^48 * (y*U) := by ring
    _ ≤ (e:ℝ)/10/2^48 * 2^25 := mul_le_mul_of_nonneg_left l2 (by positivity)
    _ = _ := by norm_num; ring

/-- A word is nearest to `y` when `y` lies between its two midpoints, and a tie goes to an even word. -/
theorem nearest_ties {y : ℝ} {w : W} (w0 : 0 < w.toNat) (w1 : w.toNat < 0x7f800000)
    (lo : cut (w.toNat-1) < y ∨ (w.toNat % 2 = 0 ∧ cut (w.toNat-1) = y))
    (hi : y < cut w.toNat ∨ (w.toNat % 2 = 0 ∧ y = cut w.toNat)) : Nearest y w := by
  have strict {i j : ℕ} (h : i < j) : cut i < cut j := by
    unfold cut
    have : mid i < mid j := Nat.add_lt_add (value_strict h) (value_strict (by omega))
    have : (mid i : ℝ) < mid j := by exact_mod_cast this
    gcongr
  refine ⟨by omega, fun i _ => ⟨fun lt => ?_, fun o => ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le (show i ≤ w.toNat-1 by omega) with l | l
    · left; rcases lo with lo | lo <;> linarith [strict l]
    · rw [l]; rcases lo with lo | lo
      · exact .inl lo
      · exact .inr ⟨lo.2, by omega⟩
  · by_contra n
    rcases Nat.lt_or_eq_of_le (not_lt.mp n) with l | l
    · have := strict l
      rcases o with o | o <;> rcases hi with hi | hi <;> linarith [o]
    · rw [← l] at o
      rcases o with o | o <;> rcases hi with hi | hi
      · linarith
      · linarith
      · linarith [o.1]
      · omega

/-- Compare two squares through integers. -/
theorem below_sq {c : ℕ} {A B : ℤ} {K a b : ℝ} (h : below c A B = true) (K0 : 0 < K) (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (hA : (A:ℝ) = K*a^2) (hB : (B:ℝ) = K*b^2) : a < b ∨ (c % 2 = 0 ∧ a = b) := by
  unfold below at h
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Nat.beq_eq] at h
  rcases h with h | ⟨e, h⟩
  · left
    have h : (A:ℝ) < B := by exact_mod_cast h
    rw [hA, hB] at h
    exact lt_of_pow_lt_pow_left₀ 2 b0 (lt_of_mul_lt_mul_left h K0.le)
  · right
    have h : (A:ℝ) = B := by exact_mod_cast h
    rw [hA, hB] at h
    exact ⟨e, (pow_left_inj₀ a0 b0 (by norm_num)).mp (mul_left_cancel₀ K0.ne' h)⟩

/-- The direct check of one point. -/
theorem nearest_point {q : Curve} {m : ℕ} {y : ℝ} {w : W} (hC : 0 < q.C) (hy : 0 < y)
    (c : Curved q m y) (h : pointBetween q m w.toNat = true) : Nearest y w := by
  have C0 : (0:ℝ) < q.C := by exact_mod_cast hC
  have cc (i : ℕ) : (mid i : ℝ) = cut i * 2^150 := by unfold cut; field_simp
  have c0 (i : ℕ) : 0 ≤ cut i := by unfold cut; positivity
  have s0 : (0:ℝ) ≤ q.shift := Nat.cast_nonneg _
  unfold pointBetween at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨⟨w0, w1⟩, h⟩ := h
  unfold Curved at c
  split at c
  · rename_i inv
    rw [ite_eq_left inv, Bool.and_eq_true] at h
    have S0 : (0:ℝ) < q.S m := by
      have : 0 < y^2 := by positivity
      by_contra neg
      have := mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.mp neg)
      linarith
    have K0 : (0:ℝ) < q.S m * (2^150*2^150) := by positivity
    have T : (((q.C*(2^150*2^150) : ℕ) : ℤ) : ℝ) = q.S m * (2^150*2^150) * y^2 := by
      rw [Int.cast_natCast]; push_cast; rw [← c]; ring
    refine nearest_ties w0 w1 (below_sq h.1 K0 (c0 _) hy.le ?_ T) (below_sq h.2 K0 hy.le (c0 _) T ?_)
    · rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, cc]; ring
    · rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, cc]; ring
  rename_i inv
  rw [ite_eq_right inv] at h
  have K0 : (0:ℝ) < q.C * (2^150*2^150) := by positivity
  split at c
  · rename_i neg
    rw [ite_eq_left neg, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨big, h1⟩, h2⟩ := h
    have big' : cut w.toNat ≤ q.shift := by
      unfold cut
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast big
    have mono : mid (w.toNat-1) ≤ mid w.toNat := mid_mono (Nat.sub_le _ _)
    have small : cut (w.toNat-1) ≤ q.shift := by
      refine le_trans ?_ big'
      unfold cut
      have : (mid (w.toNat-1) : ℝ) ≤ mid w.toNat := by exact_mod_cast mono
      gcongr
    have T : ((q.S m*((2^150*2^150 : ℕ) : ℤ) : ℤ) : ℝ) = q.C * (2^150*2^150) * (q.shift-y)^2 := by
      rw [Int.cast_mul, Int.cast_natCast, ← c.1]; push_cast; ring
    have form {i : ℕ} (le : mid i ≤ q.shift*2^150) :
        (((q.C*((q.shift*2^150-mid i)*(q.shift*2^150-mid i)) : ℕ) : ℤ) : ℝ) =
          q.C * (2^150*2^150) * (q.shift-cut i)^2 := by
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub le, cc]; push_cast; ring
    have r1 := below_sq h1 K0 (by linarith) (by linarith [c.2]) (form big) T
    have r2 := below_sq h2 K0 (by linarith [c.2]) (by linarith) T (form (mono.trans big))
    refine nearest_ties w0 w1 ?_ ?_
    · rcases r2 with r | r
      · exact .inl (by linarith)
      · exact .inr ⟨r.1, by linarith [r.2]⟩
    · rcases r1 with r | r
      · exact .inl (by linarith)
      · exact .inr ⟨r.1, by linarith [r.2]⟩
  · rename_i neg
    rw [ite_eq_right neg, Bool.and_eq_true] at h
    have T : ((q.S m*((2^150*2^150 : ℕ) : ℤ) : ℤ) : ℝ) = q.C * (2^150*2^150) * (y+q.shift)^2 := by
      rw [Int.cast_mul, Int.cast_natCast, ← c]; push_cast; ring
    have form (i : ℕ) : (((q.C*((mid i+q.shift*2^150)*(mid i+q.shift*2^150)) : ℕ) : ℤ) : ℝ) =
        q.C * (2^150*2^150) * (cut i+q.shift)^2 := by
      rw [Int.cast_natCast]; push_cast; rw [cc]; ring
    have r1 := below_sq h.1 K0 (by linarith [c0 (w.toNat-1)]) (by linarith) (form _) T
    have r2 := below_sq h.2 K0 (by linarith) (by linarith [c0 w.toNat]) T (form _)
    refine nearest_ties w0 w1 ?_ ?_
    · rcases r1 with r | r
      · exact .inl (by linarith)
      · exact .inr ⟨r.1, by linarith [r.2]⟩
    · rcases r2 with r | r
      · exact .inl (by linarith)
      · exact .inr ⟨r.1, by linarith [r.2]⟩

/-! Square roots of words and of pairs. -/

variable {a : W} {z : DF}

theorem sqrt_real (ha : finite a) (pos : 0 < real a) : finite (sqrtf a) ∧ 0 < real (sqrtf a) ∧
    |real a - real (sqrtf a) * real (sqrtf a)| ≤ 1/2^23 * (real (sqrtf a) * real (sqrtf a)) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have va : 0 < val a := by
    have : (0:ℝ) < val a := by unfold real at pos; rwa [div_pos_iff_of_pos_right p] at pos
    exact_mod_cast this
  have c := val_code a
  have sign : a.toNat < 2^31 := by by_contra n; have := c.2.2 (by omega); omega
  have a0 : 0 < a.toNat := by
    by_contra n
    have := c.1
    rw [show a.toNat = 0 by omega, Nat.zero_mod, show Grid.value F.n 0 = 0 by decide +kernel] at this
    omega
  have fin : a.toNat < F.inf := by
    unfold finite at ha; rwa [F_sign, Nat.mod_eq_of_lt sign] at ha
  obtain ⟨f, s0, e⟩ := sqrtf_near a0 fin
  have sp : (0:ℝ) < val (sqrtf a) := by exact_mod_cast s0
  refine ⟨f, div_pos sp p, ?_⟩
  have e : ((2^23 * (val a * ((2^149 : ℕ) : ℤ) - val (sqrtf a) * val (sqrtf a)).natAbs : ℕ) : ℝ) ≤
      ((val (sqrtf a) * val (sqrtf a)).natAbs : ℕ) := by exact_mod_cast e
  rw [Nat.cast_mul, ← abs_int, ← abs_int, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    abs_of_pos (mul_pos sp sp), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at e
  unfold real
  generalize (val (sqrtf a) : ℝ) = s at *
  rw [show (val a : ℝ)/2^149 - s/2^149*(s/2^149) = (val a*2^149 - s*s)/(2^149*2^149) by field_simp,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149*2^149), div_le_iff₀ (by positivity),
    show 1/2^23 * (s/2^149*(s/2^149)) * (2^149*2^149) = s*s/2^23 by field_simp,
    le_div_iff₀ (by positivity), mul_comm]
  exact e

/-- The relative error of a square root from the error of its square. -/
theorem sqrt_rel {V y c : ℝ} (V0 : 0 ≤ V) (y0 : 0 < y) (c0 : 0 ≤ c) (small : c ≤ 1/2^30)
    (h : |V^2 - y^2| ≤ c*y^2) : |V - y| ≤ c*(1/2 + 1/2^30)*y := by
  have rough := root_close V0 y0 (E := c*y) (by linarith)
  have lo := (abs_le.mp rough).1
  have cy : c*y ≤ 1/2^30*y := mul_le_mul_of_nonneg_right small y0.le
  have e : |V^2 - y^2| = |V-y| * (V+y) := by
    rw [show V^2 - y^2 = (V-y)*(V+y) by ring, abs_mul, abs_of_pos (by linarith : 0 < V+y)]
  rw [e] at h
  have sum : (2 - 1/2^30)*y ≤ V+y := by linarith
  have k := (mul_le_mul_of_nonneg_left sum (abs_nonneg (V-y))).trans h
  have k : |V-y| * (2 - 1/2^30) ≤ c*y := le_of_mul_le_mul_right (by linarith) y0
  have cy0 : 0 ≤ c*y := by positivity
  norm_num at k ⊢
  linarith

theorem df_sqrt_real (hz : Ok z) (lo : 1/2^60 ≤ real z.hi) (hi : real z.hi ≤ 3*2^125) :
    Ok (asif_sqrt_df2 z) ∧ 0 < dv (asif_sqrt_df2 z) ∧ 0 < dv z ∧
      |(dv (asif_sqrt_df2 z))^2 - dv z| ≤ 14/2^48 * dv z := by
  have zs := hz.small
  have Zp : 0 < real z.hi := lt_of_lt_of_le (by positivity) lo
  rw [abs_of_pos Zp] at zs
  obtain ⟨fs, S0, se⟩ := sqrt_real hz.hi Zp
  unfold asif_sqrt_df2
  dsimp only
  generalize sqrtf z.hi = sh at *
  obtain ⟨S, hS⟩ : ∃ S, S = real sh := ⟨_, rfl⟩
  rw [← hS] at S0 se
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S*S := ⟨_, rfl⟩
  rw [← hQ] at se
  have se' := abs_le.mp se
  have zs' := abs_le.mp zs
  -- The size of the root.
  have Q1 : 1/2^61 ≤ Q := by norm_num at *; linarith
  have Q2 : Q ≤ 2^127 := by norm_num at *; linarith
  have S1 : 1/2^31 ≤ S := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) S0.le S0.le
    rw [← hQ] at this; norm_num at this Q1; linarith
  have S2 : S ≤ 2^64 := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) (by positivity) (by positivity)
    rw [← hQ] at this; norm_num at this Q2; linarith
  have Sa : |S| = S := abs_of_pos S0
  -- The residual.
  have ex1 : real (fneg sh) * real sh + real z.hi = real z.hi - Q := by
    rw [real_neg, ← hS, hQ]; ring
  obtain ⟨f1, e1⟩ := fma_real (finite_neg fs) fs hz.hi (by
    change |real (fneg sh) * real sh + _| ≤ _
    rw [ex1]; refine se.trans ?_; norm_num at *; linarith)
  change |real (fmaf (fneg sh) sh z.hi) - (real (fneg sh) * real sh + _)| ≤
    _ * |real (fneg sh) * real sh + _| + _ at e1
  change finite (fmaf (fneg sh) sh z.hi) at f1
  rw [ex1] at e1
  generalize fmaf (fneg sh) sh z.hi = r1 at *
  have n1 := abs_near e1
  have t1 := abs_add_le (real r1) (real z.lo)
  obtain ⟨f2, e2⟩ := add_real f1 hz.lo (by crunch)
  have n2 := abs_near e2
  generalize fadd r1 z.lo = r2 at *
  -- The divisor.
  have two : finite 0x40000000#32 := by unfold finite; decide +kernel
  have r2v : real 0x40000000#32 = 2 := by
    unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; push_cast; norm_num
  obtain ⟨f3, e3⟩ := mul_real two fs (by rw [r2v, ← hS, abs_mul, Sa, abs_two]; norm_num at *; linarith)
  rw [r2v, ← hS, abs_of_pos (by positivity : 0 < 2*S)] at e3
  generalize fmul 0x40000000#32 sh = d2 at *
  have e3' := abs_le.mp e3
  have D0 : S ≤ real d2 := by norm_num at *; linarith
  have D1 : real d2 ≤ 3*S := by norm_num at *; linarith
  have Da : |real d2| = real d2 := abs_of_pos (by linarith)
  -- The quotient.
  have R2 : |real r2| ≤ 7/2^25 * Q := by crunch
  have SQ : 1/2^31 * S ≤ Q := by rw [hQ]; exact mul_le_mul_of_nonneg_right S1 S0.le
  have QS : Q ≤ 2^64 * S := by rw [hQ]; exact mul_le_mul_of_nonneg_right S2 S0.le
  obtain ⟨f4, e4⟩ := div_real f2 f3 (by intro n; rw [n] at D0; linarith) (by
    rw [Da]; norm_num at *; linarith)
  generalize fdiv r2 d2 = sl at *
  obtain ⟨w, hw⟩ : ∃ w, w = 2*S*real sl := ⟨_, rfl⟩
  have m1 : |(real d2 - 2*S)*real sl| ≤ (1/2^24 + 1/2^40) * |w| := by
    rw [hw]
    refine mul_small ?_
    rw [abs_of_pos (by positivity : 0 < 2*S)]
    refine e3.trans ?_; norm_num at *; linarith
  have m2 : |real d2| * (1/2^24 * |real sl| + 1/2^150) ≤ 1/2^24 * |real d2*real sl| + 3/2^150*S := by
    rw [abs_mul, Da]
    norm_num at *; linarith
  have e4 := e4.trans m2
  have a1 := abs_add_le w ((real d2 - 2*S)*real sl)
  rw [show w + (real d2 - 2*S)*real sl = real d2*real sl by rw [hw]; ring] at a1
  have a2 := abs_add_le (real d2*real sl) (-((real d2 - 2*S)*real sl))
  rw [abs_neg, show real d2*real sl + -((real d2 - 2*S)*real sl) = w by rw [hw]; ring] at a2
  have n4 := abs_near e4
  have W1 : |w| ≤ 25/2^27 * Q := by crunch
  -- The last addition.
  have slb : |real sl| ≤ 25/2^28 * S := by
    rw [hw, hQ, abs_mul, abs_of_pos (by positivity : 0 < 2*S)] at W1
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*S)
    refine W1.trans (le_of_eq ?_); norm_num; ring
  have sq : (real sl)^2 ≤ 5/2^49 * Q := by
    rw [← sq_abs, hQ]
    calc |real sl|^2 ≤ (25/2^28*S)^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, pow_two S]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨o5, e5⟩ := two_real fs f4 (by rw [← hS, Sa]; norm_num at *; linarith)
  rw [← hS] at e5
  have slb' := abs_le.mp slb
  have Z0 : 0 < dv z := by unfold dv; norm_num at *; linarith
  refine ⟨o5, by rw [e5]; norm_num at *; linarith, Z0, ?_⟩
  rw [e5, show (S + real sl)^2 - dv z = (real sl)^2 + (real r1 - (real z.hi - Q)) +
    (real r2 - (real r1 + real z.lo)) + (real d2*real sl - real r2) - (real d2 - 2*S)*real sl by
      rw [hQ]; unfold dv; ring]
  have b1 := abs_le.mp e1
  have b2 := abs_le.mp e2
  have b4 := abs_le.mp e4
  have b5 := abs_le.mp m1
  have b6 := sq_nonneg (real sl)
  have Zd : dv z = real z.hi + real z.lo := rfl
  rw [Zd, abs_le]
  constructor <;> crunch

/-- `asif_df_mul` when the product is not tiny. The error is `6*2^-48` and higher powers. -/
theorem df_mul_real {r s : DF} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (rl : |real r.lo| ≤ 1/2^24*(1+1/2^20) * |real r.hi|)
    (sl : |real s.lo| ≤ 1/2^24*(1+1/2^20) * |real s.hi|) (hi : |real r.hi * real s.hi| ≤ 2^90)
    (low : 1/2^60 ≤ |real r.hi * real s.hi|) :
    Ok (asif_df_mul r s) ∧
      |dv (asif_df_mul r s) - dv r * dv s| ≤ (6/2^48 + 1/2^64) * |real r.hi * real s.hi| := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real r1 s1 (hi.trans (by norm_num))
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  have m1 := mul_small (z := real s.hi) rl
  have m2 := mul_small (z := real r.hi) sl
  have m3 : |real r.lo * real s.lo| ≤ 1/2^24*(1+1/2^20) * |real r.lo * real s.hi| := by
    rw [mul_comm (real r.lo), mul_comm (real r.lo)]; exact mul_small sl
  rw [mul_comm (real s.lo), mul_comm (real s.hi)] at m2
  have dP : dv P = real P.hi + real P.lo := rfl
  have dr : dv r * dv s = real r.hi*real s.hi + real r.lo*real s.hi + real r.hi*real s.lo +
      real r.lo*real s.lo := by unfold dv; ring
  rw [dr]
  generalize real r.hi*real s.hi = M at *
  generalize hA : real r.lo*real s.hi = A at *
  generalize hB : real r.hi*real s.lo = B at *
  generalize real r.lo*real s.lo = C at *
  have t1 := abs_add_le A (real P.lo)
  obtain ⟨f1, e1⟩ := fma_real r2 s1 p2 (by rw [hA]; crunch)
  rw [hA] at e1
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  have t2 := abs_add_le B (real L1)
  obtain ⟨f2, e2⟩ := fma_real r1 s2 f1 (by rw [hB]; crunch)
  rw [hB] at e2
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  have back := abs_near (x := M) (y := real P.hi) (le_of_eq_of_le (abs_sub_comm _ _) p4)
  have n3 := abs_near p4
  have t3 := abs_add_le (real P.hi) (real L2)
  obtain ⟨o, e⟩ := fast_real p1 f2 (by crunch) (by crunch)
  refine ⟨o, ?_⟩
  rw [e, show real P.hi + real L2 - (M + A + B + C) = (dv P - M) + (real L1 - (A + real P.lo)) +
    (real L2 - (B + real L1)) + -C by rw [dP]; ring]
  have a1 := abs_add_le (dv P - M) (real L1 - (A + real P.lo))
  have a2 := abs_add_le (dv P - M + (real L1 - (A + real P.lo))) (real L2 - (B + real L1))
  have a3 := abs_add_le (dv P - M + (real L1 - (A + real P.lo)) + (real L2 - (B + real L1))) (-C)
  rw [abs_neg] at a3
  clear hA hB dP dr
  crunch

/-- The magnitude of a word in terms of its fields. -/
theorem abs_fields {x : W} (h : 2^23 ≤ x.toNat % 2^31) :
    |real x| * 2^150 = ((2^23 + x.toNat % 2^23 : ℕ) : ℝ) * 2^(x.toNat % 2^31 / 2^23) := by
  have two : (2:ℝ)^150 = 2^149*2 := by norm_num
  unfold real
  rw [abs_div, abs_int, (val_code x).1, value_fields h, abs_of_pos (by positivity : (0:ℝ) < 2^149),
    show x.toNat % 2^31 % 2^23 = x.toNat % 2^23 by omega, two, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x.toNat % 2^31 / 2^23 by omega)
  rw [hb, show 1+b-1 = b by omega, pow_add]
  push_cast; ring

/-- Bounds of the magnitude from bounds of the code. -/
theorem abs_between {x : W} {i j : ℕ} (lo : i ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ j) :
    (value F.n i : ℝ)/2^149 ≤ |real x| ∧ |real x| ≤ (value F.n j : ℝ)/2^149 := by
  unfold real
  rw [abs_div, abs_int, (val_code x).1, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
  have a : (value F.n i : ℝ) ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast value_le.mpr lo
  have b : (value F.n (x.toNat % 2^31) : ℝ) ≤ value F.n j := by exact_mod_cast value_le.mpr hi
  constructor <;> gcongr

theorem real_mag (x : W) : real (x &&& 0x7fffffff#32) = |real x| := by
  unfold real
  rw [val_signed, mag_eq, ite_eq_right (by omega), abs_div, abs_int, (val_code x).1,
    abs_of_pos (by positivity : (0:ℝ) < 2^149), show x.toNat % 2^31 % 2^31 = x.toNat % 2^31 by omega]
  rfl

theorem real_one : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := by
  constructor
  · unfold finite; decide +kernel
  · unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; push_cast; norm_num

/-- The sum of a magnitude and a sign. -/
theorem abs_code (x : W) : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
  unfold real; rw [abs_div, abs_int, (val_code x).1, abs_of_pos (by positivity : (0:ℝ) < 2^149)]

/-- Numbers that are much closer to a word than its unit round to it. -/
theorem rounds_close {y : ℝ} {w : W} (fw : finite w) (h : |y - real w| < 1/2^25 * |real w|) :
    Rounds y w := by
  have fin : w.toNat % 2^31 < 0x7f800000 := by unfold finite at fw; rwa [F_sign, F_inf] at fw
  have w0 : real w ≠ 0 := by
    intro z; rw [z, abs_zero, mul_zero] at h; exact absurd h (not_lt.mpr (abs_nonneg _))
  have c0 : 0 < w.toNat % 2^31 := by
    by_contra n
    have e := abs_code w
    rw [show w.toNat % 2^31 = 0 by omega, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero,
      zero_div, abs_eq_zero] at e
    exact w0 e
  have same : (0 < real w ∧ 0 < y ∧ |y| = y) ∨ (real w < 0 ∧ y < 0 ∧ |y| = -y) := by
    rw [abs_lt] at h
    rcases lt_or_gt_of_ne w0 with n | p
    · rw [abs_of_neg n] at h
      have : y < 0 := by norm_num at h; linarith
      exact .inr ⟨n, this, abs_of_neg this⟩
    · rw [abs_of_pos p] at h
      have : 0 < y := by norm_num at h; linarith
      exact .inl ⟨p, this, abs_of_pos this⟩
  refine Softsign.rounds_of_abs (x := w) (same.imp (fun s => ⟨s.1, s.2.1⟩) fun s => ⟨s.1, s.2.1⟩) rfl ?_
  rw [mag_word]
  refine nearest_close c0 fin ?_
  rw [← abs_code]
  refine lt_of_eq_of_lt ?_ h
  rcases same with ⟨p, _, e⟩ | ⟨n, _, e⟩
  · rw [e, abs_of_pos p]
  · rw [e, abs_of_neg n, neg_sub_neg, abs_sub_comm]

/-- `sqrtf` rounds the real square root correctly. -/
theorem sqrt_nearest (ha : finite a) (pos : 0 < real a) : Nearest (√(real a)) (sqrtf a) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have va : 0 < val a := by
    have : (0:ℝ) < val a := by unfold real at pos; rwa [div_pos_iff_of_pos_right p] at pos
    exact_mod_cast this
  have c := val_code a
  have sign : a.toNat < 2^31 := by by_contra n; have := c.2.2 (by omega); omega
  have a0 : 0 < a.toNat := by
    by_contra n
    have := c.1
    rw [show a.toNat = 0 by omega, Nat.zero_mod, show value F.n 0 = 0 by decide +kernel] at this
    omega
  have fin : a.toNat < F.inf := by
    unfold finite at ha; rwa [F_sign, Nat.mod_eq_of_lt sign] at ha
  have r := root_correct (n := F.n) (q := F.q) (x := a.toNat) (last := F.last) (by decide)
    (by have := F.endpoint; omega) F.one
  have form := sqrtf_pos a0 fin
  have e : real a = (value F.n a.toNat : ℝ)/2^149 := by
    have := abs_code a
    rwa [abs_of_pos pos, Nat.mod_eq_of_lt sign] at this
  have k1 := r.1
  have spec := r.2
  generalize root F.n F.q a.toNat F.last = k at *
  have end' := F.endpoint
  have enc : (sqrtf a).toNat = k := by
    rw [form, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    rw [F_inf] at end'; omega
  refine ⟨by rw [enc]; rw [F_inf] at end'; omega, fun i _ => ?_⟩
  rw [enc, spec i]
  have two : (2:ℝ)^300 = 2^151*2^149 := by rw [← pow_add]
  have key : (cut i)^2 = ((midpoint4 F.n i : ℕ) : ℝ)/2^300 := by
    unfold cut
    rw [div_pow, ← pow_mul]
    congr 1
    unfold midpoint4
    push_cast [mid]; rfl
  have key2 : (√(real a))^2 = ((4*radicand F.n F.q a.toNat : ℕ) : ℝ)/2^300 := by
    rw [Real.sq_sqrt pos.le, e, two]
    unfold radicand
    rw [show F.q = 149 from rfl]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have c0 : 0 ≤ cut i := by unfold cut; positivity
  have s0 := Real.sqrt_nonneg (real a)
  have P : (0:ℝ) < 2^300 := by positivity
  refine or_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [← pow_lt_pow_iff_left₀ c0 s0 (two_ne_zero), key, key2, div_lt_div_iff_of_pos_right P,
      Nat.cast_lt]
  · rw [← pow_left_inj₀ c0 s0 (two_ne_zero), key, key2, div_left_inj₀ P.ne', Nat.cast_inj]

/-- A NaN operand gives a NaN. -/
theorem nan_add {x : W} (h : 0x7f800000 < x.toNat % 2^31) :
    0x7f800000 < (fadd x x).toNat % 2^31 := by
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

/-! `sqrt(1+x^2)`. -/

open AsIf.Hypot1

theorem curved {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x45800000) :
    Curved (curve (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) (√(1 + (real x)^2)) := by
  have m := abs_fields (x := x) (by omega)
  have hb : x.toNat % 2^31 / 2^23 ≤ 150 := by omega
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  have p : (2:ℝ)^150 = 2^(150-b)*2^b := by rw [← pow_add]; congr 1; omega
  have m : |real x| * 2^(150-b) = n := by
    rw [p, ← mul_assoc] at m; exact mul_right_cancel₀ (by positivity) m
  have m2 : (real x)^2 * 4^(150-b) = (n:ℝ)^2 := by
    rw [← m, mul_pow, sq_abs, ← pow_mul, mul_comm (150-b) 2, pow_mul]; norm_num
  unfold Curved curve Curve.S
  simp only [Bool.false_eq_true, ite_false]
  push_cast
  rw [add_zero, Real.sq_sqrt (by positivity)]
  linarith

theorem arithmetic {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x45800000)
    (hard : x ∉ hardWords)
    (skip : ∀ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 → 2^23 + x.toNat % 2^23 ∉ u.skip) :
    Nearest (√(1 + (real x)^2)) (as_if_hypot1f_cr x) := by
  have fa : finite (x &&& 0x7fffffff#32) := by unfold finite; rw [F_sign, F_inf, mag_eq]; omega
  have ra := real_mag x
  obtain ⟨one, r1⟩ := real_one
  have size := abs_between lo hi.le
  rw [show value F.n 0x39000000 = 2^136 by decide +kernel,
    show value F.n 0x45800000 = 2^161 by decide +kernel] at size
  have s1 : 1/2^13 ≤ |real x| := by refine le_trans (le_of_eq ?_) size.1; norm_num
  have s2 : |real x| ≤ 2^12 := by refine size.2.trans (le_of_eq ?_); norm_num
  rw [ordinary lo hi hard]
  unfold core
  generalize x &&& 0x7fffffff#32 = a at *
  obtain ⟨A, hA⟩ : ∃ A, A = real a * real a := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact mul_self_nonneg _
  have Aa : |real a * real a| = A := by rw [← hA]; exact abs_of_nonneg A0
  have A1 : 1/2^26 ≤ A := by
    rw [hA, ra]; refine le_trans (le_of_eq (by norm_num)) (mul_le_mul s1 s1 (by positivity) (abs_nonneg _))
  have A2 : A ≤ 2^24 := by
    rw [hA, ra]; refine (mul_le_mul s2 s2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by norm_num))
  have N : 1 + (real x)^2 = 1 + A := by rw [hA, ra, ← sq, sq_abs]
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real fa fa (by rw [Aa]; norm_num at *; linarith)
  rw [Aa] at p4 p5
  rw [← hA] at p3 p4
  generalize asif_df_2prod a a = P at *
  have p4' := abs_le.mp p4
  have H0 : |real P.hi| = real P.hi := abs_of_nonneg (by norm_num at *; linarith)
  have T0 : |real P.hi + 1| = real P.hi + 1 := abs_of_nonneg (by norm_num at *; linarith)
  obtain ⟨o1, t, t1, _, t2, t3⟩ := addf_real (r := P) (q := 0x3f800000#32) p1 p2
    (by rw [H0]; norm_num at *; linarith) one (by rw [H0, r1, abs_one]; norm_num at *; linarith)
    (by rw [H0, r1, T0]; norm_num at *; linarith)
  rw [r1] at t1 t2 t3
  rw [T0] at t2
  generalize asif_df_add_f P 0x3f800000#32 = Z at *
  have err : |dv Z - (1+A)| ≤ 21/10/2^48*(1+A) := by
    have := abs_add_le (dv Z - (dv P + 1)) (dv P - A)
    rw [show dv Z - (dv P + 1) + (dv P - A) = dv Z - (1+A) by ring] at this
    norm_num at *; linarith
  have err' := abs_le.mp err
  have zs := abs_le.mp o1.small
  have Zh : (1:ℝ)/2 ≤ real Z.hi ∧ real Z.hi ≤ 2^26 := by
    have e : dv Z = real Z.hi + real Z.lo := rfl
    rw [e] at err'
    have : 0 ≤ real Z.hi := by
      by_contra n
      rw [abs_of_neg (not_le.mp n)] at zs
      norm_num at *; linarith
    rw [abs_of_nonneg this] at zs
    constructor <;> norm_num at * <;> linarith
  obtain ⟨o2, V0, Z0, sq⟩ := df_sqrt_real o1 (le_trans (by norm_num) Zh.1) (Zh.2.trans (by norm_num))
  generalize asif_sqrt_df2 Z = V at *
  rw [N]
  have Np : 0 < 1+A := by linarith
  have y0 : 0 < √(1+A) := Real.sqrt_pos.mpr Np
  have ys : (√(1+A))^2 = 1+A := Real.sq_sqrt Np.le
  have total : |(dv V)^2 - (√(1+A))^2| ≤ 162/10/2^48 * (√(1+A))^2 := by
    rw [ys]
    have := abs_add_le ((dv V)^2 - dv Z) (dv Z - (1+A))
    rw [sub_add_sub_cancel] at this
    norm_num at *; linarith
  have rel := sqrt_rel V0.le y0 (by norm_num) (by norm_num) total
  have lt : |dv V - √(1+A)| < ((85 : ℕ) : ℝ)/10/2^48 * √(1+A) := by
    refine lt_of_le_of_lt rel ?_
    refine mul_lt_mul_of_pos_right (by norm_num) y0
  obtain ⟨u, hu, e, m0, m1⟩ := covered_run runs_cover (b := x.toNat % 2^31 / 2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)
  have c := curved lo hi
  rw [N, ← e] at c
  have far := curve_far (List.all_eq_true.mp runs_ok u hu) (by norm_num) (clear_run hu) m0 m1
    (skip u hu e) y0 c
  have near := nearest_sum o2.hi o2.lo V0.ne'
  rcases near with ⟨_, near⟩ | ⟨neg, _⟩
  · exact nearest_far near lt far
  · exact absurd V0 (not_lt.mpr neg.le)

theorem listed {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x45800000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip) :
    Nearest (√(1 + (real x)^2)) (as_if_hypot1f_cr x) := by
  obtain ⟨s, p⟩ := point_of lo hi h
  refine nearest_point (Nat.pow_pos (by norm_num)) (Real.sqrt_pos.mpr (by positivity)) (curved lo hi) ?_
  rwa [show (as_if_hypot1f_cr x).toNat % 2^31 = (as_if_hypot1f_cr x).toNat by omega] at p

/-- **`as_if_hypot1f_cr` is correctly rounded.** For every finite input, normal or subnormal, the
result is the binary32 number nearest to the real number `sqrt(1+x^2)`, ties to even. -/
theorem _root_.AsIfReal.hypot1f_correct {x : W} (fx : finite x) :
    Nearest (√(1 + (real x)^2)) (as_if_hypot1f_cr x) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have mag : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_int, (val_code x).1, abs_of_pos p]
  have sq : (√(1 + (real x)^2))^2 = 1 + |real x|^2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs]
  have y0 : 0 ≤ √(1 + (real x)^2) := Real.sqrt_nonneg _
  obtain ⟨y, hy⟩ : ∃ y, y = √(1 + (real x)^2) := ⟨_, rfl⟩
  rw [← hy] at sq y0 ⊢
  have a0 := abs_nonneg (real x)
  by_cases small : x.toNat % 2^31 < 0x39000000
  · rw [of_small small]
    refine nearest_close (c := 0x3f800000) (by decide) (by decide) ?_
    have le := (abs_between (x := x) (i := 0) (Nat.zero_le _) small.le).2
    rw [show value F.n 0x39000000 = 2^136 by decide +kernel] at le
    have le : |real x| ≤ 1/2^13 := by refine le.trans (le_of_eq ?_); norm_num
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat,
      div_self p.ne', mul_one]
    have a2 : |real x|^2 ≤ 1/2^26 := by
      calc |real x|^2 ≤ (1/2^13)^2 := by gcongr
        _ = _ := by norm_num
    have y1 : 1 ≤ y := by nlinarith [sq_nonneg |real x|]
    rw [abs_of_nonneg (by linarith)]
    norm_num at a2 ⊢
    nlinarith
  by_cases large : 0x45800000 ≤ x.toNat % 2^31
  · rw [of_large large fin, mag_word]
    refine nearest_close (by omega) fin ?_
    rw [← mag]
    have ge := (abs_between (x := x) large fin.le).1
    rw [show value F.n 0x45800000 = 2^161 by decide +kernel] at ge
    have ge : 2^12 ≤ |real x| := by refine le_trans (le_of_eq ?_) ge; norm_num
    generalize |real x| = t at *
    have t0 : 0 < t := lt_of_lt_of_le (by positivity) ge
    have y1 : t < y := by nlinarith
    rw [abs_of_pos (by linarith)]
    -- `(y-t)*(y+t) = 1` and `y+t > 2*t`.
    have e : (y-t)*(y+t) = 1 := by linear_combination sq
    have two : (y-t)*(2*t) < 1 := by
      rw [← e]; exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have tt : 1 ≤ 1/2^25*t*(2*t) := by
      have := mul_le_mul ge ge (by positivity) t0.le
      norm_num at this ⊢; linarith
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le two tt) (by positivity)
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · rw [hy]; exact listed (by omega) (by omega) h
  · push Not at h
    rw [hy]; exact arithmetic (by omega) (by omega) h.1 h.2

/-- The remaining inputs: an infinity of either sign gives `+inf`, and a NaN gives a NaN. -/
theorem _root_.AsIfReal.hypot1f_special : as_if_hypot1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_hypot1f_cr 0xff800000#32 = 0x7f800000#32 ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_hypot1f_cr x).toNat % 2^31 :=
  ⟨of_infinity.1, of_infinity.2, fun x h => by rw [of_nan h]; exact nan_add h⟩


end AsIfReal.Hypot1
