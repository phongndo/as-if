import AsIfReal.AtOver
import AsIf.MathCore.CauchyCdfAll
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
`cauchy_cdff` is correctly rounded. The distribution function is `1/2 + arctan(x)/π`. Its lower tail is
`arctan(1/x)/π`, with a series up to `2^28` and a quotient of three words above.
-/

namespace AsIfReal.CauchyCdf
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.CauchyCdf Real
open AsIfReal.Atan AsIfReal.Softsign AsIfReal.AtOver
open AsIfReal.Atanpi (inv_const inv_size pi_step arctan_half ok_of_normal)
open AsIf.Atan (U halfPi terms top bot Run Cubic centre inverse mag mag_toNat ule_t ule_f)
open AsIf.AtOver (codeOf)
open AsIf.Atanpi (invPi invPair)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The runs -/

theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega

/-- The integer arctangent of a number above 1. Its series is that of the inverse. -/
theorem value_far {a d : ℕ} (hd : 0 < d) (c : d < a) {n : ℕ} (hn : n ≤ 12) :
    |(AsIf.Atan.value (terms n) a d : ℝ)/U - arctan ((a:ℝ)/d)| ≤ 5/U + rest n ((d:ℝ)/a) := by
  have ha : 0 < a := by omega
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  have i0 : (0:ℝ) < 1/U := by positivity
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have aR : (0:ℝ) < a := by exact_mod_cast ha
  have e4 : (4:ℝ)/U = 4*(1/U) := by ring
  have e5 : (5:ℝ)/U = 5*(1/U) := by ring
  unfold AsIf.Atan.value
  rw [ble_false c, Bool.cond_false]
  have h := centre_near ha c.le hn
  have hp := halfPi_near
  have inv : arctan ((d:ℝ)/a) = π/2 - arctan ((a:ℝ)/d) := by
    rw [← arctan_inv_of_pos (by positivity), inv_div]
  have r : rest n (min ((d:ℝ)/a) (1/16)) ≤ rest n ((d:ℝ)/a) := by
    unfold rest; gcongr; exact min_le_left _ _
  have small : rest n (min ((d:ℝ)/a) (1/16)) ≤ 1/16 := by
    unfold rest
    rw [div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ 2^(8*n)*(2*n+1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by
        linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n])
    have := min_le_right ((d:ℝ)/a) (1/16)
    nlinarith
  have quarter : arctan ((d:ℝ)/a) ≤ π/4 := by
    rw [← arctan_one]
    exact arctan_strictMono.monotone (by rw [div_le_one aR]; exact_mod_cast c.le)
  have tiny : 1/(U:ℝ) ≤ 1/16 := by rw [U_real]; norm_num
  rw [e4] at h; rw [e5]
  have h := abs_le.mp h
  have hp := abs_le.mp hp
  have le : centre (terms n) d a ≤ halfPi := by
    have : (centre (terms n) d a : ℝ)/U ≤ (halfPi : ℝ)/U := by
      linarith [h.2, hp.1, Real.pi_gt_three]
    have := (div_le_div_iff_of_pos_right up).mp this
    exact_mod_cast this
  rw [Nat.cast_sub le, sub_div]
  rw [inv] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, hp.1, hp.2]

/-- The constant term of the cubic for large inputs. -/
theorem constant_far {C p q X B : ℕ} {c : ℝ} (hq : 0 < q) (hc : Scale C c) (far : q < p*X)
    (tail : C*q ≤ 12*2^48*Sweep.powers B*(p*X)) (size : C ≤ 2^90*Sweep.powers B) :
    |((C*AsIf.Atan.value (terms 6) (p*X) q/U : ℕ) : ℝ) - c*arctan (p*X/q)| ≤ (Sweep.powers B : ℕ) + 5 := by
  obtain ⟨c00, cC, -, cd⟩ := hc.size
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  have C0 : (0:ℝ) ≤ C := Nat.cast_nonneg C
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have aR : (0:ℝ) < ((p*X : ℕ) : ℝ) := by exact_mod_cast (show 0 < p*X by omega)
  have vn := value_far hq far (n := 6) (by norm_num)
  rw [show (p:ℝ)*X/q = ((p*X : ℕ) : ℝ)/q by push_cast; rfl]
  have T0 : 0 ≤ arctan (((p*X : ℕ) : ℝ)/q) := arctan_nonneg.mpr (by positivity)
  have T2 : arctan (((p*X : ℕ) : ℝ)/q) ≤ 8/5 := (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d2])
  have tl : (C:ℝ)*q ≤ 12*2^48*(Sweep.powers B : ℕ)*((p*X : ℕ) : ℝ) := by exact_mod_cast tail
  have sz : (C:ℝ) ≤ 2^90*(Sweep.powers B : ℕ) := by exact_mod_cast size
  generalize AsIf.Atan.value (terms 6) (p*X) q = V at *
  generalize arctan (((p*X : ℕ) : ℝ)/q) = T at *
  generalize ((p*X : ℕ) : ℝ) = N at *
  have f1 : ((C*V/U : ℕ) : ℝ) ≤ C*(V/U) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have f2 : (C:ℝ)*(V/U) < ((C*V/U : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (C*V) (by exact_mod_cast up)); push_cast; ring
  have P0 : (0:ℝ) ≤ (Sweep.powers B : ℕ) := Nat.cast_nonneg _
  generalize ((Sweep.powers B : ℕ) : ℝ) = P at *
  have r6 : (C:ℝ)*(5/U + rest 6 (q/N)) ≤ 12/13*P + 1/16 := by
    have t1 : (C:ℝ)*(5/U) ≤ 1/16 := by
      have : (C:ℝ) ≤ 2^118 := by exact_mod_cast hc.top
      calc (C:ℝ)*(5/U) ≤ 2^118*(5/U) := by gcongr
        _ ≤ _ := by rw [U_real]; norm_num
    have t2 : (C:ℝ)*rest 6 (q/N) ≤ 12/13*P := by
      unfold rest
      rw [show (C:ℝ)*(q/N/(2^(8*6)*(2*((6:ℕ):ℝ)+1))) = C*q/N/(2^(8*6)*(2*((6:ℕ):ℝ)+1)) by ring,
        div_le_iff₀ (by positivity), div_le_iff₀ aR]
      refine tl.trans (le_of_eq ?_)
      push_cast; ring
    rw [mul_add]; linarith
  have x1 : |(C:ℝ)*(V/U) - C*T| ≤ 12/13*P + 1/16 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg C0]
    exact (mul_le_mul_of_nonneg_left vn C0).trans r6
  have x3 : |c*T - C*T| ≤ 8/5 + P/100 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg T0]
    calc |c - C| * T ≤ (1 + 3*C/2^100)*(8/5) := by gcongr; exact cd.trans (by gcongr)
      _ ≤ (1 + 3*(2^90*P)/2^100)*(8/5) := by gcongr
      _ ≤ _ := by linarith
  have x1 := abs_le.mp x1
  have x3 := abs_le.mp x3
  rw [abs_le]
  constructor <;> linarith [x1.1, x1.2, x3.1, x3.2]

/-- `Atan.cubic_near` from a bound of the constant term. -/
theorem cubic_from {C p q X B E i : ℕ} {c : ℝ} {c0 c1 c2 c3 : ℤ} (cub : Cubic C p q X c0 c1 c2 c3)
    (hp : 0 < p) (hq : 0 < q) (hX : 2^23 ≤ X) (hi : i < B) (hc : Scale C c)
    (cz : |((C*AsIf.Atan.value (terms 6) (p*X) q/U : ℕ) : ℝ) - c*arctan (p*X/q)| ≤ (Sweep.powers B : ℕ) + 5)
    (hB : Sweep.powers B ≤ 2^43) (EC : E ≤ C) (E90 : E ≤ 2^90)
    (rem : (C:ℝ)*((p*B)^4*(p*X)*q/(q*q+p*X*(p*X))^3 + (p*B)^5*q^5/(5*(q*q+p*X*(p*X))^5)) ≤ E) :
    |(cubicAt c0 c1 c2 c3 i : ℝ) - c*arctan (((p*(X+i) : ℕ) : ℝ)/q)| ≤ 3*(Sweep.powers B : ℕ) + E + 8 := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = q*q + p*X*(p*X) := ⟨_, rfl⟩
  obtain ⟨-, SR, -, -⟩ := step_sizes hp hq hX hS
  rw [← SR] at rem
  obtain ⟨h0, h1, h2, h3⟩ := cub
  rw [← hS] at h1 h2 h3
  obtain ⟨m1, m2, m3⟩ := coefs_near hp hq hX hc hS rfl rfl
  have cT := taylor_near hp hq hX hi hc hB EC E90 hS rfl rfl rfl rem
  have cub (v a b d e : ℕ) : (cubicAt v a (-b) ((d:ℤ) - e) i : ℝ) = v + a*i - b*(i*i) + (d-e)*(i*i*i) := by
    unfold cubicAt; push_cast; ring
  rw [h0, h1, h2, h3, cub]
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have iB : (i:ℝ) ≤ B := by exact_mod_cast hi.le
  generalize ((C*AsIf.Atan.value (terms 6) (p*X) q/U : ℕ) : ℝ) = V at *
  generalize ((C*p*q/S : ℕ) : ℝ) = d1 at *
  generalize ((C*p*q/S*(p*(p*X))/S : ℕ) : ℝ) = d2 at *
  generalize ((C*p*q/S*(p*(p*X))/S*(p*(p*X))/S : ℕ) : ℝ) = d3 at *
  generalize ((C*p*q/S*(p*p*(q*q))/(3*(S*S)) : ℕ) : ℝ) = e3 at *
  generalize c*arctan (((p*(X+i) : ℕ) : ℝ)/q) = T at *
  generalize c*arctan (p*X/q : ℝ) = T0 at *
  generalize c*(p*q/S : ℝ)*(p*(p*X)/S)*(p*(p*X)/S) - c*(p*q/S)*(p*q/S*(p*q/S)/3) = k3 at *
  generalize c*(p*q/S : ℝ)*(p*(p*X)/S) = k2 at *
  generalize c*(p*q/S : ℝ) = k1 at *
  have pw : ((Sweep.powers B : ℕ) : ℝ) = 1 + B + B*B + B*B*B := by unfold Sweep.powers; push_cast; rfl
  have n1 : |(d1 - k1)*(i:ℝ)| ≤ 2*B := by
    rw [abs_mul, abs_of_nonneg i0]; gcongr
  have n2 : |(d2 - k2)*((i:ℝ)*i)| ≤ 2*(B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i*i by positivity)]; gcongr
  have n3 : |(d3 - e3 - k3)*((i:ℝ)*i*i)| ≤ 2*(B*B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i*i*i by positivity)]; gcongr
  have n1 := abs_le.mp n1
  have n2 := abs_le.mp n2
  have n3 := abs_le.mp n3
  have cT := abs_le.mp cT
  have cz := abs_le.mp cz
  rw [pw] at cz ⊢
  rw [abs_le]
  constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, cT.1, cT.2, cz.1, cz.2]

/-- `arctan(x)/π` for the fields `b` and `m` of `x`. -/
noncomputable def angle (b m : ℕ) : ℝ := 1/π*arctan (((top b*m : ℕ) : ℝ)/bot b)

theorem angle_mono (b : ℕ) {m n : ℕ} (h : m ≤ n) : angle b m ≤ angle b n := by
  have p := pi_pos
  unfold angle
  refine mul_le_mul_of_nonneg_left (arctan_mono ?_) (by positivity)
  gcongr

theorem angle_near (b : ℕ) {m : ℕ} (hm : 0 < m) : |angle b m*2^200 - exact b m| ≤ 2^97 :=
  exact_near' inv_const b hm

/-- What a run proves about the real function. -/
theorem run_margin {u : Run} (ok : sizes u = true)
    (clear : u.clear invPi (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ} (lo : u.lo ≤ m) (hi : m < u.hi)
    (hl : m ∉ u.skip) : ∀ z : ℤ, z % 2 = 1 → (u.margin : ℝ) ≤ |angle u.b m*2^200 - z*2^(200-u.h)| := by
  simp only [sizes, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, -⟩, k13⟩, -⟩, -⟩ := ok
  obtain ⟨Z, c0, c1, c2, c3, z1, z2, z3, cub, far⟩ := AsIf.Atan.run_cubic clear (k3.trans lo) (hi.trans_le k4) hl
  have sc : Scale (u.const invPi) (1/π*2^(26+3*u.k+u.h)) := by
    unfold Run.const Run.unit at *
    exact inv_const.scale k1 k6 k7
  have cz : |((u.const invPi*AsIf.Atan.value (terms 6) (top u.b*Z) (bot u.b)/U : ℕ) : ℝ) -
      1/π*2^(26+3*u.k+u.h)*arctan (top u.b*Z/bot u.b)| ≤ (Sweep.powers (2^u.k) : ℕ) + 5 := by
    have up : Z ≤ u.X + u.n*2^u.k := by omega
    rcases k11 with t | t | ⟨t1, t2, t3⟩
    · exact constant_near (top_pos _) (bot_pos _) (by omega) sc (.inl t) k10 rfl
    · exact constant_near (top_pos _) (bot_pos _) (by omega) sc (.inr (le_trans (by gcongr) t)) k10 rfl
    · refine constant_far (bot_pos _) sc (t1.trans_le (by gcongr)) (t2.trans ?_) t3
      gcongr
  have near := cubic_from cub (top_pos _) (bot_pos _) (k2.trans z1) (i := m-Z) (B := 2^u.k) (E := u.E)
    (by omega) sc cz k10 k8 k9 (rem_real (Z := u.X + u.n*2^u.k) (top_pos _) (bot_pos _) z1 (by omega) k5)
  rw [show Z + (m-Z) = m by omega] at near
  intro z hz
  have far := far z hz
  unfold angle
  obtain ⟨T, hT⟩ : ∃ T, T = arctan (((top u.b*m : ℕ) : ℝ)/bot u.b) := ⟨_, rfl⟩
  rw [← hT] at near ⊢
  have far : (u.D:ℝ) ≤ |(cubicAt c0 c1 c2 c3 (m-Z) : ℝ) - z*2^(26+3*u.k)| := by
    have : ((u.D : ℤ) : ℝ) ≤ ((|cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)| : ℤ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast far
    push_cast at this; exact this
  have sl : (u.slack : ℝ) = 3*(Sweep.powers (2^u.k) : ℕ) + u.E + 8 := by unfold Run.slack; push_cast; rfl
  have mg : (u.margin : ℝ) = (u.D - u.slack)*2^(200-(26+3*u.k+u.h)) := by
    unfold Run.margin Run.unit; rw [Nat.cast_mul, Nat.cast_sub k13]; push_cast; rfl
  have step : (u.D:ℝ) - u.slack ≤ |1/π*2^(26+3*u.k+u.h)*T - z*2^(26+3*u.k)| := by
    rw [sl]
    have := abs_sub_le (cubicAt c0 c1 c2 c3 (m-Z) : ℝ) (1/π*2^(26+3*u.k+u.h)*T) (z*2^(26+3*u.k))
    linarith
  have e : 1/π*T*2^200 - z*2^(200-u.h) = (1/π*2^(26+3*u.k+u.h)*T - z*2^(26+3*u.k))*2^(200-(26+3*u.k+u.h)) := by
    have e1 : (2:ℝ)^200 = 2^(26+3*u.k+u.h)*2^(200-(26+3*u.k+u.h)) := by rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ)^(200-u.h) = 2^(26+3*u.k)*2^(200-(26+3*u.k+u.h)) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  rw [mg, e, abs_mul, abs_of_pos (show (0:ℝ) < 2^(200-(26+3*u.k+u.h)) by positivity)]
  gcongr

/-! ### The runs for the quotient -/

/-- `1/(π*x)` without the exponent of `x`. -/
noncomputable def plain (m : ℕ) : ℝ := 1/π*2^25/m

theorem plain_near {m : ℕ} (m1 : 2^23 ≤ m) : |plain m*2^200 - flat m| ≤ 2^97 := by
  have M0 : 0 < m := by omega
  have M : (0:ℝ) < m := by exact_mod_cast M0
  have MR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have n := inv_const.near
  have o := inv_const.one
  have d : |1/π*2^200 - (invPi : ℝ)| ≤ 2^94 := n.trans (by linarith)
  have w := scaled_floor (s := 25) (e := 2^97) M0 d (by
    calc (2:ℝ)^94*2^25/m + 1 ≤ 2^94*2^25/2^23 + 1 := by gcongr
      _ ≤ _ := by norm_num)
  unfold plain flat
  rwa [show 1/π*2^25/(m:ℝ)*2^200 = 1/π*2^200*2^25/m by ring]

theorem plain_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : plain n ≤ plain m := by
  have M : (0:ℝ) < m := by exact_mod_cast hm
  have p := pi_pos
  unfold plain
  gcongr

theorem flat_facts {u : Flat} (ok : u.ok = true) : u.full ≤ 100 ∧ 2^23 ≤ u.X ∧ u.X ≤ u.lo ∧ u.hi ≤ u.X + u.n*2^u.k ∧
    u.hi ≤ 2^24 ∧ 4*u.margin ≤ 2^(200-u.h) ∧ u.slack ≤ u.D ∧ u.h ≤ 25 := by
  simp only [Flat.ok, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, -⟩, k9⟩, -⟩ := ok
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k9⟩

theorem flat_margin {u : Flat} (ok : u.ok = true) (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ}
    (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) : ∀ z : ℤ, z % 2 = 1 →
      (u.margin : ℝ) ≤ |plain m*2^200 - z*2^(200-u.h)| := by
  obtain ⟨k1, k2, k3, k4, -, -, k7, -⟩ := flat_facts ok
  obtain ⟨Z, c0, c1, c2, c3, z1, z2, z3, quot, c3F, far⟩ := flat_cubic clear (k3.trans lo) (hi.trans_le k4) hl
  obtain ⟨i, rfl⟩ : ∃ i, m = Z + i := ⟨m-Z, by omega⟩
  rw [Nat.add_sub_cancel_left] at far
  have iB : i < 2^u.k := by omega
  have ZR : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have iB' : (i:ℝ) ≤ 2^u.k := by exact_mod_cast iB.le
  have M0 : (0:ℝ) < Z+i := by positivity
  have lo0 : (0:ℝ) < u.lo := by exact_mod_cast (show 0 < u.lo by omega)
  have loM : (u.lo:ℝ) ≤ Z+i := by exact_mod_cast lo
  -- The constant.
  have num : |(u.num : ℝ) - 1/π*2^u.full*2^25| ≤ 2^26 := by
    have n := abs_le.mp (inv_const.near.trans (by have := inv_const.one; linarith : 1/π*(2:ℝ)^94 ≤ 2^94))
    have w0 : 0 < 2^(200-u.full) := Nat.pow_pos (by norm_num)
    have wR : (0:ℝ) < 2^(200-u.full) := by positivity
    have w1 : (2:ℝ)^94 ≤ 2^(200-u.full) := pow_le_pow_right₀ (by norm_num) (by omega)
    have f1 : ((invPi/2^(200-u.full) : ℕ) : ℝ) ≤ invPi/2^(200-u.full) := by
      refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; rfl
    have f2 : (invPi:ℝ)/2^(200-u.full) ≤ ((invPi/2^(200-u.full) : ℕ) : ℝ) + 1 := by
      refine le_trans (le_of_eq ?_) (div_lt_next invPi w0).le; push_cast; rfl
    have e : (2:ℝ)^200 = 2^u.full*2^(200-u.full) := by rw [← pow_add]; congr 1; omega
    have g : |(invPi:ℝ)/2^(200-u.full) - 1/π*2^u.full| ≤ 1 := by
      rw [show (invPi:ℝ)/2^(200-u.full) - 1/π*2^u.full = (invPi - 1/π*2^200)/2^(200-u.full) by rw [e]; field_simp,
        abs_div, abs_of_pos wR, div_le_one wR]
      refine le_trans ?_ w1
      rw [abs_le]; constructor <;> linarith [n.1, n.2]
    have g := abs_le.mp g
    unfold Flat.num
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^25 by positivity)]
    calc _ ≤ (2:ℝ)*2^25 := by gcongr; rw [abs_le]; constructor <;> linarith [g.1, g.2]
      _ = _ := by norm_num
  have qn := quot_near quot (i := i) (by omega) c3F
  have pw : ((Sweep.powers (2^u.k) : ℕ) : ℝ) = 1 + 2^u.k + 2^u.k*2^u.k + 2^u.k*2^u.k*2^u.k := by
    unfold Sweep.powers; push_cast; rfl
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (cubicAt c0 c1 c2 c3 i : ℝ) := ⟨_, rfl⟩
  have cub : (cubicAt (u.num : ℤ) 0 0 0 i : ℝ) = u.num := by unfold cubicAt; push_cast; ring
  rw [← hP, cub] at qn
  -- The cubic of the quotient.
  have total : |P - 1/π*2^u.full*2^25/(Z+i)| ≤ (u.slack:ℝ) := by
    have e : P - 1/π*2^u.full*2^25/(Z+i) = ((P*(Z+i) - 1*u.num) + (u.num - 1/π*2^u.full*2^25))/(Z+i) := by
      field_simp; ring
    have b2 : (Z:ℝ)*(1 + i + i*i + i*i*i) + u.F*(i:ℝ)^4 ≤ (Z+i)*(Sweep.powers (2^u.k) : ℕ) + u.F*(2^u.k)^4 := by
      rw [pw]
      have : (Z:ℝ) ≤ Z+i := by linarith
      gcongr
    push_cast at qn
    have f1 := (div_lt_next (u.F*(2^u.k)^4) (show 0 < u.lo by omega)).le
    have f2 := (div_lt_next (2^26) (show 0 < u.lo by omega)).le
    have sl : (u.slack : ℝ) = (Sweep.powers (2^u.k) : ℕ) + ((u.F*(2^u.k)^4/u.lo : ℕ) : ℝ) +
        ((2^26/u.lo : ℕ) : ℝ) + 2 := by
      unfold Flat.slack; push_cast; rfl
    have g1 : u.F*(2^u.k:ℝ)^4/(Z+i) ≤ ((u.F*(2^u.k)^4/u.lo : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ f1
      push_cast
      gcongr
    have g2 : (2:ℝ)^26/(Z+i) ≤ ((2^26/u.lo : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ f2
      push_cast
      gcongr; norm_num
    rw [e, abs_div, abs_of_pos M0, sl]
    calc _ ≤ (((Z:ℝ)+i)*((Sweep.powers (2^u.k) : ℕ) : ℝ) + u.F*(2^u.k:ℝ)^4 + 2^26)/((Z:ℝ)+i) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (qn.trans b2) num)
      _ = ((Sweep.powers (2^u.k) : ℕ) : ℝ) + u.F*(2^u.k:ℝ)^4/(Z+i) + 2^26/(Z+i) := by field_simp
      _ ≤ _ := by linarith
  intro z hz
  have far := far z hz
  have far : (u.D:ℝ) ≤ |P - z*2^(26+3*u.k)| := by
    have : ((u.D : ℤ) : ℝ) ≤ ((|cubicAt c0 c1 c2 c3 i - z*2^(26+3*u.k)| : ℤ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast far
    push_cast at this; rw [hP]; exact this
  have mg : (u.margin : ℝ) = (u.D - u.slack)*2^(200-u.full) := by
    unfold Flat.margin Flat.unit; rw [Nat.cast_mul, Nat.cast_sub k7]; push_cast; rfl
  have step : (u.D:ℝ) - u.slack ≤ |1/π*2^u.full*2^25/(Z+i) - z*2^(26+3*u.k)| := by
    have := abs_sub_le P (1/π*2^u.full*2^25/(Z+i)) ((z:ℝ)*2^(26+3*u.k))
    linarith
  have hf : u.full = 26+3*u.k+u.h := rfl
  have e : plain (Z+i)*2^200 - z*2^(200-u.h) = (1/π*2^u.full*2^25/(Z+i) - z*2^(26+3*u.k))*2^(200-u.full) := by
    have e1 : (2:ℝ)^200 = 2^u.full*2^(200-u.full) := by rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ)^(200-u.h) = 2^(26+3*u.k)*2^(200-u.full) := by rw [← pow_add]; congr 1; omega
    unfold plain
    rw [e1, e2]; push_cast; ring
  rw [mg, e, abs_mul, abs_of_pos (show (0:ℝ) < 2^(200-u.full) by positivity)]
  gcongr

/-! ### `arctan(x)/π` -/

variable {a d : W} {b m : ℕ}

theorem arctan_low {x : ℝ} (x0 : 0 ≤ x) : (x ≤ 1 → x/2 ≤ arctan x) ∧ (1 ≤ x → 3/4 ≤ arctan x) := by
  refine ⟨fun h => (arctan_half x0 h).1, fun h => ?_⟩
  have := arctan_mono h
  rw [arctan_one] at this
  linarith [Real.pi_gt_three]

theorem posErr_small {x : ℝ} (h : x ≤ 1/16) : posErr x = 41/2^49*x := by
  unfold posErr coreErr
  rw [ite_eq_left (by linarith), ite_eq_left h]

theorem turn_near (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 2^25) :
    Ok (turn a) ∧ |dv (turn a) - 1/π*arctan (real a)| ≤ 0.31831*posErr (real a) + 3.93/2^49*arctan (real a) ∧
      0 < real (turn a).hi ∧ real (turn a).hi ≤ 0.32*arctan (real a) := by
  obtain ⟨f1, f2, n, near⟩ := atan_pos_near fa (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨y1, y2⟩ := arctan_low x0.le
  have up := (arctan_lt_pi_div_two (real a)).le
  have up : arctan (real a) ≤ 2 := by linarith [Real.pi_lt_d2]
  unfold turn
  refine pi_step (ok_of_normal f1 f2 n) ?_ up near ?_
  · rcases le_total (real a) 1 with c | c
    · have := y1 c; norm_num at lo ⊢; linarith
    · have := y2 c; norm_num; linarith
  · rcases le_total (real a) 1 with c | c
    · have y := y1 c
      rcases le_total (real a) (1/16) with c' | c'
      · rw [posErr_small c']; norm_num; linarith
      · have := posErr_low c; norm_num at this ⊢; linarith
    · have y := y2 c
      have e := posErr_high c
      have : 15/real a ≤ 15 := by rw [div_le_iff₀ x0]; linarith
      generalize 15/real a = t at *
      norm_num at e ⊢; linarith

/-- The error before the last rounding. -/
noncomputable def cdfErr (x : ℝ) : ℝ :=
  if x ≤ 1/16 then (1 + 1/2^17 + 19*x)/2^49 else if x ≤ 1 then (5+12*x)/2^49 else (24+20/x)/2^49

theorem cdf_err {x : ℝ} (x0 : 0 < x) : 0.31831*posErr x + 3.93/2^49*arctan x + (1 + 1/2^18 + 13/10*arctan x)/2^49 ≤ cdfErr x := by
  have y := arctan_le x0.le
  unfold cdfErr
  split
  · rename_i h; rw [posErr_small h]; norm_num; linarith
  split
  · rename_i h; have e := posErr_low h; norm_num at e ⊢; linarith
  · rename_i h h'
    have e := posErr_high (not_le.mp h').le
    have up : arctan x ≤ 15708/10000 := (arctan_lt_pi_div_two x).le.trans (by linarith [Real.pi_lt_d4])
    have s : 15/x = 3/4*(20/x) := by ring
    have : 0 < 20/x := by positivity
    rw [s] at e
    generalize 20/x = t at *
    norm_num at e up ⊢; linarith

theorem cdfErr_le {x : ℝ} (x0 : 0 < x) : cdfErr x ≤ 1/2^43 := by
  unfold cdfErr
  split
  · norm_num; linarith
  split
  · norm_num; linarith
  · rename_i h h'
    have : 20/x ≤ 20 := by rw [div_le_iff₀ x0]; linarith [not_le.mp h']
    generalize 20/x = t at *
    norm_num; linarith

theorem half_word : finite (0x3f000000#32 : W) ∧ real 0x3f000000#32 = 1/2 := by
  have h : finite (0x3f000000#32 : W) ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel
  exact ⟨h.1, by unfold real; rw [h.2]; push_cast; norm_num⟩

/-- The addition of `1/2`. -/
theorem half_near {t : DF} (ok : Ok t) (h : |real t.hi| ≤ 11/20) (g : 1/50 ≤ real t.hi + 1/2) :
    Ok (asif_df_add_f t 0x3f000000#32) ∧ |dv (asif_df_add_f t 0x3f000000#32) - (dv t + 1/2)| ≤
      1/2^48*(1+1/2^18)*(real t.hi + 1/2 + |real t.hi|) := by
  obtain ⟨f, e⟩ := half_word
  have s := ok.small
  have p : |real t.hi + 1/2| = real t.hi + 1/2 := abs_of_pos (by linarith)
  obtain ⟨o, w, -, -, w1, near⟩ := addf_real (r := t) (q := 0x3f000000#32) ok.hi ok.lo
    (s.trans (by gcongr <;> norm_num)) f (by rw [e, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]; norm_num; linarith)
    (by rw [e, p]; norm_num; linarith)
  rw [e] at near w1
  rw [p] at w1
  refine ⟨o, near.trans ?_⟩
  have a0 := abs_nonneg (real t.hi)
  calc 1/2^24*(1+1/2^20)*(|w| + |real t.lo|)
      ≤ 1/2^24*(1+1/2^20)*(1/2^24*(1+1/2^20)*(real t.hi+1/2) + 1/2^24*|real t.hi|) := by gcongr
    _ ≤ _ := by norm_num; linarith

/-- `1/2 + arctan(x)/π`. -/
theorem upper_near (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 2^25) :
    ∃ s, Nearest s (upper a) ∧ |s - (1/2 + 1/π*arctan (real a))| ≤ cdfErr (real a) := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨ok, near, h0, h1⟩ := turn_near fa lo hi
  have up : arctan (real a) ≤ 15708/10000 := (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d4])
  have y0 : 0 ≤ arctan (real a) := arctan_nonneg.mpr x0.le
  have k0 : 0 ≤ 1/π*arctan (real a) := by have := pi_pos; positivity
  have ce := cdf_err x0
  have cl := cdfErr_le x0
  have ah : |real (turn a).hi| = real (turn a).hi := abs_of_pos h0
  obtain ⟨o, e⟩ := half_near ok (by rw [ah]; linarith) (by linarith)
  rw [ah] at e
  have t : |dv (asif_df_add_f (turn a) 0x3f000000#32) - (1/2 + 1/π*arctan (real a))| ≤ cdfErr (real a) := by
    have a1 := abs_le.mp e; have a2 := abs_le.mp near
    have : 1/2^48*(1+1/2^18)*(real (turn a).hi + 1/2 + real (turn a).hi) ≤ (1 + 1/2^18 + 13/10*arctan (real a))/2^49 := by
      norm_num; linarith
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨_, nearest_pair o.hi o.lo ?_, t⟩
  have := (abs_le.mp t).1
  change 0 < dv _
  norm_num at cl; linarith

theorem ok_neg {t : DF} (ok : Ok t) : Ok ⟨fneg t.hi, fneg t.lo⟩ ∧ dv ⟨fneg t.hi, fneg t.lo⟩ = -dv t := by
  refine ⟨⟨finite_neg ok.hi, finite_neg ok.lo, ?_⟩, ?_⟩
  · change |real (fneg t.lo)| ≤ _ * |real (fneg t.hi)|
    rw [real_neg, real_neg, abs_neg, abs_neg]; exact ok.small
  · unfold dv; dsimp only; rw [real_neg, real_neg]; ring

/-- `1/2 - arctan(x)/π` below 8. -/
theorem lower_near (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 8) :
    ∃ s, Nearest s (lower a) ∧ |s - (1/2 - 1/π*arctan (real a))| ≤ cdfErr (real a) := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨ok, near, h0, h1⟩ := turn_near fa lo (hi.trans (by norm_num))
  have up : arctan (real a) ≤ 14478/10000 := by
    refine (arctan_mono hi).trans ?_
    have i := arctan_inv_of_pos (show (0:ℝ) < 8 by norm_num)
    have g := arctan_ge (x := (8:ℝ)⁻¹) (by positivity)
    rw [i] at g
    have := Real.pi_lt_d4
    norm_num at g this ⊢; linarith
  have y0 : 0 ≤ arctan (real a) := arctan_nonneg.mpr x0.le
  have ce := cdf_err x0
  have cl := cdfErr_le x0
  obtain ⟨nok, nv⟩ := ok_neg ok
  have ah : |real (fneg (turn a).hi)| = real (turn a).hi := by rw [real_neg, abs_neg, abs_of_pos h0]
  obtain ⟨o, e⟩ := half_near nok (by change |real (fneg (turn a).hi)| ≤ _; rw [ah]; linarith)
    (by change _ ≤ real (fneg (turn a).hi) + _; rw [real_neg]; linarith)
  rw [nv] at e
  change |_| ≤ 1/2^48*(1+1/2^18)*(real (fneg (turn a).hi) + 1/2 + |real (fneg (turn a).hi)|) at e
  rw [ah, real_neg] at e
  have t : |dv (asif_df_add_f ⟨fneg (turn a).hi, fneg (turn a).lo⟩ 0x3f000000#32) - (1/2 - 1/π*arctan (real a))| ≤
      cdfErr (real a) := by
    have a1 := abs_le.mp e; have a2 := abs_le.mp near
    have : 1/2^48*(1+1/2^18)*(-real (turn a).hi + 1/2 + real (turn a).hi) ≤ (1 + 1/2^18 + 13/10*arctan (real a))/2^49 := by
      norm_num; linarith
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨_, nearest_pair o.hi o.lo ?_, t⟩
  have k : 1/π*arctan (real a) ≤ 0.31831*(14478/10000) := by
    have := inv_size.2
    have := pi_pos
    gcongr
  have := (abs_le.mp t).1
  change 0 < dv _
  linarith

/-! ### The series for the lower tail -/

/-- `horner_near` for small arguments. -/
theorem horner_sharp {Z : ℚ} {y : ℝ} (z0 : 0 ≤ (Z:ℝ)) (z1 : (Z:ℝ) ≤ 1/32) (y0 : 0 ≤ y) (y1 : y ≤ 1/32) :
    |((Stage.horner AsIf.Atan.atanHalf Z : ℚ) : ℝ) - ser 12 y| ≤ 12/2^159 + 36/100*|(Z:ℝ)-y| := by
  have len : AsIf.Atan.atanHalf.length = 12 := by decide +kernel
  rw [horner_sum, len]
  unfold ser
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i ∈ Finset.range 12, |((AsIf.Atan.atanHalf.getD i 0 : ℤ) : ℝ)/2^160*(Z:ℝ)^i -
      (-1)^i*(y^i/(2*i+1))| ≤ 1/2^159 + (i:ℝ)/(2*i+1)*(1/32)^(i-1)*|(Z:ℝ)-y| := by
    intro i hi
    have c := (Rat.cast_le (K := ℝ)).mpr (half_check i (Finset.mem_range.mp hi))
    push_cast at c
    have p := abs_pow_sub_pow_le (Z:ℝ) y i
    have m0 : 0 ≤ max |(Z:ℝ)| |y| := le_max_of_le_left (abs_nonneg _)
    have m : max |(Z:ℝ)| |y| ^ (i-1) ≤ (1/32)^(i-1) := by
      gcongr
      rw [abs_of_nonneg z0, abs_of_nonneg y0]
      exact max_le z1 y1
    have q : |(-1:ℝ)^i*(1/(2*i+1))*((Z:ℝ)^i - y^i)| ≤ (i:ℝ)/(2*i+1)*(1/32)^(i-1)*|(Z:ℝ)-y| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
      calc _ ≤ 1/(2*(i:ℝ)+1)*(|(Z:ℝ)-y| * i*(1/32)^(i-1)) := by
            gcongr; exact p.trans (by gcongr)
        _ = _ := by ring
    have s : |(((AsIf.Atan.atanHalf.getD i 0 : ℤ) : ℝ)/2^160 - (-1)^i*(1/(2*i+1)))*(Z:ℝ)^i| ≤ 1/2^159 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg z0 i)]
      calc _ ≤ 1/2^159*(1:ℝ) := by gcongr; exact pow_le_one₀ z0 (z1.trans (by norm_num))
        _ = _ := mul_one _
    rw [show ((AsIf.Atan.atanHalf.getD i 0 : ℤ) : ℝ)/2^160*(Z:ℝ)^i - (-1)^i*(y^i/(2*i+1)) =
      (((AsIf.Atan.atanHalf.getD i 0 : ℤ) : ℝ)/2^160 - (-1)^i*(1/(2*i+1)))*(Z:ℝ)^i +
        (-1)^i*(1/(2*i+1))*((Z:ℝ)^i - y^i) by ring]
    exact (abs_add_le _ _).trans (add_le_add s q)
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
  have g0 := abs_nonneg ((Z:ℝ)-y)
  have c : ∑ i ∈ Finset.range 12, (i:ℝ)/(2*i+1)*(1/32)^(i-1) ≤ 36/100 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  gcongr
  push_cast; norm_num

/-- `1/a`. -/
theorem inverse_pair (fa : finite a) (lo : 8 ≤ real a) (hi : real a ≤ 2^28) :
    Ok (inverse a) ∧ |dv (inverse a) - 1/real a| ≤ 1407/100/2^49/real a := by
  have x0 : 0 < real a := by linarith
  obtain ⟨o1, o2, o3, o4, -⟩ := one_word
  obtain ⟨ok, -, e⟩ := df_div_pair (r := ⟨0x3f800000#32, 0#32⟩) (d := ⟨a, 0#32⟩)
    ⟨o1, o2, by change |real 0#32| ≤ _; rw [o4, abs_zero]; positivity⟩
    ⟨fa, o2, by change |real 0#32| ≤ _; rw [o4, abs_zero]; positivity⟩ (le_trans (by norm_num) lo)
    (hi.trans (by norm_num)) (by change _ ≤ |real 0x3f800000#32|; rw [o3]; norm_num)
    (by change |real 0x3f800000#32| ≤ _; rw [o3]; norm_num)
  have d1 : dv (⟨a, 0#32⟩ : DF) = real a := by unfold dv; dsimp only; rw [o4, add_zero]
  have d2 : dv (⟨0x3f800000#32, 0#32⟩ : DF) = 1 := by unfold dv; dsimp only; rw [o4, o3, add_zero]
  rw [d1, d2] at e
  change |_| ≤ _ * |real 0x3f800000#32| at e
  rw [o3, abs_one, mul_one] at e
  refine ⟨ok, ?_⟩
  change |real a*dv (inverse a) - 1| ≤ _ at e
  rw [show dv (inverse a) - 1/real a = (real a*dv (inverse a) - 1)/real a by field_simp, abs_div, abs_of_pos x0]
  gcongr
  exact e.trans (by norm_num)

/-- The high word of a pair close to `y`. -/
theorem hi_near {t : DF} {y e : ℝ} (ok : Ok t) (near : |dv t - y| ≤ e) (y0 : 0 ≤ y) (small : e ≤ y/2^30) :
    |real t.hi - y| ≤ y/2^23 := by
  have s := ok.small
  have n := abs_le.mp near
  have a := abs_add_le (real t.hi + real t.lo) (-real t.lo)
  rw [abs_neg, add_neg_cancel_right] at a
  have b : |real t.hi + real t.lo| ≤ y + e := by
    change |dv t| ≤ _; rw [abs_le]; constructor <;> linarith [n.1, n.2]
  have l := abs_le.mp s
  unfold dv at n
  have h : |real t.hi| ≤ (y + y/2^30)*(1+1/2^23) := by linarith
  rw [abs_le]
  constructor <;> linarith [n.1, n.2, l.1, l.2]

theorem series_near (fa : finite a) (lo : 8 ≤ real a) (hi : real a ≤ 2^28) :
    ∃ s, Nearest s (fadd (AsIf.CauchyCdf.series a).hi (AsIf.CauchyCdf.series a).lo) ∧
      |s - 1/π*arctan (1/real a)| ≤ 19/2^49/real a := by
  have x0 : 0 < real a := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1/real a := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ 1/8 := by rw [hu]; gcongr
  have u2 : 1/2^28 ≤ u := by rw [hu]; gcongr
  obtain ⟨iok, i1⟩ := inverse_pair fa lo hi
  rw [← hu, show 1407/100/2^49/real a = 1407/100/2^49*u by rw [hu]; ring] at i1
  have ih := hi_near iok i1 u0.le (by norm_num; linarith)
  unfold AsIf.CauchyCdf.series
  generalize inverse a = I at *
  have ih' := abs_le.mp ih
  have h0 : 0 < real I.hi := by linarith [ih'.1]
  have h1 : real I.hi ≤ u*(1+1/2^23) := by linarith [ih'.2]
  have h2 : u*(1-1/2^23) ≤ real I.hi := by linarith [ih'.1]
  have usq : u*u ≤ 1/64 := by
    calc u*u ≤ 1/8*(1/8) := by gcongr
      _ = _ := by norm_num
  have usq0 : 1/2^56 ≤ u*u := by
    calc (1:ℝ)/2^56 = 1/2^28*(1/2^28) := by norm_num
      _ ≤ _ := by gcongr
  have hh : |real I.hi*real I.hi| = real I.hi*real I.hi := abs_of_pos (mul_pos h0 h0)
  have hh1 : real I.hi*real I.hi ≤ u*u*(1+1/2^21) := by
    calc real I.hi*real I.hi ≤ u*(1+1/2^23)*(u*(1+1/2^23)) := by gcongr
      _ = u*u*((1+1/2^23)*(1+1/2^23)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hh2 : u*u*(1-1/2^21) ≤ real I.hi*real I.hi := by
    calc u*u*(1-1/2^21) ≤ u*u*((1-1/2^23)*(1-1/2^23)) := by gcongr; norm_num
      _ = u*(1-1/2^23)*(u*(1-1/2^23)) := by ring
      _ ≤ _ := by
        have : 0 ≤ u*(1-1/2^23) := mul_nonneg u0.le (by norm_num)
        gcongr
  have slack : |real I.lo| ≤ 1/2^24*(1+1/2^20)*|real I.hi| := iok.small.trans (by gcongr; norm_num)
  -- The square.
  obtain ⟨qok, q1⟩ := Hypot1.df_mul_real iok.hi iok.lo iok.hi iok.lo slack slack (by rw [hh]; linarith)
    (by rw [hh]; norm_num at usq0 ⊢; linarith)
  rw [hh] at q1
  generalize asif_df_mul I I = q at *
  have q2 : |dv q - u*u| ≤ 41/2^49*(u*u) := by
    have a1 : |dv I*dv I - u*u| ≤ 2815/100/2^49*(u*u) := by
      have e : dv I*dv I - u*u = (dv I - u)*(dv I - u) + 2*u*(dv I - u) := by ring
      have b1 : |(dv I - u)*(dv I - u)| ≤ 1407/100/2^49*u*(1407/100/2^49*u) := by rw [abs_mul]; gcongr
      have b2 : |2*u*(dv I - u)| ≤ 2*u*(1407/100/2^49*u) := by
        rw [abs_mul, abs_of_pos (show 0 < 2*u by positivity)]; gcongr
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_sub_nonneg ?_))
      have : 0 ≤ u*u := by positivity
      norm_num; linarith
    have t := abs_sub_le (dv q) (dv I*dv I) (u*u)
    have q1' : (6/2^48 + 1/2^64)*(real I.hi*real I.hi) ≤ (6/2^48 + 1/2^64)*(u*u*(1+1/2^21)) := by gcongr
    norm_num at a1 q1 q1' ⊢; linarith
  have qh := hi_near qok q2 (by positivity) (by norm_num; linarith)
  have qh' := abs_le.mp qh
  have q0 : 0 < real q.hi := by linarith [qh'.1]
  have ql := qok.small
  rw [abs_of_pos q0] at ql
  -- The series.
  have un : ((Model.unit : ℚ) : ℝ) = 2^160 := by unfold Model.unit; push_cast; rfl
  have fit : AsIf.Sincos.Fits q AsIf.AtOver.zHi AsIf.AtOver.zLo := by
    refine ⟨qok.hi, qok.lo, AsIf.Atan.in_of_within0 (within_of_real ?_), AsIf.Atan.in_of_within0 (within_of_real ?_)⟩
    · rw [← Softsign.real_rv, abs_of_pos q0]
      push_cast; rw [un]; norm_num; linarith [qh'.2]
    · rw [← Softsign.real_rv]
      push_cast; rw [un]; norm_num at ql ⊢; linarith [qh'.2]
  obtain ⟨g1, g2, g3, near⟩ := AsIf.AtOver.tail_near fit
  have pok := ok_of_normal g1 g2 g3
  have near := cast_within near
  push_cast at near
  rw [cast_sum] at near
  have z : ((AsIf.Sincos.sum q : ℚ) : ℝ) = dv q := cast_sum _
  have q3 := abs_le.mp q2
  have hn := horner_sharp (Z := AsIf.Sincos.sum q) (y := u*u) (by rw [z]; linarith [q3.1])
    (by rw [z]; linarith [q3.2]) (by positivity) (usq.trans (by norm_num))
  rw [z] at hn
  have sr := arctan_series_pos u0.le (u1.trans_lt (by norm_num)) 12
  rw [pow_two] at sr
  obtain ⟨S, hS⟩ : ∃ S, S = arctan u/u := ⟨_, rfl⟩
  have eS : arctan u = u*S := by rw [hS]; field_simp
  have tl : |ser 12 (u*u) - S| ≤ 1/2^70 := by
    rw [show ser 12 (u*u) - S = -(arctan u - u*ser 12 (u*u))/u by rw [hS]; field_simp; ring, abs_div, abs_neg,
      abs_of_pos u0, div_le_iff₀ u0]
    refine sr.trans ?_
    calc u^(2*12+1)/(2*((12:ℕ):ℝ)+1) = u^24/25*u := by push_cast; ring
      _ ≤ (1/8)^24/25*u := by gcongr
      _ ≤ _ := by exact mul_le_mul_of_nonneg_right (by norm_num) u0.le
  have S1 : S ≤ 1 := by rw [hS, div_le_one u0]; exact arctan_le u0.le
  have S0 : 98/100 ≤ S := by
    rw [hS, le_div_iff₀ u0]
    refine le_trans ?_ (arctan_ge u0.le)
    rw [le_div_iff₀ (by positivity)]
    calc 98/100*u*(1+u^2) = u*(98/100*(1+u*u)) := by ring
      _ ≤ u*1 := by gcongr; linarith
      _ = u := mul_one u
  generalize AsIf.AtOver.tail q = p at *
  have p1 : |dv p - S| ≤ 1861/100/2^49 := by
    change |realPair p - S| ≤ _
    have a1 := abs_sub_le (realPair p) ((Stage.horner AsIf.Atan.atanHalf (AsIf.Sincos.sum q) : ℚ) : ℝ) (ser 12 (u*u))
    have a2 := abs_sub_le (realPair p) (ser 12 (u*u)) S
    norm_num at near hn tl q2 a1 a2 usq ⊢; linarith
  have ph := abs_le.mp (hi_near pok p1 (by linarith) (by norm_num; linarith))
  have p0 : 0 < real p.hi := by linarith [ph.1]
  -- The product.
  have m0 : |real I.hi*real p.hi| = real I.hi*real p.hi := abs_of_pos (mul_pos h0 p0)
  have m1 : real I.hi*real p.hi ≤ u*(1+1/2^21) := by
    calc real I.hi*real p.hi ≤ u*(1+1/2^23)*(1+1/2^23) := by
          gcongr; linarith [ph.2]
      _ = u*((1+1/2^23)*(1+1/2^23)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have m2 : u*(9/10) ≤ real I.hi*real p.hi := by
    calc u*(9/10) ≤ u*((1-1/2^23)*(95/100)) := by gcongr; norm_num
      _ = u*(1-1/2^23)*(95/100) := by ring
      _ ≤ _ := by gcongr; linarith [ph.1]
  obtain ⟨wok, w1⟩ := Hypot1.df_mul_real iok.hi iok.lo pok.hi pok.lo slack (pok.small.trans (by gcongr; norm_num))
    (by rw [m0]; norm_num; linarith) (by rw [m0]; norm_num at u2 ⊢; linarith)
  rw [m0] at w1
  generalize asif_df_mul I p = w at *
  have w2 : |realPair w - arctan u| ≤ 447/10/2^49*u := by
    change |dv w - _| ≤ _
    have a1 : |(dv I - u)*dv p| ≤ 1407/100/2^49*u*(1+1/2^40) := by
      rw [abs_mul]
      gcongr
      have := abs_le.mp p1
      rw [abs_le]; norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    have a2 : |u*(dv p - S)| ≤ u*(1861/100/2^49) := by rw [abs_mul, abs_of_pos u0]; gcongr
    have e : dv w - arctan u = (dv w - dv I*dv p) + (dv I - u)*dv p + u*(dv p - S) := by rw [eS]; ring
    have w1' : (6/2^48 + 1/2^64)*(real I.hi*real p.hi) ≤ (6/2^48 + 1/2^64)*(u*(1+1/2^21)) := by gcongr
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    norm_num at a1 a2 w1 w1' ⊢; linarith
  have at1 : arctan u ≤ u := arctan_le u0.le
  have at0 : 98/100*u ≤ arctan u := by rw [eS, mul_comm]; gcongr
  obtain ⟨o, r, -, -⟩ := pi_step wok (y := arctan u) (by norm_num at u2 ⊢; linarith) (by linarith) w2
    (by norm_num; linarith)
  have fin : |dv (asif_df_mul w invPair) - 1/π*arctan u| ≤ 19/2^49*u := by
    refine r.trans ?_
    norm_num; linarith
  refine ⟨_, nearest_pair o.hi o.lo ?_, ?_⟩
  · have k : 0.3183*arctan u ≤ 1/π*arctan u := by
      have := inv_size.1
      gcongr
    have := (abs_le.mp fin).1
    change 0 < dv _
    norm_num at k this; linarith
  · rw [← hu, show 19/2^49/real a = 19/2^49*u by rw [hu]; ring]
    exact fin

/-! ### The errors of the runs -/

theorem angle_eq (f : Fields a b m) : angle b m = 1/π*arctan (real a) := by unfold angle; rw [f.quot]

theorem cdfErr_small {x : ℝ} (h : x ≤ 1) : cdfErr x ≤ (5+12*x)/2^49 := by
  unfold cdfErr
  split
  · apply div_le_div_of_nonneg_right _ (by positivity); norm_num at *; linarith
  · exact le_rfl

theorem cdfErr_large {x : ℝ} (h : 1 ≤ x) : cdfErr x ≤ (24+20/x)/2^49 := by
  have x0 : 0 < 20/x := by positivity
  unfold cdfErr
  rw [ite_eq_right (by linarith)]
  split
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith
  · exact le_rfl

theorem err_code (f : Fields a b m) {tail : Bool} (side : tail = false ∨ b < 130) {l h : ℕ} (l0 : 0 < l)
    (lm : l ≤ m) (mh : m ≤ h) : cdfErr (real a)*2^200 ≤ errAt tail b l h := by
  have x0 := f.pos
  have bd := f.bounds
  have M : (0:ℝ) < m := by exact_mod_cast l0.trans_le lm
  have L : (0:ℝ) < l := by exact_mod_cast l0
  have LM : (l:ℝ) ≤ m := by exact_mod_cast lm
  have up : (m:ℝ) ≤ h := by exact_mod_cast mh
  have sel : (tail && Nat.ble 130 b) = false := by
    rcases side with s | s
    · rw [s]; rfl
    · rw [ble_false s, Bool.and_false]
  have xh : real a*2^151 ≤ h*2^(b+1) := by
    rw [f.value]
    calc (m:ℝ)*2^b/2^150*2^151 = m*2^(b+1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  unfold errAt
  rw [sel, Bool.cond_false]
  rcases Nat.lt_or_ge 122 b with c | c
  · rw [ble_false c, Bool.cond_false]
    rcases Nat.lt_or_ge 126 b with c' | c'
    · rw [ble_false c', Bool.cond_false]
      have x1 : 1 ≤ real a := by have := f.lower (k := 0) (by omega); rwa [pow_zero] at this
      have g := floor_up (20*2^301) (d := 2^b*l) (by positivity)
      have i : 20/real a*2^151 ≤ 20*2^301/(2^b*l) := by
        have : (20:ℝ)/(m*2^b/2^150)*2^151 = 20*2^301/(2^b*m) := by
          rw [show (2:ℝ)^301 = 2^150*2^151 by norm_num]; field_simp
        rw [f.value, this]; gcongr
      push_cast at g ⊢
      calc _ ≤ (24+20/real a)/2^49*2^200 := by gcongr; exact cdfErr_large x1
        _ = 24*2^151 + 20/real a*2^151 := by generalize 20/real a = t; ring
        _ ≤ _ := by linarith
    · rw [Nat.ble_eq.mpr c', Bool.cond_true]
      have x1 : real a ≤ 1 := by have := (f.upper (k := 0) (by omega)).le; rwa [pow_zero] at this
      push_cast
      calc _ ≤ (5+12*real a)/2^49*2^200 := by gcongr; exact cdfErr_small x1
        _ = 5*2^151 + 12*(real a*2^151) := by ring
        _ ≤ 5*2^151 + 12*(h*2^(b+1)) := by gcongr
        _ = _ := by ring
  · rw [Nat.ble_eq.mpr c, Bool.cond_true]
    have x1 : real a ≤ 1/16 := by
      have p : (2:ℝ)^b ≤ 2^122 := pow_le_pow_right₀ (by norm_num) c
      have := bd.2
      norm_num at p this ⊢; linarith
    push_cast
    unfold cdfErr
    rw [ite_eq_left x1]
    calc (1+1/2^17+19*real a)/2^49*(2:ℝ)^200 = (2:ℝ)^151 + (2:ℝ)^134 + 19*(real a*2^151) := by ring
      _ ≤ (2:ℝ)^151 + (2:ℝ)^134 + 19*((h:ℝ)*2^(b+1)) := by gcongr
      _ = _ := by ring

theorem tail_code (f : Fields a b m) (lo : 130 ≤ b) {l h : ℕ} (l0 : 0 < l) (lm : l ≤ m) :
    19/2^49/real a*2^200 ≤ errAt true b l h := by
  have M : (0:ℝ) < m := by exact_mod_cast l0.trans_le lm
  have L : (0:ℝ) < l := by exact_mod_cast l0
  have LM : (l:ℝ) ≤ m := by exact_mod_cast lm
  have g := floor_up (19*2^301) (d := 2^b*l) (by positivity)
  have i : 19/2^49/real a*2^200 ≤ 19*2^301/(2^b*l) := by
    have : (19:ℝ)/2^49/(m*2^b/2^150)*2^200 = 19*2^301/(2^b*m) := by
      rw [show (2:ℝ)^301 = 2^150*2^151 by norm_num, show (2:ℝ)^200 = 2^49*2^151 by norm_num]
      generalize (2:ℝ)^b = B at *
      field_simp
    rw [f.value, this]; gcongr
  unfold errAt
  rw [Nat.ble_eq.mpr lo, Bool.and_self, Bool.cond_true]
  push_cast at g ⊢
  linarith

/-- The distance of `arctan(x)/π` from the midpoints is more than the error. -/
def Clear (tail : Bool) (b h m : ℕ) : Prop := ∃ l r D : ℕ, 0 < l ∧ l ≤ m ∧ m ≤ r ∧ errAt tail b l r < D ∧
  4*D ≤ 2^(200-h) ∧ ∀ z : ℤ, z % 2 = 1 → (D:ℝ) ≤ |angle b m*2^200 - z*2^(200-h)|

theorem sizes_facts {u : Run} (ok : sizes u = true) : 2^23 ≤ u.lo ∧ 4*u.margin ≤ 2^(200-u.h) ∧ 25 ≤ u.h ∧ u.h ≤ 100 := by
  simp only [sizes, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, k2⟩, k3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, k12⟩, -⟩, k14⟩, k15⟩ := ok
  exact ⟨k2.trans k3, k12, k14, k15⟩

theorem run_away {u : Run} {tail : Bool} (ok : sizes u = true)
    (clear : u.clear invPi (Packed.moments (28+6*u.k) u.k) = true) (room : errAt tail u.b u.lo u.hi + 2^121 ≤ u.margin)
    (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) : Clear tail u.b u.h m := by
  obtain ⟨k1, k2, -, -⟩ := sizes_facts ok
  have : (0:ℕ) < 2^121 := by norm_num
  exact ⟨u.lo, u.hi, u.margin, by omega, lo, hi.le, by omega, k2, run_margin ok clear lo hi hl⟩

theorem point_away {tail : Bool} {h : ℕ} (m0 : 0 < m) (p : pointFar tail b h m = true) : Clear tail b h m := by
  unfold pointFar at p
  rw [Nat.ble_eq] at p
  have q : 4*Cauchy.gap (exact b m) (2^(200-h)) ≤ 2^(200-h) := by unfold Cauchy.gap; omega
  have g := gap_real (P := exact b m) (t := angle b m*2^200) (H := 2^(200-h)) (d := 2^97) (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact angle_near b m0)
  generalize Cauchy.gap (exact b m) (2^(200-h)) = G at *
  have s1 : (2:ℕ)^97 < 2^121 := by norm_num
  refine ⟨m, m+1, G - 2^97, m0, le_rfl, by omega, by omega, by omega, fun z hz => ?_⟩
  have := g z hz
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

/-! ### The computed results below `2^28` -/

/-- The distribution function. -/
noncomputable def cdf (x : W) : ℝ := 1/2 + 1/π*arctan (real x)
/-- Its lower tail at `-x`. -/
noncomputable def below (x : ℝ) : ℝ := 1/2 - 1/π*arctan x

theorem below_inv {x : ℝ} (x0 : 0 < x) : below x = 1/π*arctan (1/x) := by
  have p := pi_ne_zero
  unfold below
  rw [one_div x, arctan_inv_of_pos x0, mul_sub]
  congr 1
  field_simp

theorem mag_pos {x : W} (h : x.toNat < 2^31) : mag x = x := by
  apply BitVec.eq_of_toNat_eq; rw [mag_toNat, Nat.mod_eq_of_lt h]

theorem cdf_neg {x : W} (h : 2^31 ≤ x.toNat) : cdf x = below (real (mag x)) := by
  have m := mag_toNat x
  have e : real x = -real (mag x) := by
    rw [real_of_code (a := mag x) (by omega), m]
    unfold real
    rw [val_signed, ite_eq_left h]; push_cast; ring
  unfold cdf below
  rw [e, arctan_neg]; ring

theorem turn_size {x : ℝ} (x0 : 0 < x) : 0 < 1/π*arctan x ∧ 1/π*arctan x < 1/2 := by
  have p := pi_pos
  have a : 0 < arctan x := by rw [← arctan_zero]; exact arctan_strictMono x0
  refine ⟨by positivity, ?_⟩
  rw [show (1:ℝ)/2 = 1/π*(π/2) by field_simp]
  exact mul_lt_mul_of_pos_left (arctan_lt_pi_div_two x) (by positivity)

theorem upper_clear {x : W} (f : Fields x b m) (lo : 100 ≤ b) (hi : b < 152) (c : Clear false b 25 m) :
    Nearest (cdf x) (upper x) := by
  obtain ⟨l, r, D, l0, lm, mr, room, small, odd⟩ := c
  have p : (2:ℝ)^100 ≤ 2^b := pow_le_pow_right₀ (by norm_num) lo
  obtain ⟨s, n, near⟩ := upper_near f.fin (by have := f.bounds.1; norm_num at p this ⊢; linarith)
    (f.upper (by omega)).le
  obtain ⟨t0, t1⟩ := turn_size f.pos
  have ec := err_code f (.inl rfl) l0 lm mr
  have e : (2:ℝ)^(200-25) = 2^175 := by norm_num
  refine round_near (t := cdf x) (h := 25) (j := 0) (D := D) (e := errAt false b l r) n (by ring) (by norm_num) ?_ room small
    (.inr ?_) ?_ fun z hz => ?_
  · refine le_trans ?_ ec
    rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_right near (by positivity)
  · rw [e]; unfold cdf; linarith
  · rw [e]; unfold cdf; linarith
  · refine (odd (z - 2^24) (by omega)).trans (le_of_eq ?_)
    rw [angle_eq f, e]; unfold cdf; push_cast
    congr 1; ring

theorem lower_clear {h : ℕ} {w : W} {s : ℝ} (f : Fields a b m) (n : Nearest s w) (c : ∃ D : ℕ, |s - below (real a)| * 2^200 < D ∧
      4*D ≤ 2^(200-h) ∧ ∀ z : ℤ, z % 2 = 1 → (D:ℝ) ≤ |angle b m*2^200 - z*2^(200-h)|)
    (h1 : 25 ≤ h) (h2 : h ≤ 100) (low : (2:ℝ)^24*2^(200-h) ≤ below (real a)*2^200)
    (high : below (real a)*2^200 ≤ (2:ℝ)^25*2^(200-h)) : Nearest (below (real a)) w := by
  obtain ⟨D, near, small, odd⟩ := c
  have H : (2:ℝ)^200 = 2*(2*2^(h-2))*2^(200-h) := by
    rw [show (2:ℝ)*(2*2^(h-2)) = 2^h by rw [← pow_succ', ← pow_succ']; congr 1; omega, ← pow_add]; congr 1; omega
  have G : (0:ℝ) < 2^(200-h) := by positivity
  have odd' : ∀ z : ℤ, z % 2 = 1 → (D:ℝ)/2^(200-h) ≤ |below (real a)*2^h - z| := fun z hz => by
    rw [div_le_iff₀ G, ← abs_of_pos G, ← abs_mul]
    have o := odd (2*2^(h-2) - z) (by omega)
    refine o.trans (le_of_eq ?_)
    rw [← abs_neg]
    congr 1
    have e : (below (real a)*2^h)*2^(200-h) = below (real a)*2^200 := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [sub_mul, e, angle_eq f]
    unfold below
    push_cast
    linear_combination (-1/2)*H
  have e : below (real a)*2^200 = below (real a)*2^h*2^(200-h) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [e] at low high
  have sm : (D:ℝ)/2^(200-h) ≤ 1/2 := by
    have : 4*(D:ℝ) ≤ 2^(200-h) := by exact_mod_cast small
    rw [div_le_iff₀ G]; linarith
  have far := far_low (show h ≤ 150 by omega) (.inr (le_of_mul_le_mul_right low G)) (le_of_mul_le_mul_right high G) sm odd'
  have P : (0:ℝ) < 2^200 := by positivity
  refine nearest_far n (ε := D/2^200) (by rw [lt_div_iff₀ P]; exact near) fun i => ?_
  have g := far i
  rw [div_le_iff₀ G, mul_assoc, ← pow_add, show h + (200-h) = 200 by omega] at g
  rw [div_le_iff₀ P]; exact g

theorem left_mid {a : W} (h : a.toNat < 155*2^23) : left a = fadd (AsIf.CauchyCdf.series a).hi (AsIf.CauchyCdf.series a).lo := by
  unfold left; rw [ule_f (a := 0x4d800000#32) (b := a) (show a.toNat < 0x4d800000 by omega)]; rfl

theorem eight (f : Fields a b m) : flt a 0x41000000#32 = decide (b < 130) := by
  have w : finite (0x41000000#32 : W) ∧ val 0x41000000#32 = 2^152 := by unfold finite; decide +kernel
  have i := AsIf.MathCore.flt_iff f.fin w.1
  have r : val a < val 0x41000000#32 ↔ real a < 2^3 := by
    rw [w.2]; unfold real
    rw [div_lt_iff₀ (by positivity), show (2:ℝ)^3*2^149 = ((2^152 : ℤ) : ℝ) by norm_num]
    exact Int.cast_lt.symm
  rw [Bool.eq_iff_iff, i, r, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => f.upper (by omega)⟩
  by_contra n
  exact absurd h (not_lt.mpr (f.lower (by omega)))

theorem next_pos {x : W} (h : x.toNat < 2^31) : next x = upper x := by
  unfold next; rw [mag_pos h, neg_eq, decide_eq_false (by omega)]; rfl
theorem next_neg {x : W} (h : 2^31 ≤ x.toNat) (f : Fields (mag x) b m) :
    next x = cond (decide (b < 130)) (lower (mag x)) (left (mag x)) := by
  unfold next; rw [neg_eq, decide_eq_true h, eight f]; rfl

theorem lower_all (f : Fields a b m) (lo : 100 ≤ b) (hi : b < 155) {h : ℕ} (c : Clear true b h m) (h1 : 25 ≤ h) (h2 : h ≤ 100)
    (low : (2:ℝ)^24*2^(200-h) ≤ below (real a)*2^200) (high : below (real a)*2^200 ≤ (2:ℝ)^25*2^(200-h)) :
    Nearest (below (real a)) (cond (decide (b < 130)) (lower a) (left a)) := by
  obtain ⟨l, r, D, l0, lm, mr, room, small, odd⟩ := c
  have room : (errAt true b l r : ℝ) < D := by exact_mod_cast room
  rcases Nat.lt_or_ge b 130 with c | c
  · rw [decide_eq_true c, Bool.cond_true]
    have p : (2:ℝ)^100 ≤ 2^b := pow_le_pow_right₀ (by norm_num) lo
    obtain ⟨s, n, near⟩ := lower_near f.fin (by have := f.bounds.1; norm_num at p this ⊢; linarith)
      ((f.upper (k := 3) (by omega)).le.trans (by norm_num))
    refine lower_clear f n ⟨D, ?_, small, odd⟩ h1 h2 low high
    refine lt_of_le_of_lt ?_ room
    refine le_trans ?_ (err_code f (.inr c) l0 lm mr)
    exact mul_le_mul_of_nonneg_right near (by positivity)
  · rw [decide_eq_false (by omega), Bool.cond_false, left_mid (by have := f.code; have := f.m2; omega)]
    obtain ⟨s, n, near⟩ := series_near f.fin ((le_of_eq (by norm_num)).trans (f.lower (k := 3) (by omega)))
      (f.upper (k := 28) (by omega)).le
    rw [← below_inv f.pos] at near
    refine lower_clear f n ⟨D, ?_, small, odd⟩ h1 h2 low high
    refine lt_of_le_of_lt ?_ room
    refine le_trans ?_ (tail_code f c l0 lm)
    exact mul_le_mul_of_nonneg_right near (by positivity)

/-! ### The listed inputs and the table -/

theorem below_low {x : ℝ} (x0 : 0 < x) (h : x ≤ 2^28) : 1/2^31 ≤ below x := by
  have i := inv_size.1
  have a : 1/2^29 ≤ arctan (1/x) := by
    refine le_trans ?_ (arctan_mono (show 1/2^28 ≤ 1/x by gcongr))
    refine le_trans ?_ (arctan_ge (by positivity))
    norm_num
  rw [below_inv x0]
  calc (1:ℝ)/2^31 ≤ 0.3183*(1/2^29) := by norm_num
    _ ≤ _ := by gcongr

theorem below_pos {x : ℝ} (x0 : 0 < x) : 0 < below x := by unfold below; linarith [(turn_size x0).2]

theorem exactAt_near {x : W} (lo : 2^23 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 155*2^23) :
    |cdf x*2^0*2^200 - exactAt x.toNat| ≤ 2^100 := by
  have M := mag_toNat x
  have lt := x.isLt
  have f := fields_of (a := mag x) (by omega) (by omega)
  have n := angle_near ((mag x).toNat/2^23) (m := 2^23 + (mag x).toNat%2^23) (by omega)
  rw [angle_eq f] at n
  have n := abs_le.mp n
  have e2 : x.toNat%2^23 = (mag x).toNat%2^23 := by omega
  have p : (2:ℝ)^97 ≤ 2^100 := by norm_num
  unfold exactAt
  rw [e2, pow_zero, mul_one]
  rcases Nat.lt_or_ge x.toNat (2^31) with s | s
  · rw [Nat.blt_eq.mpr s, Bool.cond_true, show x.toNat/2^23 = (mag x).toNat/2^23 by omega]
    unfold cdf
    rw [mag_pos s] at n ⊢
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, abs_le]
    have h : (1:ℝ)/2*2^200 = 2^199 := by norm_num
    constructor <;> linarith [n.1, n.2]
  · rw [show Nat.blt x.toNat (2^31) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false,
      show (x.toNat-2^31)/2^23 = (mag x).toNat/2^23 by omega, cdf_neg s]
    have low := below_low f.pos (f.upper (k := 28) (by omega)).le
    unfold below at low ⊢
    generalize exact ((mag x).toNat/2^23) (2^23 + (mag x).toNat%2^23) = E at *
    generalize 1/π*arctan (real (mag x)) = A at *
    have h : (1:ℝ)/2*2^200 = 2^199 := by norm_num
    have le : E ≤ 2^199 := by
      have : (E:ℝ) ≤ ((2^199 : ℕ) : ℝ) := by
        push_cast; linarith [n.1]
      exact_mod_cast this
    rw [Nat.cast_sub le, Nat.cast_pow, Nat.cast_ofNat, abs_le]
    constructor <;> linarith [n.1, n.2]

theorem hard_nearest {x : W} (lo : 2^23 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 155*2^23)
    (h : (hard.any fun l => l.contains x.toNat) = true) : Nearest (cdf x) (next x) := by
  obtain ⟨l, hl, p⟩ := List.any_eq_true.mp h
  have r := List.all_eq_true.mp (hard_ok l hl) _ (List.contains_iff_mem.mp p)
  have u : BitVec.ule 0x4d800000#32 (mag x) = false :=
    ule_f (by rw [mag_toNat]; change _ < 0x4d800000; omega)
  simp only [runOk, Sweep.forceNat_eq] at r
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, nextF_eq x u] at r
  exact AsIfReal.AtOver.nearest_inside r (exactAt_near lo hi)

/-- **Positive inputs** below `2^25`, except for the table. -/
theorem upper_run {x : W} (f : Fields x b m) (lo : 100 ≤ b) (hi : b < 152) (tab : x.toNat ∉ table.map Prod.fst) :
    Nearest (cdf x) (next x) := by
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  obtain ⟨u, hu, rfl, ul, uh⟩ := up_of lo hi c1 c2
  have ok := List.all_eq_true.mp ups_ok u hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨ok, h25⟩, -⟩, room⟩ := ok
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp up_points u hu) m hl
    rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, known,
      Bool.or_eq_true, show codeOf u.b m = x.toNat by unfold codeOf; omega, h25] at p
    rcases p with p | p | p
    · rw [next_pos (by omega)]
      exact upper_clear f lo hi (point_away (by omega) p)
    · exact absurd (List.contains_iff_mem.mp p) tab
    · exact hard_nearest (by omega) (by omega) p
  · rw [next_pos (by omega)]
    have c := run_away ok (up_run hu (ups_clear u.b (List.mem_range'_1.mpr (by omega)))) room ul uh hl
    rw [h25] at c
    exact upper_clear f lo hi c

/-- **Negative inputs** above `-2^28`, except for the table. -/
theorem lower_run {x : W} (neg : 2^31 ≤ x.toNat) (f : Fields (mag x) b m) (lo : 100 ≤ b) (hi : b < 155)
    (tab : x.toNat ∉ table.map Prod.fst) : Nearest (cdf x) (next x) := by
  have lt := x.isLt
  have M := mag_toNat x
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  by_cases one : x.toNat = 0xbf800000
  · exact hard_nearest (by omega) (by omega) (by rw [one]; exact one_known)
  have c0 : start b ≤ m := by
    unfold start
    cases e : Nat.beq b 127 with
    | true => have := Nat.beq_eq.mp e; rw [Bool.cond_true]; omega
    | false => rw [Bool.cond_false]; exact c1
  obtain ⟨u, hu, rfl, ul, uh⟩ := down_of lo hi c0 c2
  have ok := List.all_eq_true.mp downs_ok u hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨ok, fits⟩, -⟩, room⟩ := ok
  obtain ⟨k1, -, k3, k4⟩ := sizes_facts ok
  -- The binade of the results.
  have ends : (2:ℝ)^24*2^(200-u.h) ≤ below (real (mag x))*2^200 ∧ below (real (mag x))*2^200 ≤ (2:ℝ)^25*2^(200-u.h) := by
    unfold lowerFits at fits
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at fits
    have g1 : (2:ℝ)^24*2^(200-u.h) + exact u.b (u.hi-1) + 2^100 ≤ 2^199 := by exact_mod_cast fits.1
    have g2 : (2:ℝ)^199 + 2^100 ≤ exact u.b u.lo + 2^25*2^(200-u.h) := by exact_mod_cast fits.2
    have n1 := abs_le.mp (angle_near u.b (m := u.hi-1) (by omega))
    have n2 := abs_le.mp (angle_near u.b (m := u.lo) (by omega))
    have m1 := mul_le_mul_of_nonneg_right (angle_mono u.b (show m ≤ u.hi-1 by omega)) (show (0:ℝ) ≤ 2^200 by positivity)
    have m2 := mul_le_mul_of_nonneg_right (angle_mono u.b ul) (show (0:ℝ) ≤ 2^200 by positivity)
    rw [angle_eq f] at m1 m2
    unfold below
    have h : (1:ℝ)/2*2^200 = 2^199 := by norm_num
    have p : (2:ℝ)^97 ≤ 2^100 := by norm_num
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2]
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp down_points u hu) m hl
    rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, known,
      Bool.or_eq_true, show 2^31 + codeOf u.b m = x.toNat by unfold codeOf; omega] at p
    rcases p with p | p | p
    · rw [next_neg neg f, cdf_neg neg]
      exact lower_all f lo hi (point_away (by omega) p) k3 k4 ends.1 ends.2
    · exact absurd (List.contains_iff_mem.mp p) tab
    · exact hard_nearest (by omega) (by omega) p
  · rw [next_neg neg f, cdf_neg neg]
    have c := run_away ok (down_run hu (downs_clear u.b (List.mem_range'_1.mpr (by omega)))) room ul uh hl
    exact lower_all f lo hi c k3 k4 ends.1 ends.2

/-! ### The quotient -/

/-- One rounding of a scaled integer. -/
theorem nearest_down {y : W} {N s : ℕ} (h : y.toNat = round F (2^s) N) : Nearest ((N:ℝ)/2^149/2^s) y := by
  have h : y.toNat = round F (2^s) (N*2^0) := by rw [pow_zero, mul_one]; exact h
  refine ⟨?_, fun i hi => ?_⟩
  · rw [h, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1
  · rw [round_cut (g := 0) h hi]
    have S : (0:ℝ) < 2^200*2^s := by positivity
    have a : cut i = ((mid i*2^(s+50+8*0) : ℕ) : ℝ)/(2^200*2^s) := by
      unfold cut; push_cast
      rw [show s+50+8*0 = s+50 by omega, pow_add, show (2:ℝ)^200 = 2^150*2^50 by norm_num]
      field_simp
    have b : (N:ℝ)/2^149/2^s = ((N*2^(51+8*0)*2^0 : ℕ) : ℝ)/(2^200*2^s) := by
      push_cast
      rw [show (2:ℝ)^200 = 2^149*2251799813685248 by norm_num]
      field_simp
    rw [a, b, div_lt_div_iff_of_pos_right S, div_left_inj₀ S.ne', Nat.cast_lt, Nat.cast_inj]

/-- The multiplication by `2^-64`. -/
theorem scaled_word (f : Fields a b m) (lo : 155 ≤ b) (hi : b < 255) :
    Fields (fmul a 0x1f800000#32) (b-64) m ∧ fmul a 0x1f800000#32 = scaled b m := by
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  have hb : (b-64)*2^23 + 64*2^23 = b*2^23 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have t : (fmul a 0x1f800000#32).toNat = (b-64)*2^23 + (m-2^23) := mul_down (by rw [code, ← hb]; ring) (by omega) (by omega)
  constructor
  · have g := fields_of (a := fmul a 0x1f800000#32) (by omega) (by omega)
    rwa [show (fmul a 0x1f800000#32).toNat/2^23 = b-64 by omega,
      show 2^23 + (fmul a 0x1f800000#32).toNat%2^23 = m by omega] at g
  · apply BitVec.eq_of_toNat_eq
    unfold scaled codeOf
    rw [t, toNat_small (by omega)]

theorem plain_size {m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) : 0.636 ≤ plain m ∧ plain m ≤ 1.27324 := by
  have M : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have a1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have a2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  obtain ⟨i1, i2⟩ := inv_size
  unfold plain
  rw [le_div_iff₀ M, div_le_iff₀ M]
  constructor <;> linarith

/-- The sum of the digits. -/
theorem sum_near {d : W} {V c : ℕ} (s : Sum d V) (f : Fields d c m) (h : 125 ≤ c) :
    |(V:ℝ)/2^149*2^(c-125) - plain m| ≤ 1/2^64 := by
  have M : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := f.m1; omega)
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast f.m1
  have k := cast_within s.close
  push_cast at k
  rw [← Softsign.real_rv, f.value] at k
  have n := inv_const.near
  have o := inv_const.one
  have n : |1/π - (invPi:ℝ)/2^200| ≤ 1/2^106 := by
    rw [show 1/π - (invPi:ℝ)/2^200 = (1/π*2^200 - invPi)/2^200 by field_simp, abs_div,
      abs_of_pos (show (0:ℝ) < 2^200 by positivity), div_le_iff₀ (by positivity)]
    refine n.trans ?_
    norm_num at o ⊢; linarith
  have t := abs_sub_le ((V:ℝ)/2^149*(m*2^c/2^150)) ((invPi:ℝ)/2^200) (1/π)
  have n : |(invPi:ℝ)/2^200 - 1/π| ≤ 1/2^106 := by rw [abs_sub_comm]; exact n
  have e : (V:ℝ)/2^149*2^(c-125) - plain m = ((V:ℝ)/2^149*(m*2^c/2^150) - 1/π)*(2^25/m) := by
    unfold plain
    rw [show (2:ℝ)^c = 2^(c-125)*2^125 by rw [← pow_add]; congr 1; omega, show (2:ℝ)^150 = 2^125*2^25 by norm_num]
    field_simp
  have w : (2:ℝ)^25/m ≤ 4 := by rw [div_le_iff₀ M]; linarith
  rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^25/m by positivity)]
  calc _ ≤ (49/2^72 + 1/2^106)*(4:ℝ) := by gcongr; exact t.trans (add_le_add k n)
    _ ≤ _ := by norm_num

/-- The tail is close to `1/(π*x)`. -/
theorem tail_near (f : Fields a b m) {k : ℕ} (h : k + 127 ≤ b) (k1 : 1 ≤ k) :
    |below (real a)*2^(b-125) - plain m| ≤ 425/1000/(2^k)^2 := by
  have x0 := f.pos
  have M : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := f.m1; omega)
  obtain ⟨p1, p2⟩ := plain_size f.m1 f.m2
  have x1 : (2:ℝ)^k ≤ real a := f.lower h
  obtain ⟨u, hu⟩ : ∃ u, u = 1/real a := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ 1/2^k := by rw [hu]; gcongr
  have two : (2:ℝ) ≤ 2^k := by calc (2:ℝ) = 2^1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) k1
  have ul : u < 1 := by
    refine u1.trans_lt ?_
    rw [div_lt_one (by positivity)]; linarith
  have s := arctan_series_pos u0.le ul 1
  rw [show ser 1 (u^2) = 1 by unfold ser; simp, mul_one] at s
  have e1 : 1/π*u*2^(b-125) = plain m := by
    unfold plain
    rw [hu, f.value, show (2:ℝ)^b = 2^(b-125)*2^125 by rw [← pow_add]; congr 1; omega,
      show (2:ℝ)^150 = 2^125*2^25 by norm_num]
    field_simp
  have P := pi_pos
  rw [below_inv x0, ← hu, show 1/π*arctan u*2^(b-125) - plain m = 1/π*(arctan u - u)*2^(b-125) by rw [← e1]; ring,
    abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 1/π by positivity), abs_of_pos (show (0:ℝ) < 2^(b-125) by positivity)]
  calc 1/π * |arctan u - u| * 2^(b-125) ≤ 1/π*(u^(2*1+1)/(2*((1:ℕ):ℝ)+1))*2^(b-125) := by gcongr
    _ = 1/π*u*2^(b-125)*(u^2/3) := by push_cast; ring
    _ ≤ 1.27324*((1/2^k)^2/3) := by rw [e1]; gcongr
    _ = 1.27324/3/(2^k)^2 := by field_simp
    _ ≤ _ := by exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The distance of a scaled number from the midpoints is more than `e`. -/
def Away (e j h : ℕ) (v : ℝ) : Prop := ∃ D : ℕ, e < D ∧ 4*D ≤ 2^(200-h) ∧
  ∀ z : ℤ, z % 2 = 1 → (D:ℝ) ≤ |v*2^j*2^200 - z*2^(200-h)|

theorem away_of {e j h d G : ℕ} {v t : ℝ} (small : 4*G ≤ 2^(200-h)) (room : e + d < G)
    (near : |v*2^j*2^200 - t| ≤ (d:ℝ)) (odd : ∀ z : ℤ, z % 2 = 1 → (G:ℝ) ≤ |t - z*2^(200-h)|) : Away e j h v := by
  refine ⟨G-d, by omega, by omega, fun z hz => ?_⟩
  rw [Nat.cast_sub (by omega)]
  have t' := abs_sub_le t (v*2^j*2^200) ((z:ℝ)*2^(200-h))
  have near' : |t - v*2^j*2^200| ≤ (d:ℝ) := by rw [abs_sub_comm]; exact near
  linarith [odd z hz]

theorem flat_away {e j h d D : ℕ} {v : ℝ} (m1 : 2^23 ≤ m) (room : e + d < D + 2^121)
    (near : |v*2^j*2^200 - plain m*2^200| + 2^97 ≤ (d:ℝ)) (p : flatFar D h m = true) : Away e j h v := by
  unfold flatFar at p
  rw [Nat.ble_eq] at p
  have q : 4*Cauchy.gap (flat m) (2^(200-h)) ≤ 2^(200-h) := by unfold Cauchy.gap; omega
  refine away_of (d := d) q (by omega) (t := flat m) ?_ fun z hz => ?_
  · have t := abs_sub_le (v*2^j*2^200) (plain m*2^200) ((flat m : ℕ) : ℝ)
    linarith [plain_near m1]
  · have g := gap_real (P := flat m) (H := 2^(200-h)) (t := flat m) (d := 0) (by simp) z hz
    rwa [Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat] at g

/-- The last rounding, from a value whose error is at most `e`. -/
theorem round_away {e j h : ℕ} {v s : ℝ} {w : W} (n : Nearest s w) (near : |s - v| * 2^j*2^200 ≤ (e:ℝ)) (c : Away e j h v)
    (hj : h + j ≤ 150) (low : h + j = 150 ∨ (2:ℝ)^24*2^(200-h) ≤ v*2^j*2^200) (high : v*2^j*2^200 ≤ (2:ℝ)^25*2^(200-h)) :
    Nearest v w := by
  obtain ⟨D, room, small, odd⟩ := c
  exact round_near (t := v*2^j) n rfl hj near room small low high odd

theorem flat_run_away {u : Flat} {e j d : ℕ} {v : ℝ} (ok : u.ok = true)
    (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) (ul : u.lo ≤ m) (uh : m < u.hi) (hl : m ∉ u.skip)
    (room : e + d < u.margin) (near : |v*2^j*2^200 - plain m*2^200| ≤ (d:ℝ)) : Away e j u.h v :=
  away_of (flat_facts ok).2.2.2.2.2.1 room near (flat_margin ok clear ul uh hl)

theorem flat_low {u : Flat} (ok : u.ok = true) (h : u.above = true) (lo : u.lo ≤ m) (hi : m < u.hi) {t : ℝ}
    (near : |t - plain m*2^200| ≤ 2^144) : (2:ℝ)^24*2^(200-u.h) ≤ t := by
  obtain ⟨-, k2, k3, -, -, -, -, -⟩ := flat_facts ok
  unfold Flat.above at h
  rw [Nat.ble_eq] at h
  have h : (2:ℝ)^24*2^(200-u.h) + 2^160 ≤ flat (u.hi-1) := by exact_mod_cast h
  have a := mul_le_mul_of_nonneg_right (plain_anti (show 0 < m by omega) (show m ≤ u.hi-1 by omega))
    (show (0:ℝ) ≤ 2^200 by positivity)
  have b := abs_le.mp (plain_near (m := u.hi-1) (by omega))
  have c := abs_le.mp near
  have s : (2:ℝ)^97 + 2^144 ≤ 2^160 := by norm_num
  linarith [b.1, c.1]

theorem flat_high {u : Flat} (ok : u.ok = true) (h : u.below = true) (lo : u.lo ≤ m) {t : ℝ}
    (near : |t - plain m*2^200| ≤ 2^144) : t ≤ (2:ℝ)^25*2^(200-u.h) := by
  obtain ⟨-, k2, k3, -, -, -, -, -⟩ := flat_facts ok
  unfold Flat.below at h
  rw [Nat.ble_eq] at h
  have h : (flat u.lo : ℝ) + 2^160 ≤ 2^25*2^(200-u.h) := by exact_mod_cast h
  have a := mul_le_mul_of_nonneg_right (plain_anti (show 0 < u.lo by omega) lo) (show (0:ℝ) ≤ 2^200 by positivity)
  have b := abs_le.mp (plain_near (m := u.lo) (by omega))
  have c := abs_le.mp near
  have s : (2:ℝ)^97 + 2^144 ≤ 2^160 := by norm_num
  linarith [b.2, c.2]

/-- The tail in the units of the sweeps. -/
theorem tail_scaled (f : Fields a b m) (lo : 155 ≤ b) :
    |below (real a)*2^(b-125)*2^200 - plain m*2^200| ≤ 7/8*2^143 := by
  rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity)]
  calc _ ≤ 425/1000/(2^28)^2*(2:ℝ)^200 := by gcongr; exact tail_near f (by omega) (by norm_num)
    _ ≤ _ := by norm_num

/-- The sum of a scaled divisor is the tail, up to `e` units. -/
theorem quot_scaled (f : Fields a b m) (lo : 155 ≤ b) {d : W} {V s : ℕ} (hs : s + 125 ≤ b) (h : Sum d V) (g : Fields d (b-s) m) :
    |(V:ℝ)/2^149/2^s - below (real a)| * 2^(b-125)*2^200 ≤ ((2^144 : ℕ) : ℝ) := by
  have a1 := sum_near h g (by omega)
  have a2 := tail_near f (k := 28) (by omega) (by norm_num)
  have e : (V:ℝ)/2^149/2^s*2^(b-125) = (V:ℝ)/2^149*2^(b-s-125) := by
    rw [show (2:ℝ)^(b-125) = 2^(b-s-125)*2^s by rw [← pow_add]; congr 1; omega]; field_simp
  have J : (0:ℝ) < 2^(b-125) := by positivity
  rw [← abs_of_pos J, ← abs_mul, sub_mul, e]
  have t := abs_sub_le ((V:ℝ)/2^149*2^(b-s-125)) (plain m) (below (real a)*2^(b-125))
  rw [abs_sub_comm (plain m)] at t
  calc _ ≤ (1/2^64 + 425/1000/(2^28)^2)*(2:ℝ)^200 := by gcongr; exact t.trans (add_le_add a1 a2)
    _ ≤ _ := by push_cast; norm_num

/-- The three digits exist. -/
theorem sum_of {d : W} {c : ℕ} (g : Fields d c m) (lo : 126 ≤ c) (hi : c < 195) : ∃ V, Sum d V := by
  have p : (2:ℝ)^126 ≤ 2^c := pow_le_pow_right₀ (by norm_num) lo
  have h1 := g.bounds.1
  have h2 := g.upper (k := 68) (by omega)
  refine thirds_sum g.fin ((Rat.cast_le (K := ℝ)).mp ?_) ((Rat.cast_le (K := ℝ)).mp ?_)
  · rw [← Softsign.real_rv]; push_cast; norm_num at p h1 ⊢; linarith
  · rw [← Softsign.real_rv]; push_cast; exact h2.le

theorem left_quot (h : 155*2^23 ≤ a.toNat) (h' : a.toNat < 190*2^23) : left a = quot a := by
  unfold left
  rw [ule_t (a := 0x4d800000#32) (b := a) (show 0x4d800000 ≤ a.toNat by omega), ule_f (a := 0x7d000000#32) (b := a) (show a.toNat < 0x7d000000 by omega),
    ule_f (a := 0x5f000000#32) (b := a) (show a.toNat < 0x5f000000 by omega)]; rfl
theorem left_down (h : 190*2^23 ≤ a.toNat) (h' : a.toNat < 250*2^23) : left a = quotDown a := by
  unfold left
  rw [ule_t (a := 0x4d800000#32) (b := a) (show 0x4d800000 ≤ a.toNat by omega), ule_f (a := 0x7d000000#32) (b := a) (show a.toNat < 0x7d000000 by omega),
    ule_t (a := 0x5f000000#32) (b := a) (show 0x5f000000 ≤ a.toNat by omega)]; rfl
theorem left_last (h : 250*2^23 ≤ a.toNat) : left a = quotLast a := by
  unfold left
  rw [ule_t (a := 0x4d800000#32) (b := a) (show 0x4d800000 ≤ a.toNat by omega), ule_t (a := 0x7d000000#32) (b := a) (show 0x7d000000 ≤ a.toNat by omega)]; rfl

/-- The size of the sum of the digits. -/
theorem sum_size {d : W} {V c : ℕ} (s : Sum d V) (g : Fields d c m) (h : 125 ≤ c) :
    (2:ℝ)^148 ≤ V*2^(c-125) ∧ (V:ℝ)*2^(c-125) ≤ 2^150 := by
  have n := abs_le.mp (sum_near s g h)
  obtain ⟨p1, p2⟩ := plain_size g.m1 g.m2
  rw [show (V:ℝ)/2^149*2^(c-125) = V*2^(c-125)/2^149 by ring] at n
  generalize (V:ℝ)*2^(c-125) = T at *
  constructor
  · have : 1/2 ≤ T/2^149 := by norm_num at n p1 ⊢; linarith [n.1]
    rw [le_div_iff₀ (by positivity)] at this
    norm_num at this ⊢; linarith
  · have : T/2^149 ≤ 2 := by norm_num at n p2 ⊢; linarith [n.2]
    rw [div_le_iff₀ (by positivity)] at this
    norm_num at this ⊢; linarith

/-- **`2^28 ≤ x < 2^123`.** -/
theorem quot_nearest (f : Fields a b m) (lo : 155 ≤ b) (hi : b < 250) : Nearest (below (real a)) (left a) := by
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  have close := tail_scaled f lo
  have close' : |below (real a)*2^(b-125)*2^200 - plain m*2^200| ≤ 2^144 := close.trans (by norm_num)
  have computed : ∃ s, Nearest s (left a) ∧ |s - below (real a)| * 2^(b-125)*2^200 ≤ ((2^144 : ℕ) : ℝ) := by
    rcases Nat.lt_or_ge b 190 with c | c
    · obtain ⟨V, h⟩ := sum_of f (by omega) (by omega)
      rw [left_quot (by omega) (by omega)]
      exact ⟨_, nearest_down (s := 0) (by rw [pow_zero]; exact h.quot.1), quot_scaled f lo (s := 0) (by omega) h f⟩
    · obtain ⟨g, -⟩ := scaled_word f lo (by omega)
      obtain ⟨V, h⟩ := sum_of g (by omega) (by omega)
      rw [left_down (by omega) (by omega)]
      obtain ⟨v1, v2⟩ := sum_size h g (by omega)
      have w1 : 2^88 ≤ V := by
        have p : (2:ℝ)^(b-64-125) ≤ 2^60 := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (2:ℝ)^88*2^60 ≤ V*2^60 := by
          calc (2:ℝ)^88*2^60 = 2^148 := by norm_num
            _ ≤ _ := v1.trans (by gcongr)
        exact_mod_cast le_of_mul_le_mul_right this (by positivity)
      have w2 : V ≤ 2^150 := by
        have p : (1:ℝ) ≤ 2^(b-64-125) := one_le_pow₀ (by norm_num)
        have : (V:ℝ) ≤ 2^150 := (le_mul_of_one_le_right (Nat.cast_nonneg V) p).trans v2
        exact_mod_cast this
      exact ⟨_, nearest_down (h.down w1 w2), quot_scaled f lo (s := 64) (by omega) h g⟩
  obtain ⟨s, n, near⟩ := computed
  obtain ⟨u, hu, ul, uh⟩ := flat_of c1 c2
  have ok := List.all_eq_true.mp flats_ok u hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨ok, ab⟩, be⟩, room⟩ := ok
  obtain ⟨-, -, -, -, -, k6, -, k8⟩ := flat_facts ok
  refine round_away (h := u.h) n near ?_ (by omega) (.inr (flat_low ok ab ul uh close')) (flat_high ok be ul close')
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp flat_points u hu) m hl
    rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or] at p
    refine flat_away (d := 2^143) c1 ?_ ?_ p
    · unfold errFlat; norm_num
    · push_cast; norm_num at close ⊢; linarith
  · refine flat_run_away ok (flats_mem clearFlat hu) ul uh hl (d := 2^143) ?_ ?_
    · unfold errPair at room; omega
    · push_cast; exact close.trans (by norm_num)

/-! ### The last binades -/

theorem relative {A V : ℕ} {k : ℕ} (h1 : 2^49*A ≤ 2^49*V + k*V) (h2 : 2^49*V ≤ 2^49*A + k*V) (j : ℕ) :
    |(A:ℝ)/2^149*2^j - (V:ℝ)/2^149*2^j| ≤ (k:ℝ)/2^49*((V:ℝ)/2^149*2^j) := by
  have h1 : (2:ℝ)^49*A ≤ 2^49*V + k*V := by exact_mod_cast h1
  have h2 : (2:ℝ)^49*V ≤ 2^49*A + k*V := by exact_mod_cast h2
  have J : (0:ℝ) < 2^j/2^149 := by positivity
  rw [show (A:ℝ)/2^149*2^j - V/2^149*2^j = (A - V)*(2^j/2^149) by ring,
    show (k:ℝ)/2^49*(V/2^149*2^j) = k/2^49*V*(2^j/2^149) by ring, abs_mul, abs_of_pos J]
  gcongr
  rw [show (k:ℝ)/2^49*V = k*V/2^49 by ring, le_div_iff₀ (by positivity), ← abs_of_pos (show (0:ℝ) < 2^49 by positivity),
    ← abs_mul, abs_le]
  constructor <;> linarith

/-- The first word of the pair is the rounded sum. -/
theorem normal_all (f : Fields a b m) (lo : 250 ≤ b) (hi : b < 255) {V : ℕ} (h : Sum (fmul a 0x1f800000#32) V)
    (small : V ≤ 2^123) : Normal (fmul a 0x1f800000#32) := by
  obtain ⟨g, e⟩ := scaled_word f (by omega) hi
  have c1 := f.m1
  have c2 := f.m2
  obtain ⟨u, hu, ul, uh⟩ := flat_of c1 c2
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp normal_points b
      (List.mem_range'_1.mpr (by omega))) u hu) m hl
    rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or] at p
    simp only [normalOk, lastPairF_eq, addF_eq, Nat.beq_eq] at p
    rw [e]
    exact BitVec.eq_of_toNat_eq p
  · have ok := List.all_eq_true.mp flats_ok u hu
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨⟨ok, ab⟩, be⟩, room⟩ := ok
    obtain ⟨-, -, -, -, -, -, -, k8⟩ := flat_facts ok
    obtain ⟨V1, V2, -, -, -, w1, w2, r1, r2, r3, r4⟩ := h.pair small
    have n := abs_le.mp (sum_near h g (by omega))
    obtain ⟨p1, p2⟩ := plain_size c1 c2
    obtain ⟨j, hj⟩ : ∃ j, j = b-64-125 := ⟨_, rfl⟩
    rw [← hj] at n
    have J : (0:ℝ) < 2^j := by positivity
    have pv : plain m/2^j*2^j = plain m := div_mul_cancel₀ _ J.ne'
    have away : Away errPair j u.h (plain m/2^j) :=
      flat_run_away ok (flats_mem clearFlat hu) ul uh hl (d := 2^143) (by unfold errPair at room ⊢; omega) (by rw [pv]; simp)
    have same : |plain m/2^j*2^j*2^200 - plain m*2^200| ≤ 2^144 := by rw [pv]; simp
    -- Both words are roundings of the same number.
    have near {A k : ℕ} (hk : k ≤ 42) (h1 : 2^49*A ≤ 2^49*V + k*V) (h2 : 2^49*V ≤ 2^49*A + k*V) {w : W}
        (hw : w.toNat = round F 1 A) : Nearest (plain m/2^j) w := by
      have N := nearest_down (s := 0) (by rw [pow_zero]; exact hw)
      refine round_away N ?_ away (by omega) (.inr (flat_low ok ab ul uh same)) (flat_high ok be ul same)
      have r := relative h1 h2 j
      have K : (k:ℝ) ≤ 42 := by exact_mod_cast hk
      rw [pow_zero, div_one, show ∀ t : ℝ, |t| * 2^j = |t*2^j| from fun t => by rw [abs_mul, abs_of_pos J], sub_mul, pv]
      have T := abs_sub_le ((A:ℝ)/2^149*2^j) ((V:ℝ)/2^149*2^j) (plain m)
      have T1 := abs_le.mpr n
      have V0 : (0:ℝ) ≤ V/2^149*2^j := by positivity
      have R : (k:ℝ)/2^49*(V/2^149*2^j) ≤ 42/2^49*(1.27324 + 1/2^64) := by gcongr; linarith [n.2]
      unfold errPair
      calc _ ≤ (42/2^49*(1.27324 + 1/2^64) + 1/2^64)*(2:ℝ)^200 := by gcongr; linarith
        _ ≤ _ := by push_cast; norm_num
    have a1 := near le_rfl r1 r2 w1
    have a2 := near (show 3 ≤ 42 by norm_num) r3 r4 w2
    exact a2.unique a1

/-- **`2^123 ≤ x`**, except for the table. -/
theorem last_nearest (f : Fields a b m) (lo : 250 ≤ b) (hi : b < 255) (tab : 2^31 + a.toNat ∉ table.map Prod.fst) :
    Nearest (below (real a)) (left a) := by
  have code := f.code
  have c1 := f.m1
  have c2 := f.m2
  obtain ⟨g, scaledEq⟩ := scaled_word f (by omega) hi
  obtain ⟨V, h⟩ := sum_of g (by omega) (by omega)
  obtain ⟨v1, v2⟩ := sum_size h g (by omega)
  have w1 : 2^80 ≤ V := by
    have p : (2:ℝ)^(b-64-125) ≤ 2^68 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2:ℝ)^80*2^68 ≤ V*2^68 := by
      calc (2:ℝ)^80*2^68 = 2^148 := by norm_num
        _ ≤ _ := v1.trans (by gcongr)
    exact_mod_cast le_of_mul_le_mul_right this (by positivity)
  have w2 : V ≤ 2^100 := by
    have p : (2:ℝ)^61 ≤ 2^(b-64-125) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (V:ℝ)*2^61 ≤ 2^89*2^61 := by
      calc (V:ℝ)*2^61 ≤ V*2^(b-64-125) := by gcongr
        _ ≤ 2^150 := v2
        _ = _ := by norm_num
    have : (V:ℝ) ≤ 2^89 := le_of_mul_le_mul_right this (by positivity)
    have : V ≤ 2^89 := by exact_mod_cast this
    omega
  have norm := normal_all f lo hi h (by omega)
  obtain ⟨V1, V2, f1, f2, sum, o1, -, r1, r2, r3, r4⟩ := h.pair (by omega)
  have size := round_between (T := V1) (b := 50*2^23) (c := 252*2^23)
    (Nat.le_trans (show _ ≤ 2^79 by decide +kernel) (by omega)) (Nat.le_trans (show V1 ≤ 2^101 by omega) (by decide +kernel))
    (by decide)
  rw [left_last (by omega)]
  have N := nearest_down (last_code norm f1 f2 sum (by rw [o1]; omega) (by rw [o1]; omega))
  -- The error of the pair.
  obtain ⟨p1, p2⟩ := plain_size c1 c2
  have J : (0:ℝ) < 2^(b-125) := by positivity
  have e : (V2:ℝ)/2^149/2^64*2^(b-125) = (V2:ℝ)/2^149*2^(b-64-125) := by
    rw [show (2:ℝ)^(b-125) = 2^(b-64-125)*2^64 by rw [← pow_add]; congr 1; omega]; field_simp
  have tn := tail_near f (k := 123) (by omega) (by norm_num)
  have near : |(V2:ℝ)/2^149/2^64 - below (real a)| * 2^(b-125)*2^200 ≤ (errLast:ℝ) := by
    have n := sum_near h g (by omega)
    have r := relative r3 r4 (b-64-125)
    have t1 := abs_sub_le ((V2:ℝ)/2^149*2^(b-64-125)) ((V:ℝ)/2^149*2^(b-64-125)) (below (real a)*2^(b-125))
    have t2 := abs_sub_le ((V:ℝ)/2^149*2^(b-64-125)) (plain m) (below (real a)*2^(b-125))
    rw [abs_sub_comm (plain m)] at t2
    have R : ((3:ℕ):ℝ)/2^49*(V/2^149*2^(b-64-125)) ≤ 3/2^49*(1.27324 + 1/2^64) := by
      push_cast; gcongr; linarith [(abs_le.mp n).2]
    rw [← abs_of_pos J, ← abs_mul, sub_mul, e]
    unfold errLast
    calc _ ≤ (3/2^49*(1.27324 + 1/2^64) + (1/2^64 + 425/1000/(2^123)^2))*(2:ℝ)^200 := by gcongr; linarith
      _ ≤ _ := by push_cast; norm_num
  have close : |below (real a)*2^(b-125)*2^200 - plain m*2^200| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity)]
    calc _ ≤ 425/1000/(2^123)^2*(2:ℝ)^200 := by gcongr
      _ ≤ _ := by norm_num
  have close' : |below (real a)*2^(b-125)*2^200 - plain m*2^200| ≤ 2^144 := close.trans (by norm_num)
  obtain ⟨u, hu, ul, uh⟩ := last_of lo hi c1 c2
  have ok := List.all_eq_true.mp (List.all_eq_true.mp lasts_ok b (List.mem_range'_1.mpr (by omega))) u hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq,
    Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨ok, be⟩, room⟩, fine⟩, ab⟩ := ok
  have low : u.h + (b-125) = 150 ∨ (2:ℝ)^24*2^(200-u.h) ≤ below (real a)*2^(b-125)*2^200 :=
    ab.imp id fun ab => flat_low ok ab ul uh close'
  have high := flat_high ok be ul close'
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp last_points b
      (List.mem_range'_1.mpr (by omega))) u hu) m hl
    rw [Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.or_eq_true,
      inTable, show 2^31 + codeOf b m = 2^31 + a.toNat by unfold codeOf; omega] at p
    rcases p with (p | p) | p
    · refine round_away N near (flat_away (d := 2^98) c1 ?_ ?_ p) fine low high
      · unfold errLast; norm_num
      · push_cast
        calc _ ≤ (1:ℝ) + 2^97 := by gcongr
          _ ≤ _ := by norm_num
    · exact absurd (List.contains_iff_mem.mp p) tab
    · -- Both numbers lie between the same midpoints.
      simp only [lastOk, Sweep.forceNat_eq, lastPairF_eq, Bool.and_eq_true] at p
      rw [← scaledEq, sum, Int.toNat_natCast] at p
      obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := p
      have p4 := Nat.beq_eq.mp p4
      obtain ⟨T, hT⟩ : ∃ T, T = Nat.mul V2 (2^(b-138)) := ⟨_, rfl⟩
      rw [← hT] at p3
      generalize Nat.div (Nat.add (flat m) (2^(200-u.h))) (Nat.mul 2 (2^(200-u.h))) = z at *
      have pn := abs_le.mp (plain_near c1)
      have cl := abs_le.mp close
      generalize flat m = P at *
      unfold AsIf.AtOver.cell at p1 p2 p3
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at p1 p2 p3
      have G : (0:ℝ) < 2^(200-u.h) := by positivity
      have up {A B : ℕ} (h : A < B) : (A:ℝ) < B := by exact_mod_cast h
      have le {A B : ℕ} (h : A ≤ B) : (A:ℝ) ≤ B := by exact_mod_cast h
      have H : (2:ℝ)^200 = 2^u.h*2^(200-u.h) := by
        rw [← pow_add]; congr 1; have := (flat_facts ok).2.2.2.2.2.2.2; omega
      have es : (V2:ℝ)/2^149/2^64*2^(u.h+(b-125))*2^(200-u.h) = T := by
        rw [hT, Nat.mul_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have : (2:ℝ)^(u.h+(b-125))*2^(200-u.h) = 2^(b-138)*(2^149*2^64) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; have := (flat_facts ok).2.2.2.2.2.2.2; omega
        rw [mul_assoc, this]; field_simp
      have ey : below (real a)*2^(u.h+(b-125))*2^(200-u.h) = below (real a)*2^(b-125)*2^200 := by
        rw [H, pow_add]; ring
      generalize below (real a)*2^(b-125)*2^200 = t at *
      have low97 : (2:ℝ)^97 + 1 ≤ 2^101 := by norm_num
      have Pt : ((P - 2^101 : ℕ) : ℝ) ≤ t := by
        rcases Nat.le_total P (2^101) with c | c
        · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero, ← ey]
          have := (below_pos f.pos).le; positivity
        · rw [Nat.cast_sub c, Nat.cast_pow, Nat.cast_ofNat]; linarith [cl.1, pn.2]
      have a1 := up p1.1.1; have a2 := up p2.1.2; have a3 := le p2.2
      have b1 := up p3.1.1; have b2 := up p3.1.2; have b3 := le p3.2
      push_cast at a1 a2 a3 b1 b2 b3 Pt
      have back {A B : ℝ} (h : A*2^(200-u.h) < B*2^(200-u.h)) : A < B := lt_of_mul_lt_mul_right h G.le
      have back' {A B : ℝ} (h : A*2^(200-u.h) ≤ B*2^(200-u.h)) : A ≤ B := le_of_mul_le_mul_right h G
      refine nearest_same (z := z) (h := u.h+(b-125)) N fine (.inl p4) (back' ?_) (back' ?_) (back ?_) (back ?_) (back ?_) (back ?_)
      · rw [es]; linarith [b3]
      · rw [ey]; linarith [cl.2, pn.1]
      · rw [es]; push_cast; linarith
      · rw [es]; push_cast; linarith
      · rw [ey]; push_cast; linarith
      · rw [ey]; push_cast; linarith [cl.2, pn.1]
  · refine round_away N near (flat_run_away ok (lasts_clear u hu) ul uh hl (d := 2^143) ?_ ?_) fine low high
    · unfold errLast at room ⊢; omega
    · push_cast; exact close.trans (by norm_num)

/-! ### All inputs -/

/-- An entry of the table. -/
theorem table_nearest {l : List W} (hl : l ∈ ASIF_HARD_CAUCHY_CDF) : Nearest (cdf (at1 l 0#32)) (at1 l 1#32) := by
  have t := List.all_eq_true.mp table_ok _ (List.mem_map_of_mem hl)
  dsimp only at t
  generalize at1 l 0#32 = x at *
  have M := mag_toNat x
  have lt := x.isLt
  unfold entryOk at t
  rcases Nat.lt_or_ge (x.toNat%2^31) (155*2^23) with c | c
  · rw [Nat.blt_eq.mpr c, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at t
    exact AsIfReal.AtOver.nearest_inside t.1.1 (exactAt_near (by omega) c)
  · rw [show Nat.blt (x.toNat%2^31) (155*2^23) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at t
    obtain ⟨⟨⟨t, neg⟩, lo⟩, hi⟩ := t
    have f := fields_of (a := mag x) (by omega) (by omega)
    rw [show 2^23 + x.toNat%2^23 = 2^23 + (mag x).toNat%2^23 by omega,
      show x.toNat%2^31/2^23 = (mag x).toNat/2^23 by omega] at t
    rw [cdf_neg neg]
    refine AsIfReal.AtOver.nearest_inside t ?_
    have a1 := tail_near f (k := 123) (by omega) (by norm_num)
    have a2 := plain_near f.m1
    generalize below (real (mag x))*2^((mag x).toNat/2^23-125) = v at *
    have t' := abs_sub_le (v*2^200) (plain (2^23 + (mag x).toNat%2^23)*2^200) ((flat (2^23 + (mag x).toNat%2^23) : ℕ) : ℝ)
    refine t'.trans ((add_le_add ?_ a2).trans (show (1:ℝ) + 2^97 ≤ 2^100 by norm_num))
    rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity)]
    calc _ ≤ 425/1000/(2^123)^2*(2:ℝ)^200 := by gcongr
      _ ≤ _ := by norm_num

theorem main_nearest {x : W} (lo : 0x32000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (side : x.toNat < 0x4c000000 ∨ 2^31 ≤ x.toNat) : Nearest (cdf x) (as_if_cauchy_cdff_cr x) := by
  have M := mag_toNat x
  have lt := x.isLt
  rcases eq_next lo hi side with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · rw [r, e]; exact table_nearest hl
  rw [r]
  have f := fields_of (a := mag x) (by omega) (by omega)
  have tab : x.toNat ∉ table.map Prod.fst := by
    intro c
    unfold table at c
    rw [List.map_map] at c
    obtain ⟨l, hl, e⟩ := List.mem_map.mp c
    exact n (List.mem_map.mpr ⟨l, hl, BitVec.eq_of_toNat_eq e⟩)
  rcases side with s | s
  · rw [mag_pos (by omega)] at f
    exact upper_run f (by omega) (by omega) tab
  · rcases Nat.lt_or_ge ((mag x).toNat/2^23) 155 with c | c
    · exact lower_run s f (by omega) c tab
    · rw [next_neg s f, decide_eq_false (by omega), Bool.cond_false, cdf_neg s]
      rcases Nat.lt_or_ge ((mag x).toNat/2^23) 250 with d | d
      · exact quot_nearest f c d
      · exact last_nearest f d (by omega) (by rwa [show 2^31 + (mag x).toNat = x.toNat by omega])

/-- Small inputs give `1/2`. -/
theorem tiny_nearest {x : ℝ} (h : |x| ≤ 1/2^27) : Nearest (1/2 + 1/π*arctan x) 0x3f000000#32 := by
  have c : cut ((0x3f000000#32 : W).toNat - 1) = 1/2 - 1/2^26 ∧ cut (0x3f000000#32 : W).toNat = 1/2 + 1/2^25 := by
    unfold cut
    rw [show mid ((0x3f000000#32 : W).toNat - 1) = (2^25-1)*2^124 by decide +kernel,
      show mid (0x3f000000#32 : W).toNat = (2^24+1)*2^125 by decide +kernel]
    push_cast
    constructor <;> norm_num
  have a : |arctan x| ≤ 1/2^27 := by
    refine le_trans ?_ h
    rcases le_total 0 x with s | s
    · rw [abs_of_nonneg s, abs_of_nonneg (arctan_nonneg.mpr s)]; exact arctan_le s
    · have := arctan_le (x := -x) (by linarith)
      rw [arctan_neg] at this
      rw [abs_of_nonpos s, abs_of_nonpos ((arctan_mono s).trans_eq arctan_zero)]; exact this
  have b : |1/π*arctan x| ≤ 0.31831*(1/2^27) := by
    rw [abs_mul, abs_of_pos (show 0 < 1/π by have := pi_pos; positivity)]
    have := inv_size.2
    gcongr
  have b := abs_le.mp b
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c.1]; norm_num at b ⊢; linarith [b.1]
  · rw [c.2]; norm_num at b ⊢; linarith [b.2]

/-- Large positive inputs give 1. -/
theorem large_nearest {x : ℝ} (h : 2^25 ≤ x) : Nearest (1/2 + 1/π*arctan x) 0x3f800000#32 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h
  have b := below_inv x0
  unfold below at b
  have u : 1/x ≤ 1/2^25 := by gcongr
  have a := arctan_le (show 0 ≤ 1/x by positivity)
  have k : 1/π*arctan (1/x) ≤ 0.31831*(1/2^25) := by
    have := inv_size.2
    have := pi_pos
    gcongr
    exact a.trans u
  have t := turn_size x0
  refine nearest_unit ?_ (by linarith)
  linarith

end AsIfReal.CauchyCdf

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The distribution function of the standard Cauchy distribution, from its density. -/
theorem cauchy_cdf_integral (x : ℝ) : ∫ t in Set.Iic x, 1/(π*(1+t^2)) = 1/2 + arctan x/π := by
  have e : (fun t : ℝ => 1/(π*(1+t^2))) = fun t => 1/π*(1+t^2)⁻¹ := by funext t; rw [one_div, mul_inv, one_div]
  have p := pi_ne_zero
  rw [e, MeasureTheory.integral_const_mul, integral_Iic_inv_one_add_sq]
  field_simp
  ring

/-- **Every finite input.** The result is the correctly rounded `1/2 + arctan(x)/π`. -/
theorem cauchy_cdff_correct {x : BitVec 32} (fx : finite x) :
    Nearest (1/2 + arctan (real x)/π) (as_if_cauchy_cdff_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  rw [show arctan (real x)/π = 1/π*arctan (real x) by ring]
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x32000000 with s | s
  · rw [AsIf.CauchyCdf.eq_tiny s]
    refine CauchyCdf.tiny_nearest ?_
    have v := value_le.mpr (show x.toNat % 2^31 ≤ 0x32000000 by omega)
    rw [show value F.n 0x32000000 = 2^122 by decide +kernel] at v
    have v : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^122 := by exact_mod_cast v
    have e : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
      unfold real
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), ← (val_code x).1, Nat.cast_natAbs, Int.cast_abs]
    rw [e]
    calc _ ≤ (2:ℝ)^122/2^149 := by gcongr
      _ = _ := by norm_num
  by_cases side : x.toNat < 0x4c000000 ∨ 2^31 ≤ x.toNat
  · exact CauchyCdf.main_nearest s f side
  · rw [AsIf.CauchyCdf.eq_large (by omega) (by omega) (by omega)]
    refine CauchyCdf.large_nearest ?_
    have g := AtOver.fields_of (a := x) (by omega) (by omega)
    exact g.lower (k := 25) (by omega)

/-- **The other inputs.** The limits at the infinities are 1 and 0, and a NaN gives the default NaN. -/
theorem cauchy_cdff_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) :
    as_if_cauchy_cdff_cr x = if x.toNat = 0x7f800000 then 0x3f800000#32 else
      if x.toNat = 0xff800000 then 0#32 else 0x7fc00000#32 := by
  have lt := x.isLt
  by_cases e : x.toNat % 2^31 = 0x7f800000
  · rw [AsIf.CauchyCdf.eq_infinity e, AsIf.CauchyCdf.neg_eq]
    rcases Nat.lt_or_ge x.toNat (2^31) with s | s
    · rw [ite_eq_left (by omega), decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_true s]; rfl
  · have h : 0x7f800000 < x.toNat % 2^31 := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), AsIf.CauchyCdf.eq_nan h]
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl

end AsIfReal
