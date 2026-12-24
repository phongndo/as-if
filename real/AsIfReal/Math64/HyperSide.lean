import AsIfReal.Math64.HyperSeries
import AsIfReal.Math64.IrrationalHyper
import AsIfReal.Math64.TrigSide

/-!
**The exact slow path of `expm1`, `sinh`, `cosh`, `tanh` and their inverses** in
`kernels/math64/hyper_side.h`. `asif_m64_hyper_above` tells whether the function of a number
`t = m/2^s` with `0 < t < 1024` is above `z = zm * 2^ze`, for every number of steps that suffices,
and some number of steps suffices: the function takes no dyadic value. No bound on that number is
proved.
-/

namespace AsIfReal.Math64
open AsIf.Math64 Real

set_option maxRecDepth 10000

/-- The function that `kind` stands for: `exp t - 1`, `1 - exp (-t)`, `sinh`, `cosh` or `tanh`. -/
noncomputable def hyper (kind : W) (t : ℝ) : ℝ :=
  if kind = 0#32 then exp t - 1
  else if kind = 1#32 then 1 - exp (-t)
  else if kind = 2#32 then sinh t
  else if kind = 3#32 then cosh t
  else tanh t

theorem hyper_expm1 (t : ℝ) : hyper 0#32 t = exp t - 1 := by simp [hyper]
theorem hyper_rest (t : ℝ) : hyper 1#32 t = 1 - exp (-t) := by simp [hyper]
theorem hyper_sinh (t : ℝ) : hyper 2#32 t = sinh t := by simp [hyper]
theorem hyper_cosh (t : ℝ) : hyper 3#32 t = cosh t := by simp [hyper]
theorem hyper_tanh (t : ℝ) : hyper 4#32 t = tanh t := by simp [hyper]

/-- A shift by `-e` for an exponent `e` that is not positive. -/
theorem dyadic_neg {e : W} (h : e.toInt ≤ 0) (m : ℝ) :
    m/2^(0#32 - e).toNat = m * 2^e.toInt := by
  have l := e.isLt
  have s : e.toInt = -(((0#32 - e).toNat : ℕ) : ℤ) := by
    rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    split_ifs at h ⊢ <;> omega
  rw [s, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem hyper_ne (kind : W) {m : W64} {s : W} (m0 : 0 < m.toNat) (zm : W64) (ze : W) :
    hyper kind (m.toNat/2^s.toNat) ≠ (zm.toNat:ℝ) * 2^ze.toInt := by
  have m1 : (m.toNat : ℤ) ≠ 0 := by omega
  have z : ((zm.toNat : ℤ) : ℝ) = zm.toNat := Int.cast_natCast _
  rw [TrigSide.dyadic_nat, ← z]
  unfold hyper
  split_ifs
  · exact expm1_ne_dyadic _ _ m1
  · intro h
    refine expm1_ne_dyadic (m := -(m.toNat : ℤ)) (e := -(s.toNat : ℤ)) (-(zm.toNat : ℤ)) ze.toInt
      (neg_ne_zero.mpr m1) ?_
    rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_mul]
    linarith
  · exact sinh_ne_dyadic _ _ m1
  · exact cosh_ne_dyadic _ _ m1
  · exact tanh_ne_dyadic _ _ m1

namespace HyperSide
open AsIf.Math64.TrigSide AsIf.Math64.HyperSide TrigSeries HyperSeries TrigSide

/-! The loop -/

/-- If every number of limbs from `start` on tells the sign of a number that is a multiple of `δ`
by `c` or more, then the loop ends with the sign of `δ`. -/
theorem doubling_scaled {f : ℕ → W} {start : ℕ} {δ c : ℝ} (hs : 0 < start) (c0 : 0 < c)
    (nz : δ ≠ 0) (t : ∀ n, start ≤ n → ∃ q, c ≤ q ∧ Tells (f n) (one n * (q * δ))) :
    ∃ enough, ∀ fuel, enough ≤ fuel →
      doubling f fuel start = some (if 0 < δ then 1#32 else 0#32) := by
  have sound : ∀ fuel r, doubling f fuel start = some r → r = if 0 < δ then 1#32 else 0#32 := by
    intro fuel r h
    obtain ⟨n, le, nz, rfl⟩ := doubling_sound h
    have o := one_real n
    obtain ⟨q, hq, t⟩ := t n le
    have q0 := c0.trans_le hq
    rcases t with ⟨e, v⟩ | ⟨e, v⟩ | ⟨e, -⟩
    · have : 0 < δ := by
        by_contra c
        have := mul_nonpos_of_nonneg_of_nonpos o.le
          (mul_nonpos_of_nonneg_of_nonpos q0.le (not_lt.mp c))
        linarith
      rw [e, ite_eq_left this, BitVec.and_self]
    · have : ¬ 0 < δ := by
        intro c
        have := mul_pos o (mul_pos q0 c)
        linarith
      rw [e, ite_eq_right this, show 2#32 &&& 1#32 = 0#32 by decide]
    · exact absurd e nz
  have p : 0 < c * |δ| := mul_pos c0 (abs_pos.mpr nz)
  obtain ⟨m, hm⟩ := exists_nat_gt (2^65/(c * |δ|))
  rw [div_lt_iff₀ p] at hm
  have large : ∀ n, m+start ≤ n → f n ≠ 0#32 := by
    intro n le e
    obtain ⟨q, hq, t⟩ := t n (by omega)
    rcases t with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩
    · exact absurd (e.symm.trans a) (by decide)
    · exact absurd (e.symm.trans a) (by decide)
    · rw [abs_mul, abs_of_pos (one_real n), abs_mul, abs_of_pos (c0.trans_le hq)] at a
      have l : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      have := mul_le_mul_of_nonneg_right (l.trans (one_ge n)) p.le
      have : (one n : ℝ) * (c * |δ|) ≤ one n * (q * |δ|) := by
        have := one_real n
        gcongr
      linarith
  obtain ⟨enough, h⟩ := doubling_ends hs ⟨m+start, large⟩
  refine ⟨enough, fun fuel le => ?_⟩
  obtain ⟨r, e⟩ := h fuel le
  rw [e, ← sound fuel r e]

/-! The parts of the comparison -/

/-- A number `z` in fixed point: near, or both are large. -/
def Level (n l : ℕ) (z : ℝ) : Prop :=
  (0 ≤ z ∧ z ≤ 8 ∧ |(l:ℝ) - one n * z| ≤ 1) ∨ (8 ≤ z ∧ 7 * (one n : ℝ) ≤ l)

theorem level_near {n zm k : ℕ} {ze : ℤ} (hn : 2 ≤ n) (hz : 2^63 ≤ zm) :
    Level n (levelNat n zm ze k) (zm * 2^ze/2^k) := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have z63 : (2:ℝ)^63 ≤ zm := by exact_mod_cast hz
  have z0 : (0:ℝ) ≤ zm * 2^ze/2^k := by positivity
  unfold levelNat
  split_ifs with h
  · right
    obtain ⟨-, b⟩ := div_near (zm * one n) (show 0 < 2^2 by norm_num)
    rw [Nat.cast_mul] at b
    push_cast at b
    constructor
    · have e : (2:ℝ)^(k:ℤ) ≤ 2 * 2^ze := by
        rw [← zpow_one_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_natCast] at e
      rw [le_div_iff₀ (by positivity)]
      have p : (0:ℝ) < 2^ze := by positivity
      calc 8 * (2:ℝ)^k ≤ 8 * (2 * 2^ze) := by gcongr
        _ = 16 * 2^ze := by ring
        _ ≤ zm * 2^ze := by gcongr; linarith
    · have : (2:ℝ)^63 * one n ≤ zm * one n := by gcongr
      norm_num at b ⊢
      linarith
  · have e : (zm:ℝ) * 2^ze/2^k = zm/2^(((k:ℤ) - ze).toNat) := by
      have : (((k:ℤ) - ze).toNat : ℤ) = k - ze := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast (2:ℝ) (((k:ℤ) - ze).toNat), this, zpow_sub₀ (by norm_num), zpow_natCast]
      field_simp
    have a := scaled_near n zm (((k:ℤ) - ze).toNat)
    rw [← e] at a
    generalize (zm:ℝ) * 2^ze/2^k = z at *
    generalize zm * one n / 2^(((k:ℤ) - ze).toNat) = l at *
    rcases le_total z 8 with c | c
    · exact .inl ⟨z0, c, a⟩
    · refine .inr ⟨c, ?_⟩
      have := mul_le_mul_of_nonneg_left c o.le
      rw [abs_le] at a
      linarith [a.1]

/-- A shift to the right divides the error and adds at most one unit. -/
theorem shift_near {n a : ℕ} {x e : ℝ} (h : |(a:ℝ) - one n * x| ≤ e) (j : ℕ) :
    |((a/2^j : ℕ) : ℝ) - one n * (x/2^j)| ≤ e + 1 := by
  obtain ⟨p, q⟩ := div_near a (show 0 < 2^j by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at p q
  have w : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have d : |(a:ℝ)/2^j - one n * (x/2^j)| ≤ e := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^j)]
    exact (div_le_self (abs_nonneg _) w).trans h
  rw [abs_le] at d ⊢
  constructor <;> linarith [d.1, d.2]

/-- The comparison of `x` with `z + y`. -/
theorem compare_tells {n a b l : ℕ} {x y z : ℝ} (hn : 2 ≤ n) (hx : x ≤ 3) (y0 : 0 ≤ y)
    (ha : |(a:ℝ) - one n * x| ≤ 2^23) (hb : |(b:ℝ) - one n * y| ≤ 2^23) (hl : Level n l z) :
    Tells (sideNat a (l + b)) (one n * (x - (z + y))) := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  rw [abs_le] at ha hb
  rcases hl with ⟨-, -, hl⟩ | ⟨h8, hl⟩
  · refine sideNat_tells ?_
    rw [abs_le] at hl
    rw [Nat.cast_add, mul_sub, mul_add, abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hl.1, hl.2]
  · have x3 := mul_le_mul_of_nonneg_left hx o.le
    have b0 : (0:ℝ) ≤ b := by positivity
    have lt : (a:ℝ) + 2^64 ≤ l + b := by linarith [ha.2]
    have lt' : a + 2^64 ≤ l + b := by exact_mod_cast lt
    refine .inr (.inl ⟨?_, ?_⟩)
    · rw [sideNat, ite_eq_right (by omega), ite_eq_left lt']
    · have : one n * (x - (z + y)) ≤ one n * (-5) := by gcongr; linarith
      linarith

/-- The comparison of 1 with `z + y + z*y`. -/
theorem compare_product_tells {n b l : ℕ} {y z : ℝ} (hn : 2 ≤ n) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hb : |(b:ℝ) - one n * y| ≤ 2^23) (hl : Level n l z) :
    Tells (sideNat (one n) (l + b + l*b/one n)) (one n * (1 - (z + y + z*y))) := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  rcases hl with ⟨z0, h8, hl⟩ | ⟨h8, hl⟩
  · refine sideNat_tells ?_
    obtain ⟨p, q⟩ := div_near (l*b) (TrigSide.one_pos n)
    have e : ((l*b : ℕ) : ℝ)/one n - one n * (z*y) =
        ((l:ℝ) - one n * z) * (b/one n) + z * (b - one n * y) := by
      push_cast
      field_simp
      ring
    have b2 : (b:ℝ)/one n ≤ 2 := by
      rw [div_le_iff₀ o]
      have := mul_le_mul_of_nonneg_left y1 o.le
      linarith [(abs_le.mp hb).2]
    have d : |((l*b : ℕ) : ℝ)/one n - one n * (z*y)| ≤ 1 * 2 + 8 * 2^23 := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg z0, abs_of_nonneg (by positivity : (0:ℝ) ≤ b/one n)]
      gcongr
    rw [abs_le] at hl hb d
    rw [Nat.cast_add, Nat.cast_add, mul_sub, mul_add, mul_add, abs_le]
    constructor <;> linarith [hb.1, hb.2, hl.1, hl.2, d.1, d.2]
  · have lt : (one n : ℝ) + 2^64 ≤ ((l + b + l*b/one n : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add]
      have b0 : (0:ℝ) ≤ b := by positivity
      have c0 : (0:ℝ) ≤ ((l*b/one n : ℕ) : ℝ) := by positivity
      linarith
    have lt' : one n + 2^64 ≤ l + b + l*b/one n := by exact_mod_cast lt
    refine .inr (.inl ⟨?_, ?_⟩)
    · rw [sideNat, ite_eq_right (by omega), ite_eq_left lt']
    · have zy : 0 ≤ z*y := mul_nonneg (by linarith) y0
      have : one n * (1 - (z + y + z*y)) ≤ one n * (-7) := by gcongr; linarith
      linarith

/-! The five functions -/

/-- The argument is exact in fixed point. -/
theorem arg_exact {kind : W} {n m s : ℕ} (hs : s ≤ 64*(n-1)) :
    (argNat kind n m s : ℝ)/one n = if 3 < kind.toNat then 2 * ((m:ℝ)/2^s) else (m:ℝ)/2^s := by
  have o := one_real n
  have e : ((m * one n / 2^s : ℕ) : ℝ) = (m:ℝ)/2^s * one n := by
    have : one n = 2^s * 2^(64*(n-1) - s) := by
      rw [one, ← pow_add]; congr 1; omega
    rw [this, show m * (2^s * 2^(64*(n-1) - s)) = 2^s * (m * 2^(64*(n-1) - s)) by ring,
      Nat.mul_div_cancel_left _ (by positivity)]
    push_cast
    field_simp
  unfold argNat
  split_ifs
  · rw [Nat.cast_mul, e]; push_cast; field_simp
  · rw [e]; field_simp

theorem exp_split {T ρ : ℝ} {k : ℕ} (h : ρ = T - k * log 2) :
    exp T = 2^k * exp ρ ∧ exp (-T) = exp (-ρ)/2^k := by
  have e : exp (k * log 2) = 2^k := by
    rw [exp_natCast_mul, exp_log (by norm_num)]
  constructor
  · rw [← e, ← exp_add]; congr 1; linarith
  · rw [← e, ← exp_sub]; congr 1; linarith

theorem tanh_eq_exp (t : ℝ) : (1 + exp (-(2*t))) * tanh t = 1 - exp (-(2*t)) := by
  have c := (cosh_pos t).ne'
  have e : exp (-(2*t)) * exp t = exp (-t) := by rw [← exp_add]; congr 1; ring
  rw [tanh_eq_sinh_div_cosh, mul_div_assoc', div_eq_iff c, cosh_eq, sinh_eq]
  linear_combination e

theorem hyper_tells (kind : W) {n N : ℕ} (hN : 2955 ≤ N) {m : W64} {s : W} {zm : W64} {ze : W}
    (hn : 2 ≤ n) (hs : s.toNat ≤ 64*(n-1)) (lt : (m.toNat:ℝ)/2^s.toNat < 1024)
    (hz : 2^63 ≤ zm.toNat) :
    ∃ q : ℝ, 1/2^N ≤ q ∧ Tells (asif_m64_hyper_side kind m s zm ze n)
      (one n * (q * (hyper kind (m.toNat/2^s.toNat) - zm.toNat * 2^ze.toInt))) := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have ex := arg_exact (kind := kind) (m := m.toNat) hs
  have t0 : (0:ℝ) ≤ m.toNat/2^s.toNat := by positivity
  have fit : argNat kind n m.toNat s.toNat < 2048 * one n := by
    have : (argNat kind n m.toNat s.toNat : ℝ)/one n < 2048 := by
      rw [ex]; split_ifs <;> linarith
    rw [div_lt_iff₀ o] at this
    exact_mod_cast this
  have F := fits hn fit
  rw [hyper_side_spec kind m s zm ze (by omega) F]
  obtain ⟨-, ρ0, ρ1, lo, hi⟩ := split_near hn fit
  have rest := F.rest
  have hk := splitNat_lt fit
  dsimp only
  generalize argNat kind n m.toNat s.toNat = x at *
  generalize x - twoNat n * splitNat n x = r at *
  generalize splitNat n x = k at *
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (x:ℝ)/one n - k * log 2 := ⟨_, rfl⟩
  rw [← hρ] at ρ0 ρ1 lo hi
  obtain ⟨up, down⟩ := exp_split hρ
  have A := expNat_near (minus := false) hn rest ρ0 ρ1 lo hi
  have B := expNat_near (minus := true) hn rest ρ0 ρ1 lo hi
  rw [sg, Bool.cond_false, one_mul] at A
  rw [sg, Bool.cond_true, neg_one_mul] at B
  have Z (j : ℕ) := level_near (k := j) (ze := ze.toInt) hn hz
  have a3 : exp ρ ≤ 3 := (exp_le_exp.mpr (by linarith : ρ ≤ 1)).trans (by linarith [exp_one_lt_d9])
  have b1 : exp (-ρ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have a0 := exp_pos ρ
  have b0 := exp_pos (-ρ)
  have w0 : (0:ℝ) < 2^k := by positivity
  have w1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have wk : (1:ℝ)/2^N ≤ 1/2^k :=
    one_div_le_one_div_of_le w0 (pow_le_pow_right₀ (by norm_num) (by omega))
  have wk1 : (1:ℝ)/2^N ≤ 1 := wk.trans (by rw [div_le_one w0]; exact w1)
  have odd : (2:ℝ)^(2*k+1) = 2 * 2^k * 2^k := by rw [pow_succ, pow_mul, sq, mul_pow]; ring
  clear fit F lo hi hs lt
  generalize (m.toNat:ℝ)/2^s.toNat = t at *
  generalize (zm.toNat:ℝ) * 2^ze.toInt = z at *
  have small {a : ℕ} {c : ℝ} (h : |(a:ℝ) - one n * c| ≤ 2^21) (j : ℕ) :
      |((a/2^j : ℕ) : ℝ) - one n * (c/2^j)| ≤ 2^23 := (shift_near h j).trans (by norm_num)
  have unit (j : ℕ) : |((one n/2^j : ℕ) : ℝ) - one n * (1/2^j)| ≤ 2^23 :=
    small (a := one n) (by simp) j
  have z1 := Z 0
  rw [pow_zero, div_one] at z1
  unfold hyperNat hyper
  by_cases k0 : kind = 0#32
  · subst k0
    rw [ite_eq_right (by decide)] at ex
    rw [ex] at up
    refine ⟨1/2^k, wk, ?_⟩
    rw [ite_eq_left rfl, ite_eq_left rfl, up]
    have T := compare_tells hn a3 (by positivity) (A.trans (by norm_num)) (unit k) (Z k)
    convert T using 2
    field_simp
    ring
  by_cases k1 : kind = 1#32
  · subst k1
    rw [ite_eq_right (by decide)] at ex
    rw [ex] at down
    refine ⟨1, wk1, ?_⟩
    rw [ite_eq_right k0, ite_eq_left rfl, ite_eq_right k0, ite_eq_left rfl, down]
    have T := compare_tells hn (by norm_num : (1:ℝ) ≤ 3) (by positivity)
      (by simp : |(one n : ℝ) - one n * 1| ≤ 2^23) (small B k) z1
    convert T using 2
    ring
  by_cases k2 : kind = 2#32
  · subst k2
    rw [ite_eq_right (by decide)] at ex
    rw [ex] at up down
    refine ⟨1/2^k, wk, ?_⟩
    rw [ite_eq_right k0, ite_eq_right k1, ite_eq_left rfl, ite_eq_right k0, ite_eq_right k1,
      ite_eq_left rfl, sinh_eq, up, down]
    have A1 := small A 1
    rw [pow_one, pow_one] at A1
    have T := compare_tells hn (by linarith) (by positivity) A1 (small B (2*k+1)) (Z k)
    convert T using 2
    rw [odd]
    field_simp
    ring
  by_cases k3 : kind = 3#32
  · subst k3
    rw [ite_eq_right (by decide)] at ex
    rw [ex] at up down
    refine ⟨1/2^k, wk, ?_⟩
    rw [ite_eq_right k0, ite_eq_right k1, ite_eq_right k2, ite_eq_left rfl, ite_eq_right k0,
      ite_eq_right k1, ite_eq_right k2, ite_eq_left rfl, cosh_eq, up, down]
    have A1 := shift_near A 1
    have B1 := shift_near B (2*k+1)
    rw [pow_one, pow_one] at A1
    have half : exp (-ρ)/2^(2*k+1) ≤ 1 := (div_le_self b0.le (one_le_pow₀ (by norm_num))).trans b1
    have s3 : |((expNat false n r/2 + expNat true n r/2^(2*k+1) : ℕ) : ℝ) -
        one n * (exp ρ/2 + exp (-ρ)/2^(2*k+1))| ≤ 2^23 := by
      rw [abs_le] at A1 B1 ⊢
      rw [Nat.cast_add, mul_add]
      constructor <;> linarith [A1.1, A1.2, B1.1, B1.2]
    have T := compare_tells (b := 0) (y := 0) hn (by linarith) le_rfl s3 (by simp) (Z k)
    rw [Nat.add_zero, add_zero] at T
    convert T using 2
    rw [odd]
    field_simp
    ring
  have k4 : 3 < kind.toNat := by
    have ne (c : W) (hc : kind ≠ c) : kind.toNat ≠ c.toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    have a0 := ne _ k0
    have a1 := ne _ k1
    have a2 := ne _ k2
    have a3 := ne _ k3
    simp only [BitVec.toNat_ofNat] at a0 a1 a2 a3
    omega
  rw [ite_eq_left k4] at ex
  rw [ex] at down
  have E0 := exp_pos (-(2*t))
  refine ⟨1 + exp (-(2*t)), by linarith, ?_⟩
  rw [ite_eq_right k0, ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_right k0,
    ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, mul_sub, tanh_eq_exp]
  have T := compare_product_tells hn E0.le (exp_le_one_iff.mpr (by linarith))
    (by rw [down]; exact small B k) z1
  convert T using 2
  ring

end HyperSide

/-- **`asif_m64_hyper_above` ends, with the true side of `z`**, for every `t = m/2^s` with
`0 < t < 1024` and every `z = zm * 2^ze` with the first bit of `zm` set. -/
theorem hyper_above_ends (kind : W) {m : W64} {s : W} {zm : W64} {ze : W} (m0 : 0 < m.toNat)
    (lt : (m.toNat:ℝ)/2^s.toNat < 1024) (hz : 2^63 ≤ zm.toNat) :
    ∃ N, ∀ fuel ≥ N, asif_m64_hyper_above fuel kind m s zm ze =
      some (if (zm.toNat:ℝ) * 2^ze.toInt < hyper kind (m.toNat/2^s.toNat)
        then 1#32 else 0#32) := by
  simp only [AsIf.Math64.HyperSide.hyper_above_eq]
  obtain ⟨N, hN⟩ : ∃ N, 2955 ≤ N := ⟨_, le_rfl⟩
  have start : AsIf.Math64.HyperSide.startLimbs s ze ≥ s.toNat/64 + 4 := by
    unfold AsIf.Math64.HyperSide.startLimbs
    omega
  have := HyperSide.doubling_scaled (f := asif_m64_hyper_side kind m s zm ze)
    (start := AsIf.Math64.HyperSide.startLimbs s ze) (by omega)
    (by positivity : (0:ℝ) < 1/2^N) (sub_ne_zero.mpr (hyper_ne kind m0 zm ze))
    fun n hn => HyperSide.hyper_tells kind hN (by omega) (by omega) lt hz
  simpa only [sub_pos] using this

end AsIfReal.Math64
