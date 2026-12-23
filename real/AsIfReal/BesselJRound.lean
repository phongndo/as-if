import AsIfReal.BesselJCode
import AsIfReal.BesselJBlocks

/-!
From a passed sweep to the rounded result for `x ≥ 8`: the result of the C code and the exact value lie on the same
side of every midpoint.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ Softsign AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Midpoints -/

/-- A number on the same side of every midpoint rounds in the same way. -/
theorem same_side {V v : ℝ} {y : BitVec 32} (h : Nearest V y) (same : ∀ i, (cut i < V ∧ cut i < v) ∨ (V < cut i ∧ v < cut i)) :
    Nearest v y := by
  refine ⟨h.1, fun i hi => (h.2 i hi).trans ?_⟩
  rcases same i with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · constructor <;> rintro (c | c) <;> exfalso <;> linarith [c]

theorem side_of {V v ε c : ℝ} (near : |V - v| ≤ ε) (far : ε < |v - c|) : (c < V ∧ c < v) ∨ (V < c ∧ v < c) := by
  have n := abs_le.mp near
  rcases lt_abs.mp far with h | h
  · exact .inl ⟨by linarith [n.1], by linarith [(abs_nonneg _).trans near]⟩
  · exact .inr ⟨by linarith [n.2], by linarith [(abs_nonneg _).trans near]⟩

/-- No midpoint of 25 bits lies closer than `room d` to `d`. -/
theorem Far.clear {d : ℕ} (F : Far d) {z : ℕ} {J : ℤ} (z0 : 2^24 < z) (z1 : z < 2^25) (odd : z % 2 = 1) : room d ≤ |(d:ℝ) - z*2^J| := by
  have d0 : d ≠ 0 := by have := F.big; omega
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.log2 d - 24 := ⟨_, rfl⟩
  have l1 := Nat.log2_self_le d0
  have l2 := Nat.lt_log2_self (n := d)
  have t0 : 68 ≤ t := by
    have : 92 ≤ Nat.log2 d := (Nat.le_log2 d0).mpr F.big
    omega
  rw [show Nat.log2 d = t+24 by omega] at l1 l2
  have b1 : 2^24*(2:ℝ)^t ≤ d := by have : ((2^(t+24) : ℕ) : ℝ) ≤ d := by exact_mod_cast l1
                                   push_cast at this; rw [pow_add] at this; linarith
  have b2 : (d:ℝ) < 2^25*(2:ℝ)^t := by have : (d:ℝ) < ((2^(t+24+1) : ℕ) : ℝ) := by exact_mod_cast l2
                                       push_cast at this; rw [show t+24+1 = t+25 by ring, pow_add] at this; linarith
  have r0 : room d ≤ 72*d/2^48 + 15*2^63 := min_le_left _ _
  have big : (2:ℝ)^68 ≤ 2^t := pow_le_pow_right₀ (by norm_num) t0
  have rt : room d ≤ 2^t/2 := by norm_num [-abs_nonneg] at *; linarith
  have z0' : (2:ℝ)^24 + 1 ≤ z := by exact_mod_cast z0
  have z1' : (z:ℝ) + 1 ≤ 2^25 := by exact_mod_cast z1
  have G : (0:ℝ) < 2^t := by positivity
  have g0 : (0:ℝ) < 2^J := by positivity
  rcases lt_trichotomy J t with c | c | c
  · have g : (2:ℝ)^J ≤ 2^t/2 := by
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show J ≤ (t:ℤ) - 1 by omega)
      rwa [zpow_sub_one₀ two_ne_zero, zpow_natCast, ← div_eq_mul_inv] at this
    have m : (z:ℝ)*2^J ≤ (2^25-1)*(2^t/2) := mul_le_mul (by linarith) g g0.le (by norm_num)
    refine le_trans ?_ (le_abs_self _)
    linarith
  · rw [c, zpow_natCast]
    obtain ⟨q, hq⟩ : ∃ q, z = 2*q+1 := ⟨z/2, by omega⟩
    have := F.far t q l1 (by rw [show t+25 = t+24+1 by ring]; exact l2)
    rw [hq]; push_cast; exact this
  · have g : 2*(2:ℝ)^t ≤ 2^J := by
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (t:ℤ) + 1 ≤ J by omega)
      rw [zpow_add_one₀ two_ne_zero, zpow_natCast] at this; linarith
    have m : (2^24+1)*(2*(2:ℝ)^t) ≤ z*2^J := mul_le_mul z0' g (by positivity) (by positivity)
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

theorem near_same {a b : ℝ} {d K : ℕ} (F : Far d) (hK : K ≤ 174) (ha : |a-d| < room d) (hb : |b-d| < room d) {w : BitVec 32}
    (N : Nearest (a/2^K) w) : Nearest (b/2^K) w := by
  have P : (0:ℝ) < 2^K := by positivity
  have big : (2:ℝ)^92 ≤ d := by exact_mod_cast F.big
  have rm : room d ≤ 57*2^63 := min_le_right _ _
  refine same_side N fun i => ?_
  rw [lt_div_iff₀ P, lt_div_iff₀ P, div_lt_iff₀ P, div_lt_iff₀ P]
  rcases Stirling.cut_form i with ⟨z, j, z0, z1, o, e⟩ | h
  · have c := F.clear (J := j+K) z0 z1 o
    rw [zpow_add₀ two_ne_zero, zpow_natCast, ← mul_assoc, ← e] at c
    rcases side_of le_rfl (lt_of_lt_of_le ha c) with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rcases side_of le_rfl (lt_of_lt_of_le hb c) with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · exact .inl ⟨s1, t1⟩
      · linarith
    · rcases side_of le_rfl (lt_of_lt_of_le hb c) with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · linarith
      · exact .inr ⟨s1, t1⟩
  · left
    have t : cut i*2^K ≤ 2^48 := by
      have pk : (2:ℝ)^K ≤ 2^174 := pow_le_pow_right₀ (by norm_num) hK
      calc cut i*2^K ≤ (1/2^126)*2^174 := by
            refine mul_le_mul (h.trans ?_) pk P.le (by positivity)
            gcongr; norm_num
        _ = _ := by norm_num
    have h1 := (abs_lt.mp ha).1
    have h2 := (abs_lt.mp hb).1
    have gap : (2:ℝ)^48 < 2^92 - 57*2^63 := by norm_num
    constructor <;> linarith

/-- The same for a number of either sign. -/
theorem rounds_same {a b : ℝ} {d : ℤ} {K : ℕ} (F : Far d.natAbs) (hK : K ≤ 174) (ha : |a-d| < room |(d:ℝ)|) (hb : |b-d| < room |(d:ℝ)|)
    {w : BitVec 32} (N : Rounds (a/2^K) w) : Rounds (b/2^K) w := by
  have P : (0:ℝ) < 2^K := by positivity
  have na : ((d.natAbs : ℕ) : ℝ) = |(d:ℝ)| := (abs_int d).symm
  have big : (2:ℝ)^92 ≤ |(d:ℝ)| := by rw [← na]; exact_mod_cast F.big
  have rm : room |(d:ℝ)| ≤ 57*2^63 := min_le_right _ _
  rw [← na] at ha hb
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  rw [na] at ha' hb'
  rcases le_total 0 (d:ℝ) with s | s
  · rw [abs_of_nonneg s] at na big rm ha' hb'
    have a0 : 0 < a := by norm_num [-abs_nonneg] at *; linarith
    have b0 : 0 < b := by norm_num [-abs_nonneg] at *; linarith
    rcases N with N | N
    · exact .inl ⟨by positivity, near_same F hK (by rw [na] at ha ⊢; exact ha) (by rw [na] at hb ⊢; exact hb) N.2⟩
    · exact absurd N.1 (not_lt.mpr (by positivity))
  · rw [abs_of_nonpos s] at na big rm ha' hb'
    have a0 : a < 0 := by norm_num [-abs_nonneg] at *; linarith
    have b0 : b < 0 := by norm_num [-abs_nonneg] at *; linarith
    rcases N with N | N
    · exact absurd N.1 (not_lt.mpr (div_neg_of_neg_of_pos a0 P).le)
    · refine .inr ⟨div_neg_of_neg_of_pos b0 P, N.2.1, ?_⟩
      have h := N.2.2
      rw [← neg_div] at h ⊢
      refine near_same F hK ?_ ?_ h
      · rw [na] at ha ⊢; rw [neg_sub_neg, abs_sub_comm]; exact ha
      · rw [na] at hb ⊢; rw [neg_sub_neg, abs_sub_comm]; exact hb

/-! ### The inputs -/

/-- The input `M*2^(e-20)`, `M` of 24 bits. -/
def inp (e M : ℕ) : BitVec 32 := BitVec.ofNat 32 ((e+129)*2^23 + M)

theorem inp_nat {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) : (inp e M).toNat = (e+129)*2^23 + M ∧
    0x41000000 ≤ (inp e M).toNat ∧ (inp e M).toNat < 0x7f800000 := by
  have : (inp e M).toNat = (e+129)*2^23 + M := by unfold inp; rw [BitVec.toNat_ofNat]; omega
  omega

theorem inp_real {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) : real (inp e M) = arg e M := by
  rw [(code_real (a := inp e M) (b := e+130) (m := M) (by omega) (by omega) h0 h1 (by rw [(inp_nat he h0 h1).1]; omega)).1]
  unfold arg
  rw [pow_add]; ring

theorem inp_all {x : BitVec 32} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    ∃ e M, e ≤ 124 ∧ 2^23 ≤ M ∧ M < 2^24 ∧ x = inp e M := by
  refine ⟨x.toNat/2^23 - 130, 2^23 + x.toNat%2^23, by omega, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold inp; rw [BitVec.toNat_ofNat]; omega

theorem quad_unique {a b : ℝ} {i j : ℕ} (a1 : 1 ≤ a) (a4 : a < 4) (b1 : 1 ≤ b) (b4 : b < 4) (h : a*4^i = b*4^j) : i = j ∧ a = b := by
  have key {a b : ℝ} {i j : ℕ} (a4 : a < 4) (b1 : 1 ≤ b) (h : a*4^i = b*4^j) : ¬ i < j := by
    intro c
    obtain ⟨d, rfl⟩ : ∃ d, j = i+1+d := ⟨j-i-1, by omega⟩
    have p : (0:ℝ) < 4^i := by positivity
    rw [pow_add, pow_add, pow_one, show b*(4^i*4*4^d) = (b*4*4^d)*4^i by ring] at h
    have h := mul_right_cancel₀ p.ne' h
    have : (1:ℝ) ≤ 4^d := one_le_pow₀ (by norm_num)
    nlinarith
  have e : i = j := le_antisymm (not_lt.mp (key b4 a1 h.symm)) (not_lt.mp (key a4 b1 h))
  subst e
  exact ⟨rfl, mul_right_cancel₀ (by positivity) h⟩

theorem mant_lt {x : BitVec 32} (lo : 0x3f800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : real (mant x) < 4 := by
  obtain ⟨-, h2⟩ := expo_spec lo hi
  obtain ⟨n, hn⟩ : ∃ n, n = x.toNat/2^23-127 := ⟨_, rfl⟩
  rw [← hn] at h2
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have m2 : m < 2^24 := by omega
  have em : (mant x).toNat = (127+n%2-1)*2^23 + m := by
    obtain ⟨a, ha⟩ : ∃ a, 127 + n%2 = a + 1 := ⟨126 + n%2, by ring⟩
    rw [h2, hm, ha, Nat.add_sub_cancel]; ring
  rw [(code_real (a := mant x) (b := 127+n%2) (m := m) (by omega) (by omega) (by omega) m2 em).1, div_lt_iff₀ (by positivity)]
  have m2' : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have p : (2:ℝ)^(127+n%2) ≤ 2^128 := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (m:ℝ)*2^(127+n%2) ≤ m*2^128 := by gcongr
    _ < 2^24*2^128 := by gcongr
    _ = _ := by norm_num

/-- `x = m*4^k` with `m = M*half e/2^23`. -/
theorem arg_split (e M : ℕ) : arg e M = (M*half e/2^23 : ℝ)*4^((e+3)/2) := by
  have h : (half e : ℝ)*4^((e+3)/2) = 2^(e+3) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    rcases Nat.even_or_odd' e with ⟨c, rfl | rfl⟩
    · rw [show half (2*c) = 2 by unfold half; omega, show 2*((2*c+3)/2) = 2*c+2 by omega]; push_cast; ring
    · rw [show half (2*c+1) = 1 by unfold half; omega, show 2*((2*c+1+3)/2) = 2*c+1+3 by omega]; push_cast; ring
  unfold arg
  rw [show (M*half e/2^23 : ℝ)*4^((e+3)/2) = M/2^23*(half e*4^((e+3)/2)) by ring, h, pow_add]; ring

theorem half_range {e M : ℕ} (h0 : 2^23 ≤ M) (h1 : M < 2^24) : (1:ℝ) ≤ M*half e/2^23 ∧ (M*half e/2^23 : ℝ) < 4 := by
  obtain ⟨a, b⟩ := half_pos e
  have a' : (1:ℝ) ≤ half e := by exact_mod_cast a
  have b' : (half e : ℝ) ≤ 2 := by exact_mod_cast b
  have c : (2:ℝ)^23 ≤ M := by exact_mod_cast h0
  have d : (M:ℝ) < 2^24 := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-! ### The two forms of the wave -/

theorem lin_move (first : Bool) {p q p' q' c s a : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hp : |p-p'| ≤ a) (hq : |q-q'| ≤ a) :
    |lin first p q c s - lin first p' q' c s| ≤ 4*a := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans hp
  have b1 : |(p-p')+(q-q')| ≤ 2*a := (abs_add_le _ _).trans (by linarith)
  have b2 : |(p-p')-(q-q')| ≤ 2*a := (abs_sub _ _).trans (by linarith)
  have b3 : |(q-q')-(p-p')| ≤ 2*a := (abs_sub _ _).trans (by linarith)
  have m {x y : ℝ} (hx : |x| ≤ 2*a) (hy : |y| ≤ 1) : |x*y| ≤ 2*a := by
    rw [abs_mul]; calc |x| * |y| ≤ (2*a)*1 := mul_le_mul hx hy (abs_nonneg _) (by linarith)
      _ = _ := mul_one _
  cases first <;> simp only [lin, Bool.cond_true, Bool.cond_false]
  · rw [show (q-p)*c + (p+q)*s - ((q'-p')*c + (p'+q')*s) = ((q-q')-(p-p'))*c + ((p-p')+(q-q'))*s by ring]
    exact (abs_add_le _ _).trans (by linarith [m b3 hc, m b1 hs])
  · rw [show (p+q)*c + (p-q)*s - ((p'+q')*c + (p'-q')*s) = ((p-p')+(q-q'))*c + ((p-p')-(q-q'))*s by ring]
    exact (abs_add_le _ _).trans (by linarith [m b1 hc, m b2 hs])

/-- `-1` for `Y_1`. -/
def sgn (second shift : Bool) : ℝ := cond (second && shift) (-1) 1

theorem sgn_sq (second shift : Bool) : sgn second shift*sgn second shift = 1 := by
  cases second <;> cases shift <;> norm_num [sgn]

theorem sgn_abs (second shift : Bool) : |sgn second shift| = 1 := by
  cases second <;> cases shift <;> norm_num [sgn]

theorem lin_osc (second shift : Bool) (p q x : ℝ) :
    √2*oscV second p q (chi shift x) = sgn second shift*lin (second == shift) p q (cos x) (sin x) := by
  have two : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  cases second <;> cases shift
  · simp only [oscV, chi, lin, sgn, Bool.cond_true, Bool.cond_false, sub_zero, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four, beq_self_eq_true, Bool.false_and]
    linear_combination ((p + q)*cos x + (p - q)*sin x)/2*two
  · simp only [oscV, chi, lin, sgn, Bool.cond_true, Bool.cond_false, show (false == true) = false from rfl, Bool.false_and, cos_sub_pi_div_two, sin_sub_pi_div_two]
    simp only [cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
    linear_combination ((q - p)*cos x + (p + q)*sin x)/2*two
  · simp only [oscV, chi, lin, sgn, Bool.cond_true, Bool.cond_false, sub_zero, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four, show (true == false) = false from rfl,
      Bool.true_and]
    linear_combination ((q - p)*cos x + (p + q)*sin x)/2*two
  · simp only [oscV, chi, lin, sgn, Bool.cond_true, beq_self_eq_true, Bool.true_and, cos_sub_pi_div_two, sin_sub_pi_div_two]
    simp only [cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
    linear_combination -((p + q)*cos x + (p - q)*sin x)/2*two

/-! ### The main step -/

/-- **A swept input is rounded correctly.** `y` is the value of the function, `ds` the table of the sweep. -/
theorem far_rounds {second shift : Bool} {P Q : List DF} {c : BitVec 32} (T : Tables P Q c) {ds : List ℤ} {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M)
    (h1 : M < 2^24) {y : ℝ}
    (exact : |√(π*arg e M)*y - sgn second shift*lin (second == shift) (evens (fun j => (8/arg e M)^j) ds 0) (odds (fun j => (8/arg e M)^j) ds 0)
      (cos (arg e M)) (sin (arg e M))| ≤ 1/2^48)
    (nP : |ampP P (inp e M) - evens (fun j => (8/arg e M)^j) ds 0| ≤ 1/2^60) (nQ : |ampQ Q c (inp e M) - odds (fun j => (8/arg e M)^j) ds 0| ≤ 1/2^60)
    {V : ℤ} (hV : |(V:ℝ)/2^111 - scaled (second == shift) ds e M| ≤ 27/8/2^48) (F : Far V.natAbs) :
    Rounds y (farOf second shift (evalJ P) (evalJ Q) c (inp e M)) := by
  obtain ⟨-, lo, hi⟩ := inp_nat he h0 h1
  obtain ⟨k, k63, xm, m1, -, code⟩ := far_code second shift T lo hi
  have m4 := mant_lt (x := inp e M) (by omega) hi
  rw [inp_real he h0 h1] at xm code
  obtain ⟨r1, r4⟩ := half_range (e := e) h0 h1
  rw [arg_split] at xm
  obtain ⟨-, em⟩ := quad_unique r1 r4 m1 m4 xm
  rw [← arg_split e M] at xm
  -- one name for each number
  obtain ⟨m, hm⟩ : ∃ m, m = real (mant (inp e M)) := ⟨_, rfl⟩
  have sc : scaled (second == shift) ds e M = lin (second == shift) (evens (fun j => (8/arg e M)^j) ds 0) (odds (fun j => (8/arg e M)^j) ds 0)
      (cos (arg e M)) (sin (arg e M))/√(π*m) := by unfold scaled; rw [em, hm]
  rw [sc] at hV
  rw [← hm] at xm m1 code
  have mv := lin_move (second == shift) (abs_cos_le_one (arg e M)) (abs_sin_le_one (arg e M)) nP nQ
  have osc := lin_osc second shift (ampP P (inp e M)) (ampQ Q c (inp e M)) (arg e M)
  have X0 : 0 < arg e M := lt_of_lt_of_le (by norm_num) (arg_ge h0)
  have rx : √(π*arg e M) = √(π*m)*2^k := by
    rw [xm, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_assoc, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [rx] at exact
  clear sc rx xm
  generalize lin (second == shift) (evens (fun j => (8/arg e M)^j) ds 0) (odds (fun j => (8/arg e M)^j) ds 0) (cos (arg e M)) (sin (arg e M)) = L at *
  generalize lin (second == shift) (ampP P (inp e M)) (ampQ Q c (inp e M)) (cos (arg e M)) (sin (arg e M)) = L' at *
  generalize oscV second (ampP P (inp e M)) (ampQ Q c (inp e M)) (chi shift (arg e M)) = O at *
  generalize farOf second shift (evalJ P) (evalJ Q) c (inp e M) = w at *
  have R1 : 1 ≤ √(π*m) := one_le_sqrt.mpr (by nlinarith [pi_gt_three])
  have R0 : 0 < √(π*m) := by linarith
  have fac : √(2/(π*m))*O = sgn second shift*L'/√(π*m) := by
    rw [sqrt_div (by norm_num), div_mul_eq_mul_div, osc]
  rw [fac] at code
  generalize √(π*m) = R at *
  clear fac osc nP nQ
  have sa := sgn_abs second shift
  have ss := sgn_sq second shift
  generalize sgn second shift = σ at *
  have dv1 {z b : ℝ} (h : |z| ≤ b) : |z/R| ≤ b := by
    rw [abs_div, abs_of_pos R0]; exact (div_le_self (abs_nonneg _) R1).trans h
  -- all three numbers are close to `σ*V`
  have e1 : |σ*L'/R - σ*(V/2^111)| ≤ 27/8/2^48 + 1/2^58 := by
    have a := dv1 mv
    rw [show σ*L'/R - σ*(V/2^111) = σ*((L'-L)/R - (V/2^111 - L/R)) by ring, abs_mul, sa, one_mul]
    refine (abs_sub _ _).trans ?_
    norm_num [-abs_nonneg] at *; linarith
  have e2 : |y*2^k - σ*(V/2^111)| ≤ 35/8/2^48 := by
    have a := dv1 exact
    have : (R*2^k*y - σ*L)/R = y*2^k - σ*(L/R) := by field_simp
    rw [this] at a
    rw [show y*2^k - σ*(V/2^111) = (y*2^k - σ*(L/R)) - σ*(V/2^111 - L/R) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, sa, one_mul]
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (D:ℝ) = σ*V ∧ D.natAbs = V.natAbs := by
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp sa with s | s
    · exact ⟨V, by rw [s, one_mul], rfl⟩
    · exact ⟨-V, by rw [s]; push_cast; ring, Int.natAbs_neg V⟩
  rw [← hD.2] at F
  have e3 : σ*(V/2^111) = (D:ℝ)/2^111 := by rw [hD.1]; ring
  rw [e3] at e1 e2
  clear exact hV mv hD e3
  generalize σ*L'/R = v at *
  have big : (2:ℝ)^92 ≤ |(D:ℝ)| := by
    rw [abs_int]; exact_mod_cast F.big
  have dD : |(D:ℝ)/2^111| = |(D:ℝ)|/2^111 := by rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^111)]
  have vlo : 1/2^21 ≤ |v| := by
    have := abs_sub_abs_le_abs_sub ((D:ℝ)/2^111) v
    rw [abs_sub_comm, dD] at this
    norm_num [-abs_nonneg] at *; linarith
  have vhi : |v| ≤ |(D:ℝ)|/2^111 + 28/8/2^48 := by have := abs_near e1; rw [dD] at this; linarith
  obtain ⟨W, rw1, w1, w2⟩ := code vlo
  have s1 := abs_sub_le W v ((D:ℝ)/2^111)
  have up {z : ℝ} {b : ℝ} (h : |z - (D:ℝ)/2^111| ≤ b) : |z*2^111 - D| ≤ b*2^111 := by
    rw [show z*2^111 - D = (z - (D:ℝ)/2^111)*2^111 by field_simp, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^111)]
    gcongr
  have A := up (s1.trans (add_le_add w1 e1))
  have A' := up (s1.trans (add_le_add w2 e1))
  have B := up e2
  have D0 := abs_nonneg (D:ℝ)
  have res := rounds_same (a := W*2^111) (b := y*2^k*2^111) (d := D) (K := 111+k) F (by omega)
    (by unfold room; refine lt_min ?_ ?_ <;> norm_num at * <;> linarith)
    (by unfold room; refine lt_min ?_ ?_ <;> norm_num at * <;> linarith)
    (w := w) (by rw [pow_add, mul_comm ((2:ℝ)^111) (2^k), mul_div_mul_right _ _ (by positivity)]; exact rw1)
  rwa [pow_add, mul_comm ((2:ℝ)^111) (2^k), mul_div_mul_right _ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)] at res

end AsIfReal.BesselJ
