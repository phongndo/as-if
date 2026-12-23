import AsIfReal.Sinh
import AsIf.MathCore.Coshm1Low
import AsIf.MathCore.Coshm1Near
import AsIf.MathCore.Coshm1Far
import AsIf.MathCore.Coshm1Branch
import AsIf.MathCore.Coshm1Table

/-! **The C function `as_if_coshm1f_cr` rounds `cosh x - 1` correctly for every binary32 input.** -/

namespace AsIfReal.Coshm1
open AsIf AsIf.Hyp AsIf.Coshm1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp
open AsIf.Exp (wordOf LN taylor)
open AsIf.Exp2 (entry)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-! The function. -/

/-- `2 cosh x - 2`. -/
def twice : Mix := ⟨1, 1, -2⟩

theorem twice_exp (X : ℝ) : mixAt twice X = exp X + exp (-X) - 2 := by
  unfold mixAt twice; push_cast; ring

theorem twice_cosh (X : ℝ) : mixAt twice X = 2*(cosh X - 1) := by rw [twice_exp, cosh_eq]; ring

theorem twice_half (X : ℝ) : mixAt twice X/2 = cosh X - 1 := by rw [twice_cosh]; ring

theorem twice_weights : |(twice.a : ℝ)| = 1 ∧ |(twice.b : ℝ)| = 1 := by simp [twice]

theorem twice_climb {A B : ℝ} (h : 0 ≤ A) : Straight twice A B := by
  have c := climb false (A := A) (B := B) h
  have e (X : ℝ) : mixAt twice X = mixAt (pairMix false) X - 2 := by
    rw [twice_exp, mix_real]; simp [sigma]
  rcases c with c | c
  · left; intro u v a b d; rw [e, e]; linarith [c u v a b d]
  · right; intro u v a b d; rw [e, e]; linarith [c u v a b d]

/-- `x^2/2 ≤ cosh x - 1`. -/
theorem above_square {X : ℝ} (h : 0 ≤ X) : X*X/2 ≤ cosh X - 1 := by
  have a := Sinh.sinh_line (X := X/2) (by linarith)
  have b := cosh_two_mul (X/2)
  have c := cosh_sq (X/2)
  rw [show 2*(X/2) = X by ring] at b
  have d : (X/2)^2 ≤ sinh (X/2)^2 := by gcongr
  rw [b, c]; linarith [show (X/2)^2 = X*X/4 by ring]

/-- Two terms of the series. -/
theorem two_terms {X : ℝ} (h : |X| ≤ 1) : |cosh X - 1 - (X^2/2 + X^4/24)| ≤ X^6/600 := by
  have b1 := exp_bound h (show 0 < 6 by norm_num)
  have b2 := exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 6 by norm_num)
  rw [abs_neg] at b2
  have s : |X|^6 = X^6 := by rw [show |X|^6 = (|X|^2)^3 by ring, sq_abs]; ring
  rw [s] at b1 b2
  have p : 0 ≤ X^6 := by rw [← s]; positivity
  norm_num [Finset.sum_range_succ, Nat.factorial] at b1 b2
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  rw [cosh_eq, abs_le]
  ring_nf at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! The polynomial near 0. -/

/-- The first term that the polynomial lacks is `x^16/16!`. -/
theorem series_near {X : ℝ} (h0 : 0 < X) (h : X ≤ 1/2) :
    |X*X*poly coeffs (X*X) - (cosh X - 1)| ≤ 0.02/2^48*(X*X) := by
  have ax : |X| ≤ 1 := by rw [abs_of_pos h0]; linarith
  have b1 := exp_bound ax (show 0 < 16 by norm_num)
  have b2 := exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 16 by norm_num)
  rw [abs_neg] at b2
  have t : |X|^16*((Nat.succ 16 : ℕ)/((Nat.factorial 16 : ℕ)*(16:ℕ)) : ℝ) ≤ X*X*(0.01/2^48) := by
    rw [abs_of_pos h0]
    calc _ = X*X*(X^14*((Nat.succ 16 : ℕ)/((Nat.factorial 16 : ℕ)*(16:ℕ)) : ℝ)) := by ring
      _ ≤ X*X*((1/2)^14*((Nat.succ 16 : ℕ)/((Nat.factorial 16 : ℕ)*(16:ℕ)) : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
  have b1 := abs_le.mp (b1.trans t)
  have b2 := abs_le.mp (b2.trans t)
  have term {a b : ℝ} (i : ℕ) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*(X*X)) ≤ (a - b)*X^(i+2) ∧ (a - b)*X^(i+2) ≤ 1/2^100*(X*X) := by
    rw [← abs_le, abs_mul, abs_of_nonneg (show 0 ≤ X^(i+2) by positivity)]
    have : X^(i+2) ≤ X*X := by
      rw [pow_add, pow_two]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0.le (by linarith))
    gcongr
  have t4 := term 2 (a := 52818775009509558395695966891/2^100) (b := 1/24) (by norm_num [abs_le])
  have t6 := term 4 (a := 1760625833650318613189865563/2^100) (b := 1/720) (by norm_num [abs_le])
  have t8 := term 6 (a := 31439747029469975235533314/2^100) (b := 1/40320) (by norm_num [abs_le])
  have t10 := term 8 (a := 349330522549666391505926/2^100) (b := 1/3628800) (by norm_num [abs_le])
  have t12 := term 10 (a := 2646443352648987814439/2^100) (b := 1/479001600) (by norm_num [abs_le])
  have t14 := term 12 (a := 14540897542027405574/2^100) (b := 1/87178291200) (by norm_num [abs_le])
  have e : X*X*poly coeffs (X*X) = (∑ m ∈ Finset.range 16, X^m/(m.factorial : ℝ) +
      ∑ m ∈ Finset.range 16, (-X)^m/(m.factorial : ℝ))/2 - 1 + (
      (52818775009509558395695966891/2^100 - 1/24)*X^(2+2) +
      (1760625833650318613189865563/2^100 - 1/720)*X^(4+2) +
      (31439747029469975235533314/2^100 - 1/40320)*X^(6+2) +
      (349330522549666391505926/2^100 - 1/3628800)*X^(8+2) +
      (2646443352648987814439/2^100 - 1/479001600)*X^(10+2) +
      (14540897542027405574/2^100 - 1/87178291200)*X^(12+2)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, coeffs, poly]
    push_cast; ring
  have n : 6*(1/2^100*(X*X)) + X*X*(0.01/2^48) ≤ 0.02/2^48*(X*X) := by
    calc _ = X*X*(6*(1/2^100) + 0.01/2^48) := by ring
      _ ≤ X*X*(0.02/2^48) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  rw [e, cosh_eq, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, t4.1, t4.2, t6.1, t6.2, t8.1, t8.2, t10.1, t10.2, t12.1, t12.2,
    t14.1, t14.2]

/-- The computed value for `2^-13 ≤ x ≤ 1/2`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148)
    (pos : 0 < real a) (half : real a ≤ 1/2) :
    ∃ V : ℝ, Nearest V (near a) ∧
      |V - (cosh (real a) - 1)| ≤ (7.42 + ((tailError a : ℚ) : ℝ))/2^48*(real a*real a) := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  obtain ⟨S, code, near⟩ := near_sum fa lo hi
  have near := cast_within near
  push_cast at near
  rw [poly_cast] at near
  push_cast at near
  rw [ra] at near
  have s := series_near pos half
  have N := nearest_code code
  rw [pow_zero, div_one, mul_one] at N
  refine ⟨_, N, ?_⟩
  have a1 := abs_le.mp near
  have a2 := abs_le.mp s
  rw [show (7.42 + ((tailError a : ℚ) : ℝ))/2^48*(real a*real a) =
    (74/10 + ((tailError a : ℚ) : ℝ))/2^48*(real a*real a) + 0.02/2^48*(real a*real a) by ring]
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! Sizes of the inputs. -/

theorem positive {X : ℝ} {g : ℕ} {s : ℤ} (hX : X*2^g = s) (s1 : 2^23 ≤ s) (s2 : s ≤ 2^24) :
    0 < X ∧ 2^23/2^g ≤ X ∧ X ≤ 2^24/2^g := by
  have G : (0:ℝ) < 2^g := by positivity
  have a : (2:ℝ)^23 ≤ s := by exact_mod_cast s1
  have b : (s : ℝ) ≤ 2^24 := by exact_mod_cast s2
  rw [← hX] at a b
  have c : 2^23/2^g ≤ X := by rw [div_le_iff₀ G]; exact a
  exact ⟨lt_of_lt_of_le (by positivity) c, c, by rw [le_div_iff₀ G]; exact b⟩

/-- What a patch proves about a computed value. -/
theorem of_patch {a : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 26 ≤ g) (g2 : g ≤ 46) (s1 : 2^23 ≤ s) (s2 : s < 2^24)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (N : Nearest V (outcome a))
    (err : |V - (cosh (real a) - 1)| ≤ e2)
    (room : 2*(real a^3/2^63) + 2*e2 < (if g ≤ 36 then 84*(2^24/2^g)^2 else 2^25*(2^24/2^g)^4)/2^50)
    (small : e2 ≤ real a*real a/2^31) : Nearest (cosh (real a) - 1) (outcome a) := by
  have hX := word_real (by omega) e
  obtain ⟨pos, Z1, Z2⟩ := positive hX s1 s2.le
  have G : (0:ℝ) < 2^g := by positivity
  have quarter : (2:ℝ)^24/2^g ≤ 1/4 := by
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have x4 : |real a| ≤ 1/4 := by rw [abs_of_pos pos]; exact Z2.trans quarter
  have sq := above_square pos.le
  have sq0 : 0 < real a*real a := by positivity
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans small)).1
    norm_num at this; linarith
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_patch g1 g2 s1 s2
  obtain ⟨swept, points⟩ := all_patches r mem
  have fit := List.all_eq_true.mp patches_fit r mem
  unfold patchFits Patch.ok AsIf.Expm1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨rel, rpos⟩, rmix⟩, ⟨⟨ok, rd⟩, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have rmix : r.mix = twice := rmix
  rw [← twice_half, ← rmix]
  have hX' := hX
  rw [← rg] at hX'
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    exact point_nearest hX' (x4.trans (by norm_num)) V0 (Or.inl ⟨V0, N⟩) p
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
    (by rw [rmix]; exact twice_climb (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast rpos.le
                                         positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have two : mixAt r.mix (real a) = 2*(cosh (real a) - 1) := by rw [rmix, twice_cosh]
  have := patch_nearest (j := 1) (W := 2*V) (e2 := 2*e2) x4 hX' ok rd swept rlo rhi sk
    le_rfl K0 b1 b2
    (by rw [two, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr)
    (by
      rw [rmix, twice_weights.1, twice_weights.2, abs_of_pos pos, show (1:ℝ) + 1 = 2 by norm_num]
      refine lt_of_lt_of_eq room ?_
      rw [rg]
      rw [rg] at rel
      split at rel <;> rename_i c <;> simp only [Bool.and_eq_true, beq_iff_eq] at rel
      · rw [ite_eq_left c, rel.1, rel.2]; push_cast; ring
      · rw [ite_eq_right c, rel.1, rel.2]; push_cast; ring)
    (by
      have b2' : mixAt r.mix (real a) ≤ 2^r.K*4 := b2.trans (by gcongr; norm_num)
      rw [two] at b2'
      calc 2*e2 ≤ 2*(real a*real a/2^31) := by gcongr
        _ ≤ 2^r.K*4/2^30 := by linarith
        _ = _ := by ring)
    (by rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]; exact N)
  rwa [pow_one] at this

/-! Below `2^-23`: the square of the significand is an integer, and so are the midpoints. -/

/-- Two numbers between the same integers in units of `U` round alike, unless a tie is between them. -/
theorem same_side {S : ℕ} {U t d : ℝ} {y : BitVec 32} (U0 : 0 < U) (S1 : 2^46 ≤ S)
    (lat : ∀ i, (∃ n : ℕ, cut i = n*U) ∨ cut i < 2^26*U) (t1 : |t| < 1) (d1 : |d| < 1)
    (tie : (0 < t ∧ 0 < d) ∨ ∀ i, cut i ≠ S*U) (N : Nearest ((S+d)*U) y) : Nearest ((S+t)*U) y := by
  refine ⟨N.1, fun i hi => (N.2 i hi).trans ?_⟩
  have t2 := abs_lt.mp t1
  have d2 := abs_lt.mp d1
  have S2 : (2^46 : ℝ) ≤ S := by exact_mod_cast S1
  have key : (cut i < (S+d)*U ∧ cut i < (S+t)*U) ∨ ((S+d)*U < cut i ∧ (S+t)*U < cut i) := by
    rcases lat i with ⟨n, e⟩ | e
    · rw [e]
      rcases Nat.lt_trichotomy n S with c | c | c
      · left
        have c : (n:ℝ) + 1 ≤ S := by exact_mod_cast c
        constructor <;> gcongr <;> linarith [t2.1, d2.1]
      · rcases tie with ⟨p, q⟩ | q
        · left
          rw [c]
          constructor <;> gcongr <;> linarith
        · exact absurd (by rw [e, c]) (q i)
      · right
        have c : (S:ℝ) + 1 ≤ n := by exact_mod_cast c
        constructor <;> gcongr <;> linarith [t2.2, d2.2]
    · -- A small midpoint is below both.
      left
      have S3 : (2:ℝ)^26 ≤ S - 1 := by linarith
      constructor <;> refine lt_of_lt_of_le e ?_ <;> gcongr <;> linarith [t2.1, d2.1]
  rcases key with ⟨a, b⟩ | ⟨a, b⟩
  · simp [a, b]
  · simp [not_lt.mpr a.le, not_lt.mpr b.le, a.ne', b.ne']

set_option exponentiation.threshold 600 in
/-- `(k:ℝ)` for the exponent of a small word. -/
theorem unit_split {e : ℕ} (h : e ≤ 114) : (2:ℝ)^0/2^(255-2*e)/2^149*2^103 = 2^(2*e)/2^301 := by
  have a : (2:ℝ)^255 = 2^(255-2*e)*2^(2*e) := by rw [← pow_add]; congr 1; omega
  have b : (2:ℝ)^301 = 2^255*2^46 := by rw [← pow_add]
  have c : (2:ℝ)^149 = 2^103*2^46 := by rw [← pow_add]
  rw [b, a, c, pow_zero]
  field_simp

set_option exponentiation.threshold 600 in
/-- The parts of a small word: `x^2/2` is an integer `S` in units of `U = 2^(2e-301)`. -/
theorem small_word {a : W} (low : a.toNat < 2^31) (h1 : 0x1a000000 ≤ a.toNat) (h2 : a.toNat < 0x39000000) :
    0 < real a ∧ real a*real a/2 =
      (((2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) : ℕ) : ℝ)*(2^(2*(a.toNat/2^23))/2^301) ∧
      real a ≤ 2^(a.toNat/2^23 + 1)/2^127 := by
  have v : val a = ((2^23 + a.toNat % 2^23 : ℕ) : ℤ)*2^(a.toNat/2^23 - 1) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt low, value_fields (by omega), Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have r : real a = ((2^23 + a.toNat % 2^23 : ℕ) : ℝ)*(2^(a.toNat/2^23)/2^150) := by
    unfold real
    rw [v, show (2:ℝ)^150 = 2^149*2 by rw [← pow_succ],
      show (2:ℝ)^(a.toNat/2^23) = 2^(a.toNat/2^23 - 1)*2 by rw [← pow_succ]; congr 1; omega]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    generalize ((2^23 + a.toNat % 2^23 : ℕ) : ℝ) = S
    field_simp
  have s1 : ((2^23 : ℕ) : ℝ) ≤ ((2^23 + a.toNat % 2^23 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have s2 : ((2^23 + a.toNat % 2^23 : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  rw [r]
  generalize 2^23 + a.toNat % 2^23 = s at *
  generalize a.toNat/2^23 = e at *
  have P : (0:ℝ) < 2^e := by positivity
  have s0 : (0:ℝ) < s := lt_of_lt_of_le (by norm_num) s1
  refine ⟨by positivity, ?_, ?_⟩
  · rw [show 2*e = e + e by ring, pow_add, show (2:ℝ)^301 = 2^150*2^150*2 by rw [← pow_add, ← pow_succ]]
    push_cast; field_simp
  · calc (s:ℝ)*(2^e/2^150) ≤ ((2^24 : ℕ) : ℝ)*(2^e/2^150) := by gcongr
      _ = _ := by
        rw [pow_succ 2 e]; push_cast; ring

theorem power_bound {X : ℝ} {n m : ℕ} (h : X ≤ 2^n/2^127) (hn : n + m ≤ 127) : X ≤ 1/2^m := by
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hn

set_option exponentiation.threshold 600 in
/-- `2^-75 ≤ a < 2^-23`: the correction only has to be positive and below one unit of the square. -/
theorem exact_rounds {a : W} (low' : a.toNat < 2^31) (h1 : 0x1a000000 ≤ a.toNat) (h2 : a.toNat < 0x34000000) :
    Nearest (cosh (real a) - 1) (low a) := by
  obtain ⟨pos, square, up⟩ := small_word low' h1 (by omega)
  have x23 : real a ≤ 1/2^23 := power_bound up (by omega)
  obtain ⟨T, d, sum, code, c1, c2, c3⟩ := low_code (a := a) (by omega) (by omega)
  have N := nearest_code code
  have two := two_terms (X := real a) (by rw [abs_of_pos pos]; exact x23.trans (by norm_num))
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  have s1 : 2^46 ≤ (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) := by
    calc 2^46 = 2^23*2^23 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  have s2 : (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) ≤ 2^48 := by
    calc _ ≤ 2^24*2^24 := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by norm_num
  have e1 : 52 ≤ a.toNat/2^23 := by omega
  have e2 : a.toNat/2^23 < 104 := by omega
  have unit := unit_split (e := a.toNat/2^23) (by omega)
  have lat (i : ℕ) : (∃ n : ℕ, cut i = n*(2^(2*(a.toNat/2^23))/2^301)) ∨
      cut i < 2^26*(2^(2*(a.toNat/2^23))/2^301) := by
    have c : cut i = ((mid i*2^151 : ℕ) : ℝ)/2^301 := by
      unfold cut
      rw [show (2:ℝ)^301 = 2^150*2^151 by rw [← pow_add], Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    rcases lattice i (a.toNat/2^23) with ⟨n, h⟩ | h
    · left; refine ⟨n, ?_⟩; rw [c, h]; push_cast; ring
    · right
      rw [c, ← mul_div_assoc]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      exact_mod_cast h
  have ties (h : a.toNat/2^23 ≤ 64) (i : ℕ) :
      cut i ≠ (((2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) : ℕ) : ℝ)*(2^(2*(a.toNat/2^23))/2^301) := by
    intro eq
    apply off_middle (i := i) h (show 2^23 + a.toNat % 2^23 < 2^24 by omega)
    generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
    unfold cut at eq
    have p : (2:ℝ)^301 = 2^150*(2^(2*(a.toNat/2^23))*2^(151-2*(a.toNat/2^23))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [p] at eq
    have : (mid i : ℝ)*2^(151-2*(a.toNat/2^23)) = S := by
      field_simp at eq; linarith
    exact_mod_cast this
  have cast (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
  generalize a.toNat/2^23 = e at *
  have U0 : (0:ℝ) < 2^(2*e)/2^301 := by positivity
  have Sr1 : (2^46:ℝ) ≤ S := by exact_mod_cast s1
  have Sr2 : (S:ℝ) ≤ 2^48 := by exact_mod_cast s2
  -- The two corrections, in units of `U`.
  have hT : (T:ℝ)/2^149*(2^0/2^(255-2*e)) = ((S:ℝ) + (d:ℝ)/2^103)*(2^(2*e)/2^301) := by
    have : (T:ℝ) = S*2^103 + d := by exact_mod_cast sum
    rw [this, ← unit]; field_simp
  rw [hT] at N
  obtain ⟨t, ht⟩ : ∃ t, t = (cosh (real a) - 1)/(2^(2*e)/2^301) - S := ⟨_, rfl⟩
  have value : cosh (real a) - 1 = ((S:ℝ) + t)*(2^(2*e)/2^301) := by rw [ht]; field_simp; ring
  generalize (2:ℝ)^(2*e)/2^301 = U at *
  have x46 : real a*real a ≤ 1/2^46 := by
    calc _ ≤ 1/2^23*(1/2^23 : ℝ) := by gcongr
      _ = _ := by norm_num
  have q : t*U = cosh (real a) - 1 - real a*real a/2 := by rw [value, square]; ring
  have p4 : real a^4 = real a*real a*(real a*real a) := by ring
  have p6 : real a^6 ≤ 1/2^46*real a^4 := by
    rw [show real a^6 = real a*real a*real a^4 by ring]; gcongr
  have two := abs_le.mp two
  have t0 : 0 < t := by
    have : 0 < t*U := by
      rw [q]
      have : 0 < real a^4 := by positivity
      norm_num at p6; linarith [two.1]
    exact (mul_pos_iff_of_pos_right U0).mp this
  have t1 : t < 1 := by
    have b : t*U ≤ 1/2^46*(real a*real a)/20 := by
      rw [q]
      have : real a^4 ≤ 1/2^46*(real a*real a) := by rw [p4]; gcongr
      have : 0 < real a^4 := by positivity
      norm_num at p6; linarith [two.2]
    have c : 1/2^46*(real a*real a)/20 ≤ 4/10*U := by
      rw [show real a*real a = 2*(S*U) by linarith]
      calc 1/2^46*(2*((S:ℝ)*U))/20 ≤ 1/2^46*(2*(2^48*U))/20 := by gcongr
        _ = 4/10*U := by norm_num; ring
    have : t*U < 1*U := by linarith
    exact lt_of_mul_lt_mul_right this U0.le
  rw [value]
  refine same_side U0 s1 lat (by rw [abs_of_pos t0]; exact t1) ?_ ?_ N
  · -- The computed correction is below one unit.
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^103 by positivity), div_lt_one (by positivity), ← cast]
    rcases (by omega : e < 65 ∨ (65 ≤ e ∧ e < 101) ∨ 101 ≤ e) with c | ⟨c, c'⟩ | c
    · exact_mod_cast c1 c
    · rw [c2 c c']; norm_num
    · have w := abs_le.mp (cast_within (c3 c))
      push_cast at w
      rw [ra] at w
      have z : real a*real a*((S:ℝ)/2^46)/12 ≤ 1/2^46*(2^48/2^46)/12 := by gcongr
      have z0 : 0 ≤ real a*real a*((S:ℝ)/2^46)/12 := by positivity
      rw [cast, abs_lt]
      norm_num at w z ⊢
      constructor <;> linarith [w.1, w.2]
  · by_cases c : e < 65
    · right; exact ties (by omega)
    · left
      refine ⟨t0, div_pos ?_ (by positivity)⟩
      by_cases c' : e < 101
      · rw [c2 (by omega) c']; norm_num
      · have w := abs_le.mp (cast_within (c3 (by omega)))
        push_cast at w
        rw [ra] at w
        have z0 : 0 < real a*real a*((S:ℝ)/2^46)/12 := by positivity
        norm_num at w
        have : 0 < (d:ℝ)/713623846352979940529142984724747568191373312 := by linarith [w.1]
        by_contra n
        have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp n)
          (show (0:ℝ) ≤ 713623846352979940529142984724747568191373312 by norm_num)
        linarith

set_option exponentiation.threshold 600 in
/-- The computed square with its correction, in the units of `small_word`. -/
theorem corrected {X : ℝ} {S T e : ℕ} {d : ℤ} (square : X*X/2 = (S:ℝ)*(2^(2*e)/2^301)) (x26 : X*X ≤ 1/2^26)
    (two : |cosh X - 1 - (X^2/2 + X^4/24)| ≤ X^6/600)
    (unit : (2:ℝ)^0/2^(255-2*e)/2^149*2^103 = 2^(2*e)/2^301) (sum : (T:ℤ) = ((S*2^103 : ℕ) : ℤ) + d)
    (w : |(d:ℝ)/2^149 - X*X*((S:ℝ)/2^46)/12| ≤ 46/10/2^24*(X*X*((S:ℝ)/2^46)/12)) :
    |(T:ℝ)/2^149*(2^0/2^(255-2*e)) - (cosh X - 1)| ≤ 0.3853/2^25*X^4 := by
  have p4 : 0 ≤ X^4 := by positivity
  have p6 : X^6 ≤ 1/2^26*X^4 := by rw [show X^6 = X*X*X^4 by ring]; gcongr
  have sumR : (T:ℝ) = S*2^103 + d := by exact_mod_cast sum
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2^(2*e)/2^301 := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  rw [← hU] at square unit
  generalize (2:ℝ)^0/2^(255-2*e) = u at *
  have hT : (T:ℝ)/2^149*u = X*X/2 + (d:ℝ)/2^149*(2^46*U) := by rw [sumR, square, ← unit]; ring
  have q : X*X*((S:ℝ)/2^46)/12*(2^46*U) = X^4/24 := by
    rw [show X^4/24 = X*X/12*(X*X/2) by ring, square]; ring
  have scaled : |(d:ℝ)/2^149*(2^46*U) - X^4/24| ≤ 46/10/2^24*(X^4/24) := by
    rw [← q, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^46*U by positivity)]
    calc _ ≤ 46/10/2^24*(X*X*((S:ℝ)/2^46)/12)*(2^46*U) := mul_le_mul_of_nonneg_right w (by positivity)
      _ = _ := by ring
  have A := abs_le.mp scaled
  have B := abs_le.mp two
  rw [hT, abs_le]
  constructor <;> linarith [A.1, A.2, B.1, B.2, show X^2 = X*X by ring]

set_option exponentiation.threshold 600 in
/-- `2^-23 ≤ a < 2^-13`: the correction `x^4/24` is computed with a relative error of `4.6/2^24`. -/
theorem low_rounds {a : W} (low' : a.toNat < 2^31) (h1 : 0x34000000 ≤ a.toNat) (h2 : a.toNat < 0x39000000)
    (soft : a ∉ hardWords) (o : outcome a = low a) : Nearest (cosh (real a) - 1) (low a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, v, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low'] at hg hs
  have hX := word_real (by omega) v
  obtain ⟨-, Z1, Z2⟩ := positive hX (by omega) (by omega)
  obtain ⟨pos, square, up⟩ := small_word low' (by omega) h2
  have x13 : real a ≤ 1/2^13 := power_bound up (by omega)
  obtain ⟨T, d, sum, code, -, -, c3⟩ := low_code (a := a) (by omega) (by omega)
  have N := nearest_code code
  have two := two_terms (X := real a) (by rw [abs_of_pos pos]; exact x13.trans (by norm_num))
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  have w' := c3 (by omega)
  generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at square sum w'
  have w' := cast_within w'
  push_cast at w'
  rw [ra] at w'
  rw [← o] at N ⊢
  have x26 : real a*real a ≤ 1/2^26 := by
    calc _ ≤ 1/2^13*(1/2^13 : ℝ) := by gcongr
      _ = _ := by norm_num
  have err := corrected square x26 two (unit_split (e := a.toNat/2^23) (by omega)) sum w'
  refine of_patch (by omega) (by omega) (by omega) (by omega) v w soft N err ?_ ?_
  · rw [ite_eq_right (by omega)]
    have G : (0:ℝ) < 2^g := by positivity
    have x4 : real a^4 ≤ (2^24/2^g)^4 := by gcongr
    have x24 : 1/2^23 ≤ real a := by
      refine le_trans ?_ Z1
      rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have x3 : real a^3 ≤ 2^23*real a^4 := by
      rw [show 2^23*real a^4 = (2^23*real a)*real a^3 by ring]
      refine le_mul_of_one_le_left (by positivity) ?_
      calc (1:ℝ) = 2^23*(1/2^23) := by norm_num
        _ ≤ _ := by gcongr
    have p4 : 0 < real a^4 := by positivity
    generalize ((2:ℝ)^24/2^g)^4 = Z at *
    norm_num at x3 ⊢; linarith
  · have x4 : real a^4 ≤ 1/2^26*(real a*real a) := by
      rw [show real a^4 = real a*real a*(real a*real a) by ring]; gcongr
    have : 0 < real a*real a := by positivity
    clear * - x4 this
    norm_num at x4 ⊢; linarith

/-- `2^-13 ≤ a < 1/4`. -/
theorem patch_rounds {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (g1 : 26 ≤ g) (g2 : g ≤ 36) (s1 : 2^23 ≤ s)
    (s2 : s < 2^24) (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (o : outcome a = near a) : Nearest (cosh (real a) - 1) (near a) := by
  have hX := word_real (by omega) e
  obtain ⟨pos, Z1, Z2⟩ := positive hX s1 s2.le
  have G : (0:ℝ) < 2^g := by positivity
  have quarter : (2:ℝ)^24/2^g ≤ 1/4 := by
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have size : (val a).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^136 ≤ (val a).natAbs := by
    rw [size]
    calc 2^136 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hi := size_bound (n := 147) e (by omega) (by omega)
  obtain ⟨V, N, err⟩ := near_value fa lo (hi.trans (by norm_num)) pos (by linarith)
  have E : ((tailError a : ℚ) : ℝ) = 2.97 := by unfold tailError; rw [ite_eq_left hi]; norm_num
  rw [E, show (7.42:ℝ) + 2.97 = 10.39 by norm_num] at err
  rw [← o] at N ⊢
  have sq0 : 0 < real a*real a := by positivity
  refine of_patch g1 (by omega) s1 s2 e w soft N err ?_ ?_
  · rw [ite_eq_left g2]
    have cube : real a^3 ≤ real a*real a := by
      rw [show real a^3 = real a*(real a*real a) by ring]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have sq : real a*real a ≤ (2^24/2^g)^2 := by rw [← pow_two]; gcongr
    generalize ((2:ℝ)^24/2^g)^2 = Z at *
    norm_num at cube ⊢; linarith
  · norm_num; linarith

/-! Spans. -/

/-- What a span proves about a computed value. -/
theorem of_span {a : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 18 ≤ g) (g2 : g ≤ 25) (s1 : first g ≤ s) (s2 : s < last g)
    (s1' : 2^23 ≤ s) (s2' : s ≤ 2^24)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (N : Nearest V (outcome a))
    (err : |2*V - 2*(cosh (real a) - 1)| ≤ e2) (small : e2 ≤ 2*(cosh (real a) - 1)/2^30)
    (room : ∀ K : ℤ, 2*(cosh (real a) - 1) ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) →
      3.6*(exp (real a) + exp (-real a)) + 2^50*e2 < 0.988*rate g K*exp (real a)) :
    Nearest (cosh (real a) - 1) (outcome a) := by
  have hX := word_real (by omega) e
  obtain ⟨pos, Z1, Z2⟩ := positive hX s1' s2'
  have x40 : real a ≤ 40 := by
    by_cases c : g = 18
    · subst c
      have : (s:ℝ) ≤ ((36*2^18 : ℤ) : ℝ) := by exact_mod_cast (show s ≤ 36*2^18 by simpa [last] using s2.le)
      rw [← hX] at this
      norm_num at this; linarith
    · refine Z2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc (2:ℝ)^24 ≤ 40*2^19 := by norm_num
        _ ≤ _ := by gcongr <;> [norm_num; omega]
  have ax : |real a| ≤ 40 := by rw [abs_of_pos pos]; exact x40
  have sq := above_square pos.le
  have sq0 : 0 < real a*real a := by positivity
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans small)).1
    norm_num at this; linarith
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span g1 g2 s1 s2
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits Span.ok AsIf.Expm1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, rpos⟩, rmix⟩, ⟨ok, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have rmix : r.mix = twice := rmix
  rw [← twice_half, ← rmix]
  have hX' := hX
  rw [← rg] at hX'
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    exact point_nearest hX' (ax.trans (by norm_num)) V0 (Or.inl ⟨V0, N⟩) p
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
    (by rw [rmix]; exact twice_climb (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast rpos.le
                                         positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have two : mixAt r.mix (real a) = 2*(cosh (real a) - 1) := by rw [rmix, twice_cosh]
  have wide := room r.K (by rw [← two]; exact b2)
  have := span_nearest (j := 1) (W := 2*V) (e2 := e2) ax ok swept rlo rhi sk
    (by
      unfold Span.step
      rw [← hX, rg, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
      push_cast; field_simp)
    le_rfl K0 b1 b2 (by rw [two]; exact err)
    (by
      rw [rmix, twice_weights.1, twice_weights.2, r1, r2, rg]
      rw [show 0.9/2^48*(1*exp (real a) + 1*exp (-real a)) + e2 =
        (3.6*(exp (real a) + exp (-real a)) + 2^50*e2)/2^50 by norm_num; ring]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      push_cast; linarith)
    (by
      have b2' : mixAt r.mix (real a) ≤ 2^r.K*4 := b2.trans (by gcongr; norm_num)
      rw [two] at b2'
      calc e2 ≤ 2*(cosh (real a) - 1)/2^30 := small
        _ ≤ 2^r.K*4/2^30 := by gcongr
        _ = _ := by ring)
    (by rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]; exact N)
  rwa [pow_one] at this

/-- `1/4 ≤ a ≤ 1/2`: the polynomial, and a span. -/
theorem span_rounds {a : W} (fa : finite a) {s : ℤ} (s1 : 2^23 ≤ s) (s2 : s ≤ 2^24) (e : val a = s*2^124)
    (w : wordOf 25 s = a) (soft : a ∉ hardWords) (o : outcome a = near a) :
    Nearest (cosh (real a) - 1) (near a) := by
  have hX := word_real (g := 25) (by omega) e
  obtain ⟨pos, Z1, Z2⟩ := positive hX s1 s2
  norm_num at Z1 Z2
  have size : (val a).natAbs = s.natAbs*2^124 := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨V, N, err⟩ := near_value fa (by omega) (by omega) pos (by linarith)
  have E : ((tailError a : ℚ) : ℝ) ≤ 31.25 := by
    have : tailError a ≤ 3125/100 := by unfold tailError; split <;> norm_num
    have : ((tailError a : ℚ) : ℝ) ≤ ((3125/100 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have err : |V - (cosh (real a) - 1)| ≤ 38.67/2^48*(real a*real a) := by
    refine err.trans ?_
    have : 7.42 + ((tailError a : ℚ) : ℝ) ≤ 38.67 := by linarith
    gcongr
  have sq := above_square pos.le
  have sq0 : 0 < real a*real a := by positivity
  rw [← o] at N ⊢
  refine of_span (g := 25) (e2 := 2*(38.67/2^48*(real a*real a))) (by omega) le_rfl (by unfold first; simpa using s1)
    (by unfold last; simp; omega) s1 s2 e w soft N
    (by rw [← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr) (by norm_num; linarith) fun K _ => ?_
  rw [show rate 25 K = 53 from rfl]
  have a1 : 1 + real a + real a^2/2 + real a^3/6 ≤ exp (real a) := by
    have := Real.sum_le_exp_of_nonneg pos.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
  have a2 : exp (-real a) ≤ 1 - real a + real a^2/2 := by
    have b : exp (-real a)*(1 + real a + real a^2/2) ≤ 1 := by
      calc _ ≤ exp (-real a)*exp (real a) := by gcongr; exact quadratic_le_exp_of_nonneg pos.le
        _ = 1 := by rw [mul_comm, inverse_exp]
    have c : (1:ℝ) ≤ (1 - real a + real a^2/2)*(1 + real a + real a^2/2) := by
      have : (1 - real a + real a^2/2)*(1 + real a + real a^2/2) = 1 + real a^4/4 := by ring
      rw [this]; linarith [show 0 ≤ real a^4 by positivity]
    exact le_of_mul_le_mul_right (b.trans c) (by positivity)
  have half : 0 ≤ 1/2 - real a := by linarith
  have c1 := mul_nonneg half (show 0 ≤ 286.778*real a + 84.93 by positivity)
  have c2 := mul_nonneg (sq_nonneg (real a - 1/2)) (show 0 ≤ real a + 1 by positivity)
  generalize exp (real a) = E at *
  generalize exp (-real a) = M at *
  generalize real a = x at *
  norm_num at a1 a2 c1 c2 ⊢
  ring_nf at a1 a2 c1 c2 ⊢
  linarith

/-! From `1/2` on: two exponentials of `±a/2`. -/

theorem scaled_word {t : ℝ} {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (h1 : 0.35 ≤ real v.hi) (h2 : real v.hi ≤ 2.1)
    (hk : k.toInt.natAbs ≤ 250) (ht : t = realPair (asif_df_mul v v)) :
    |t - realPair v*realPair v| ≤ 6.03*(real v.hi*real v.hi)/2^48 ∧ 0.1 ≤ t ∧
      Rounds (t*(2:ℝ)^(2*k.toInt - 1)) (squared v k) := by
  obtain ⟨h, l⟩ := v
  dsimp only at *
  have rh : ((Real32.rv h : ℚ) : ℝ) = real h := real_rv _
  have rl : ((Real32.rv l : ℚ) : ℝ) = real l := real_rv _
  have near := square_near p
    (by have : ((1/5 : ℚ) : ℝ) ≤ (Real32.rv h : ℚ) := by rw [rh]; push_cast; linarith
        exact_mod_cast this)
    (by have : ((Real32.rv h : ℚ) : ℝ) ≤ ((3 : ℚ) : ℝ) := by rw [rh]; push_cast; linarith
        exact_mod_cast this)
  dsimp only at near
  obtain ⟨q, near⟩ := near
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, rh, rl] at near
  have near : |t - realPair ⟨h, l⟩*realPair ⟨h, l⟩| ≤ 6.03*(real h*real h)/2^48 := by
    rw [ht]; unfold realPair; norm_num at near ⊢; exact near
  have hl := abs_le.mp (pair_ratio p)
  rw [abs_of_pos (by linarith)] at hl
  have r1 : 0.34 ≤ realPair ⟨h, l⟩ := by unfold realPair; norm_num at hl h1 ⊢; linarith [hl.1]
  have r2 : realPair ⟨h, l⟩ ≤ 2.2 := by unfold realPair; norm_num at hl h2 ⊢; linarith [hl.2]
  have s1 : (0.34:ℝ)*0.34 ≤ realPair ⟨h, l⟩*realPair ⟨h, l⟩ := by gcongr
  have s2 : realPair ⟨h, l⟩*realPair ⟨h, l⟩ ≤ 2.2*2.2 := by gcongr
  have s3 : real h*real h ≤ 2.1*2.1 := by gcongr
  have n := abs_le.mp near
  have t1 : 0.1 ≤ t := by norm_num at n s1 s3 ⊢; linarith [n.1]
  have t2 : t ≤ 5 := by norm_num at n s2 s3 ⊢; linarith [n.2]
  refine ⟨near, t1, ?_⟩
  have tk := toInt_twice (k := k) (by omega) (by omega)
  unfold squared
  rw [ht] at t1 t2 ⊢
  rw [← tk]
  exact scale_rounds q (by rw [abs_of_nonneg (by linarith)]; exact t1)
    (by rw [abs_of_nonneg (by linarith)]; exact t2.trans (by norm_num)) (by rw [tk]; omega)

/-- The half argument. -/
theorem half_real {a : W} (fa : finite a) (lo : 1/2 ≤ real a) : finite (fmul 0x3f000000#32 a) ∧
    real (fmul 0x3f000000#32 a) = real a/2 ∧ 2*(val (fmul 0x3f000000#32 a)).natAbs = (val a).natAbs := by
  have b : 2^30 ≤ (val a).natAbs := by
    have : (1/2:ℝ)*2^149 ≤ val a := by unfold real at lo; rwa [le_div_iff₀ (by positivity)] at lo
    have : ((2^148 : ℤ) : ℝ) ≤ val a := by push_cast; norm_num at this ⊢; linarith
    have : (2^148 : ℤ) ≤ val a := by exact_mod_cast this
    omega
  obtain ⟨f, v⟩ := half_word fa b
  refine ⟨f, ?_, by omega⟩
  unfold real
  rw [← v]; push_cast; ring

theorem two_power (n : ℤ) : (2:ℝ)^n = exp (log 2*n) := by rw [exp_mul, exp_log (by norm_num), rpow_intCast]

/-- The exponent of the core for `|Y| ≤ 64`. -/
theorem core_range {Y : ℝ} {k : ℤ} (hY : |Y| ≤ 64) (low : 0.98 ≤ exp Y*(2:ℝ)^(-k)) (high : exp Y*(2:ℝ)^(-k) ≤ 2.02) :
    k.natAbs ≤ 130 := by
  have l := ln2_bounds
  have y := abs_le.mp hY
  rw [two_power, ← exp_add] at low high
  by_contra n
  rcases (by omega : 131 ≤ k ∨ k ≤ -131) with c | c
  · have c : (131:ℝ) ≤ k := by exact_mod_cast c
    have a : log 2*((-k : ℤ) : ℝ) ≤ -(0.6931*131) := by push_cast; nlinarith [l.1]
    have b : exp (Y + log 2*((-k : ℤ) : ℝ)) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have d : exp (-1) ≤ 1/2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
    linarith
  · have c : (k:ℝ) ≤ -131 := by exact_mod_cast c
    have a : 0.6931*131 ≤ log 2*((-k : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    linarith [add_one_le_exp (Y + log 2*((-k : ℤ) : ℝ))]

/-- **The computed value from 36 on**, where `e^-a` and 2 are left out. -/
theorem top_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(150+e))
    (lo : 1/2 ≤ real a) (hi : real a ≤ 128) :
    ∃ V : ℝ, Rounds (V/2) (Coshm1.top a) ∧ 0 < V ∧
      |V - exp (real a)| ≤ (2.001*(17 + 5*2^e) + 6.1)/2^48*exp (real a) := by
  obtain ⟨fh, rh, vh⟩ := half_real fa lo
  have C := computed fh he (by
    have : 2^(150+e) = 2*2^(149+e) := by rw [show 150+e = 149+e+1 by ring, pow_succ]; ring
    omega)
  rw [rh] at C
  unfold Coshm1.top Coshm1.up core
  generalize asif_exp_df_scaled ⟨fmul 0x3f000000#32 a, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have ks := core_range (by rw [abs_of_nonneg (by linarith)]; linarith) low high
  obtain ⟨t, ht⟩ : ∃ t, t = realPair (asif_df_mul v v) := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := scaled_word (k := k) pair (by norm_num at w1 ⊢; linarith) (by norm_num at w2 ⊢; linarith)
    (by omega) ht
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2:ℝ)^k.toInt := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = exp (real a/2)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hα] at err low high
  have whole : exp (real a) = α*α*(N*N) := by
    have : (2:ℝ)^(-k.toInt)*N = 1 := by rw [hN, ← zpow_add₀ (by norm_num)]; simp
    have e : exp (real a) = exp (real a/2)*exp (real a/2) := by rw [← exp_add]; congr 1; ring
    rw [hα, e]; linear_combination -(exp (real a/2)*exp (real a/2))*(1 + (2:ℝ)^(-k.toInt)*N)*this
  have V2 : t*(2:ℝ)^(2*k.toInt - 1) = t*(N*N)/2 := by
    rw [zpow_sub₀ (by norm_num), two_mul, zpow_add₀ (by norm_num), ← hN, zpow_one]; ring
  refine ⟨t*(N*N), by rw [← V2]; exact n3, by positivity, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^e)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err q1
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have A0 : 0 < α := by linarith
  have qa : q*α ≤ 1/2^38*α := by gcongr
  have er := abs_le.mp err
  have H : real v.hi ≤ 1.0001*α := by
    have := abs_le.mp w3
    norm_num at this qa ⊢; linarith [this.1, er.2]
  have H0 : 0 ≤ real v.hi := by linarith
  have h2 : real v.hi*real v.hi ≤ 1.0003*(α*α) := by
    calc _ ≤ 1.0001*α*(1.0001*α) := by gcongr
      _ = 1.00020001*(α*α) := by ring
      _ ≤ _ := by gcongr; norm_num
  have sq : |realPair v*realPair v - α*α| ≤ 2.0001*q*(α*α) := by
    rw [show realPair v*realPair v - α*α = (realPair v - α)*(realPair v + α) by ring, abs_mul]
    have s : |realPair v + α| ≤ 2.0001*α := by
      norm_num at qa
      rw [abs_le]; constructor <;> norm_num <;> linarith [er.1, er.2]
    calc _ ≤ q*α*(2.0001*α) := by gcongr
      _ = _ := by ring
  have total : |t - α*α| ≤ (2.001*(17 + 5*2^e) + 6.1)/2^48*(α*α) := by
    rw [show t - α*α = (t - realPair v*realPair v) + (realPair v*realPair v - α*α) by ring]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ 6.03*(1.0003*(α*α))/2^48 + 2.0001*q*(α*α) := by
          gcongr
          exact n1.trans (by gcongr)
      _ = (2.0001*(17 + 5*2^e) + 6.031809)/2^48*(α*α) := by rw [hq]; ring
      _ ≤ _ := by gcongr <;> norm_num
  rw [whole, ← sub_mul, abs_mul, abs_of_pos (show 0 < N*N by positivity)]
  calc _ ≤ (2.001*(17 + 5*2^e) + 6.1)/2^48*(α*α)*(N*N) := by gcongr
    _ = _ := by ring

/-- The exponents of the two cores for `1/2 ≤ x ≤ 36`. -/
theorem both_range {X : ℝ} {k j : ℤ} (lo : 1/2 ≤ X) (hi : X ≤ 36) (low : 0.98 ≤ exp (X/2)*(2:ℝ)^(-k))
    (high : exp (X/2)*(2:ℝ)^(-k) ≤ 2.02) (low' : 0.98 ≤ exp (-(X/2))*(2:ℝ)^(-j))
    (high' : exp (-(X/2))*(2:ℝ)^(-j) ≤ 2.02) : 0 ≤ k ∧ k ≤ 25 ∧ -27 ≤ j ∧ j ≤ -1 := by
  have l := ln2_bounds
  rw [two_power, ← exp_add] at low high low' high'
  -- `e^-y ≤ 1/(1+y)`.
  have small {y : ℝ} (h : 0.0206 ≤ y) : exp (-y) < 0.98 := by
    have a := add_one_le_exp y
    have b : exp (-y)*exp y = 1 := by rw [mul_comm, inverse_exp]
    have c := exp_pos (-y)
    have d : exp (-y)*1.0206 ≤ 1 := by rw [← b]; gcongr; linarith
    norm_num at d ⊢; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra n
  · have c : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have a : X/2 + 0.6931 ≤ X/2 + log 2*((-k : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    have b := quadratic_le_exp_of_nonneg (show 0 ≤ X/2 + log 2*((-k : ℤ) : ℝ) by linarith)
    have d : (0.9431:ℝ)^2 ≤ (X/2 + log 2*((-k : ℤ) : ℝ))^2 := by gcongr; linarith
    clear c n
    generalize X/2 + log 2*((-k : ℤ) : ℝ) = Y at a b d high
    linarith
  · have c : (26:ℝ) ≤ k := by exact_mod_cast (by omega : 26 ≤ k)
    have a : 0.0206 ≤ -(X/2 + log 2*((-k : ℤ) : ℝ)) := by push_cast; nlinarith [l.1]
    have b := small a
    rw [neg_neg] at b
    linarith
  · have c : (j:ℝ) ≤ -28 := by exact_mod_cast (by omega : j ≤ -28)
    have a : 1.4 ≤ -(X/2) + log 2*((-j : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    linarith [add_one_le_exp (-(X/2) + log 2*((-j : ℤ) : ℝ))]
  · have c : (0:ℝ) ≤ j := by exact_mod_cast (by omega : 0 ≤ j)
    have a : 0.0206 ≤ -(-(X/2) + log 2*((-j : ℤ) : ℝ)) := by push_cast; nlinarith [l.1]
    have b := small a
    rw [neg_neg] at b
    linarith

set_option maxHeartbeats 1600000 in
/-- **The computed value for `1/2 ≤ a ≤ 36`.** -/
theorem middle_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(150+e))
    (lo : 1/2 ≤ real a) (hi : real a ≤ 36) :
    ∃ V : ℝ, Rounds (V/2) (middle a) ∧ 0 < V ∧
      |V - 2*(cosh (real a) - 1)| ≤ (2.001*(17 + 5*2^e)*(exp (real a) - exp (-real a)) + 6.1*(exp (real a) - 1) +
        6.1*(exp (real a) - 2 + exp (-real a)))/2^48 := by
  obtain ⟨fh, rh, vh⟩ := half_real fa lo
  have size : (val (fmul 0x3f000000#32 a)).natAbs ≤ 2^(149+e) := by
    have : 2^(150+e) = 2*2^(149+e) := by rw [show 150+e = 149+e+1 by ring, pow_succ]; ring
    omega
  have C := computed fh he size
  have fn : finite (fneg (fmul 0x3f000000#32 a)) := finite_neg fh
  have rn : real (fneg (fmul 0x3f000000#32 a)) = -(real a/2) := by
    rw [← rh]; unfold real
    rw [show val (fneg (fmul 0x3f000000#32 a)) = -val (fmul 0x3f000000#32 a) from neg_val _]; push_cast; ring
  have C' := computed fn he (by
    rw [show val (fneg (fmul 0x3f000000#32 a)) = -val (fmul 0x3f000000#32 a) from neg_val _, Int.natAbs_neg]
    exact size)
  rw [rh] at C
  rw [rn] at C'
  unfold middle Coshm1.up Coshm1.down core
  generalize asif_exp_df_scaled ⟨fmul 0x3f000000#32 a, 0#32⟩ = r at *
  generalize asif_exp_df_scaled ⟨fneg (fmul 0x3f000000#32 a), 0#32⟩ = r' at *
  obtain ⟨v, k⟩ := r
  obtain ⟨w, j⟩ := r'
  dsimp only at *
  obtain ⟨v1, v2, v3, v4⟩ := core_words C
  obtain ⟨w1, w2, w3, w4⟩ := core_words C'
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  obtain ⟨pair', small', -, err', low', high'⟩ := C'
  obtain ⟨k0, k1, j0, j1⟩ := both_range lo hi low high low' high'
  have kj : (j - k).toInt = j.toInt - k.toInt := by
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;> omega
  -- `P = 2^(j-k)` as a rational number.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = k.toInt - j.toInt := ⟨(k.toInt - j.toInt).toNat, by omega⟩
  have en : (-(j - k).toInt).toNat = n := by rw [kj]; omega
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1/2^n := ⟨_, rfl⟩
  have cP : (P:ℝ) = (2:ℝ)^(j.toInt - k.toInt) := by
    rw [hP, show j.toInt - k.toInt = -(n:ℤ) by omega, zpow_neg, zpow_natCast]; push_cast; rw [one_div]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2:ℝ)^k.toInt := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = exp (real a/2)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = exp (-(real a/2))*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have P0 : (0:ℝ) < P := by rw [cP]; positivity
  have back : exp (-(real a/2))*(2:ℝ)^(-j.toInt)*P = β := by
    rw [cP, hβ, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [← hα] at err low high
  -- The three products of the exponentials.
  have inv : (2:ℝ)^(-k.toInt)*N = 1 := by rw [hN, ← zpow_add₀ (by norm_num)]; simp
  have aa : exp (real a) = α*α*(N*N) := by
    have e : exp (real a) = exp (real a/2)*exp (real a/2) := by rw [← exp_add]; congr 1; ring
    rw [hα, e]; linear_combination -(exp (real a/2)*exp (real a/2))*(1 + (2:ℝ)^(-k.toInt)*N)*inv
  have bb : exp (-real a) = β*β*(N*N) := by
    have e : exp (-real a) = exp (-(real a/2))*exp (-(real a/2)) := by rw [← exp_add]; congr 1; ring
    rw [hβ, e]; linear_combination -(exp (-(real a/2))*exp (-(real a/2)))*(1 + (2:ℝ)^(-k.toInt)*N)*inv
  have ab : 1 = α*β*(N*N) := by
    have e := inverse_exp (real a/2)
    rw [hα, hβ]
    linear_combination -(exp (real a/2)*exp (-(real a/2)))*(1 + (2:ℝ)^(-k.toInt)*N)*inv - e
  have A0 : 0 < α := by linarith
  have B0 : 0 < β := by rw [hβ]; positivity
  -- `e^-a ≤ 0.62`.
  have ratio : β ≤ 0.62*α := by
    have m : exp (-real a) ≤ 0.62 := by
      have a1 := quadratic_le_exp_of_nonneg (show 0 ≤ real a by linarith)
      have a2 : (1.62:ℝ) ≤ exp (real a) := by nlinarith
      have a3 := inverse_exp (real a)
      have a4 := exp_pos (-real a)
      nlinarith
    have : β = exp (-real a)*α := by
      rw [hα, hβ, ← mul_assoc, ← exp_add]; congr 2; ring
    rw [this]; gcongr
  have rv1 : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rv2 : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have rw1 : ((Real32.rv w.hi : ℚ) : ℝ) = real w.hi := real_rv _
  have rw2 : ((Real32.rv w.lo : ℚ) : ℝ) = real w.lo := real_rv _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^e)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err err' q1
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have er := abs_le.mp err
  have qa : q*α ≤ 1/2^38*α := by gcongr
  have qb : q*β ≤ 1/2^38*β := by gcongr
  have H : real v.hi ≤ 1.0001*α := by
    have := abs_le.mp v3
    norm_num at this qa ⊢; linarith [this.1, er.2]
  have errP : |realPair w*P - β| ≤ q*β := by
    rw [← back, ← sub_mul, abs_mul, abs_of_pos P0, ← mul_assoc]
    gcongr
  have erP := abs_le.mp errP
  have room : real w.hi*P ≤ 0.7*real v.hi := by
    have a1 : real w.hi*P ≤ 1.0001*(realPair w*P) := by
      rw [← mul_assoc]; gcongr
      have := abs_le.mp w3
      norm_num at this ⊢; linarith [this.1]
    have a2 : 0.9999*α ≤ real v.hi := by
      have := abs_le.mp v3
      norm_num at this qa ⊢; linarith [this.2, er.1]
    norm_num at qb a1 a2 ratio ⊢; linarith [erP.2]
  have cast_le {x : ℚ} {y : ℚ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have near := minus_near (k := j - k) (P := P) pair pair' (by omega) (by omega)
    (cast_le (by rw [rv1]; push_cast; norm_num at v1 ⊢; linarith)) (cast_le (by rw [rv1]; push_cast; norm_num at v2 ⊢; linarith))
    (cast_le (by rw [rw1]; push_cast; norm_num at w1 ⊢; linarith)) (cast_le (by rw [rw1]; push_cast; norm_num at w2 ⊢; linarith))
    (by rw [en, hP]; field_simp) (cast_le (by push_cast; rw [rv1, rw1]; norm_num at room ⊢; linarith))
  obtain ⟨sp, near⟩ := near
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, rv1, rv2, rw1, rw2] at near
  have near : |realPair (minus v w (j-k)) - (realPair v - realPair w*P)| ≤ 3.0404*α/2^48 := by
    refine le_trans (le_of_eq (by unfold realPair; rfl)) (near.trans ?_)
    calc _ ≤ 304/100*(1.0001*α)/2^48 := by gcongr
      _ ≤ _ := by gcongr ?_/2^48; linarith
  generalize minus v w (j-k) = d at *
  have nr := abs_le.mp near
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = α - β := ⟨_, rfl⟩
  have D1 : 0.38*α ≤ Δ := by rw [hΔ]; linarith
  have D2 : Δ ≤ α := by rw [hΔ]; linarith
  have diff : |realPair d - Δ| ≤ q*(α + β) + 3.0404*α/2^48 := by
    rw [show realPair d - Δ = (realPair d - (realPair v - realPair w*P)) + ((realPair v - α) - (realPair w*P - β)) by
      rw [hΔ]; ring]
    refine (abs_add_le _ _).trans ?_
    have := (abs_sub (realPair v - α) (realPair w*P - β))
    linarith
  have tiny : q*(α + β) + 3.0404*α/2^48 ≤ 1/2^35*Δ := by
    norm_num at qa qb D1 ratio ⊢; linarith
  have df := abs_le.mp (diff.trans tiny)
  have hd := abs_le.mp (pair_ratio sp)
  have d0 : 0 < real d.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hd
    have s : realPair d = real d.hi + real d.lo := rfl
    norm_num at hd df D1 low; linarith [hd.2, df.1]
  rw [abs_of_pos d0] at hd
  have s : realPair d = real d.hi + real d.lo := rfl
  have h1 : real d.hi ≤ 1.0001*Δ := by norm_num at hd df ⊢; linarith [hd.1, df.2]
  have h2 : 0.35 ≤ real d.hi := by norm_num at hd df D1 low ⊢; linarith [hd.2, df.1]
  have h3 : real d.hi ≤ 2.1 := by norm_num at h1 high ⊢; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = realPair (asif_df_mul d d) := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := scaled_word (k := k) sp h2 h3 (by omega) ht
  have V2 : t*(2:ℝ)^(2*k.toInt - 1) = t*(N*N)/2 := by
    rw [zpow_sub₀ (by norm_num), two_mul, zpow_add₀ (by norm_num), ← hN, zpow_one]; ring
  refine ⟨t*(N*N), by rw [← V2]; exact n3, by positivity, ?_⟩
  have D0 : 0 < Δ := by linarith
  have sq1 : real d.hi*real d.hi ≤ 1.0003*(Δ*Δ) := by
    calc _ ≤ 1.0001*Δ*(1.0001*Δ) := by gcongr
      _ = 1.00020001*(Δ*Δ) := by ring
      _ ≤ _ := by gcongr; norm_num
  have sq2 : |realPair d*realPair d - Δ*Δ| ≤ (q*(α + β) + 3.0404*α/2^48)*(2.0001*Δ) := by
    rw [show realPair d*realPair d - Δ*Δ = (realPair d - Δ)*(realPair d + Δ) by ring, abs_mul]
    have s : |realPair d + Δ| ≤ 2.0001*Δ := by
      norm_num at df
      rw [abs_le]; constructor <;> norm_num <;> linarith [df.1, df.2]
    gcongr
  have total : |t - Δ*Δ| ≤ (2.001*(17 + 5*2^e)*(α*α - β*β) + 6.1*(α*α - α*β) + 6.1*(Δ*Δ))/2^48 := by
    rw [show t - Δ*Δ = (t - realPair d*realPair d) + (realPair d*realPair d - Δ*Δ) by ring]
    refine (abs_add_le _ _).trans ?_
    have x1 : 0 ≤ α*α - β*β := by
      rw [show α*α - β*β = (α + β)*(α - β) by ring, ← hΔ]; positivity
    have x2 : 0 ≤ α*α - α*β := by rw [show α*α - α*β = α*(α - β) by ring, ← hΔ]; positivity
    calc _ ≤ 6.03*(1.0003*(Δ*Δ))/2^48 + (q*(α + β) + 3.0404*α/2^48)*(2.0001*Δ) :=
          add_le_add (n1.trans (by gcongr)) sq2
      _ = (2.0001*(17 + 5*2^e)*(α*α - β*β) + 6.08110404*(α*α - α*β) + 6.031809*(Δ*Δ))/2^48 := by
          rw [hq, hΔ]; ring
      _ ≤ _ := by gcongr <;> norm_num
  have exact2 : 2*(cosh (real a) - 1) = Δ*Δ*(N*N) := by
    rw [cosh_eq, aa, bb, hΔ]; linear_combination -2*ab
  rw [exact2, ← sub_mul, abs_mul, abs_of_pos (show 0 < N*N by positivity)]
  calc _ ≤ (2.001*(17 + 5*2^e)*(α*α - β*β) + 6.1*(α*α - α*β) + 6.1*(Δ*Δ))/2^48*(N*N) := by gcongr
    _ = _ := by
      rw [show exp (real a) - 2 + exp (-real a) = Δ*Δ*(N*N) by rw [aa, bb, hΔ]; linear_combination -2*ab,
        show exp (real a) - 1 = (α*α - α*β)*(N*N) by rw [aa]; linear_combination -ab, aa, bb]
      ring

/-- `1/2 < a < 36`. -/
theorem middle_rounds {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (g1 : 18 ≤ g) (g2 : g ≤ 24) (s1 : first g ≤ s)
    (s2 : s < last g) (v : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (o : outcome a = middle a) : Nearest (cosh (real a) - 1) (middle a) := by
  have hX := word_real (by omega) v
  have t1 : 2^23 ≤ s := by unfold first at s1; split at s1 <;> omega
  have t2 : s ≤ 2^24 := by unfold last at s2; split at s2 <;> [omega; split at s2 <;> omega]
  obtain ⟨pos, Z1, Z2⟩ := positive hX t1 t2
  have lo : 1/2 ≤ real a := by
    refine le_trans ?_ Z1
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
    calc (2:ℝ)^g ≤ 2^24 := pow_le_pow_right₀ (by norm_num) g2
      _ = _ := by norm_num
  have hi : real a ≤ 36 := by
    by_cases c : g = 18
    · subst c
      have : (s:ℝ) ≤ ((36*2^18 : ℤ) : ℝ) := by exact_mod_cast (show s ≤ 36*2^18 by simpa [last] using s2.le)
      rw [← hX] at this
      norm_num at this; linarith
    · refine Z2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc (2:ℝ)^24 ≤ 36*2^19 := by norm_num
        _ ≤ _ := by gcongr <;> [norm_num; omega]
  have size : (val a).natAbs ≤ 2^(150+(23-g)) := by
    have := size_bound (n := 149 + (24-g)) v (by omega) (by omega)
    exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨V, N, V0, err⟩ := middle_value fa (by omega) size lo hi
  have p1 : (1:ℝ) ≤ 2^(23-g) := one_le_pow₀ (by norm_num)
  have p2 : (2:ℝ)^(23-g) ≤ 32 := by
    calc _ ≤ (2:ℝ)^5 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have E1 := quadratic_le_exp_of_nonneg pos.le
  have M0 := exp_pos (-real a)
  have EM := inverse_exp (real a)
  have E2 : 1.625 ≤ exp (real a) := by nlinarith
  have mix : 2*(cosh (real a) - 1) = exp (real a) - 2 + exp (-real a) := by rw [cosh_eq]; ring
  rw [← o] at N ⊢
  rw [show V = 2*(V/2) by ring] at err
  refine of_span g1 (by omega) s1 s2 t1 t2 v w soft (plain (by positivity) N) err ?_ fun K hK => ?_
  · rw [mix]
    generalize exp (real a) = E at *
    generalize exp (-real a) = M at *
    generalize (2:ℝ)^(23-g) = p at *
    have big : 0.14*E ≤ E - 2 + M := by
      have : 0 ≤ E*(0.86*E + M - 2) := by nlinarith
      have := nonneg_of_mul_nonneg_right this (by linarith)
      linarith
    have M1 : M ≤ 1 := by nlinarith
    calc _ ≤ (2.001*(17 + 5*32)*E + 6.1*E + 6.1*E)/2^48 := by
          gcongr ?_/2^48
          have : 2.001*(17 + 5*p)*(E - M) ≤ 2.001*(17 + 5*32)*E := by
            apply mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
          linarith
      _ ≤ _ := by norm_num; linarith
  · rw [mix] at hK
    rw [show (2:ℝ)^50*((2.001*(17 + 5*2^(23-g))*(exp (real a) - exp (-real a)) + 6.1*(exp (real a) - 1) +
        6.1*(exp (real a) - 2 + exp (-real a)))/2^48) = 4*(2.001*(17 + 5*2^(23-g))*(exp (real a) - exp (-real a)) +
        6.1*(exp (real a) - 1) + 6.1*(exp (real a) - 2 + exp (-real a))) by norm_num; ring]
    by_cases c : g = 24
    · subst c
      generalize exp (real a) = E at *
      generalize exp (-real a) = M at *
      norm_num [rate]
      split_ifs with h1 h2
      · subst h1
        norm_num at hK
        have top : E ≤ 2.001 := by
          by_contra n
          nlinarith [mul_nonneg (show 0 ≤ E - 2.001 by linarith) (show 0 ≤ E - 0.499 by linarith)]
        have : 0.499 ≤ M := by nlinarith
        norm_num at *; linarith
      · subst h2
        norm_num at hK
        have M3 : 0.3 ≤ M := by nlinarith [mul_nonneg (show 0 ≤ 3.001 - E by linarith) M0.le]
        norm_num at *; linarith
      · norm_num at *; linarith
    · have r : (rate g K : ℝ) = 223 + 40*2^(23-g) := by
        unfold rate; rw [ite_eq_right (by omega), ite_eq_right c]; push_cast; ring
      rw [r]
      generalize exp (real a) = E at *
      generalize exp (-real a) = M at *
      generalize (2:ℝ)^(23-g) = p at *
      have h1 := mul_nonneg (show 0 ≤ 32 - p by linarith) (show 0 ≤ E by linarith)
      have h2 := mul_nonneg (show 0 ≤ p - 1 by linarith) M0.le
      norm_num at *; ring_nf at h1 h2 ⊢; linarith

set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
/-- **From 36 on**, with a sweep of `e^a`. -/
theorem run_rounds {a : W} (fa : finite a) {g e : ℕ} {s : ℤ} {r : Exp.Run} (rg : r.g = g) (hg : g ≤ 60)
    (step : r.step = 2^(80-g)) (e7 : e ≤ 7) (rel : r.rel = 194 + 41*2^e) (ok : r.sound = true)
    (swept : r.part 0 r.count = true)
    (points : pointRange ⟨1, 1, -2⟩ 2 hardWords fast r.g r.lo r.hi r.skip 0 r.skip.length = true)
    (lo : r.lo ≤ s) (hi : s < r.hi) (v : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (size : (val a).natAbs ≤ 2^(150+e)) (x36 : 36 ≤ real a) (x128 : real a ≤ 128) (o : outcome a = Coshm1.top a) :
    Nearest (cosh (real a) - 1) (Coshm1.top a) := by
  have hX := word_real hg v
  have ax : |real a| ≤ 128 := by rw [abs_of_nonneg (by linarith)]; exact x128
  obtain ⟨V, N, V0, err⟩ := top_value fa e7 size (by linarith) x128
  have E0 := exp_pos (real a)
  have M0 := exp_pos (-real a)
  have M1 : exp (-real a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [← twice_half]
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk lo hi)
    rw [o, rg] at p
    exact point_nearest hX ax (by positivity) N p
  -- 2 is below `2^-50` of `e^a`.
  have flat : 2^51 ≤ exp (real a) := by
    have l := ln2_bounds
    have a : (2:ℝ)^51 = exp (log 2*(51:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    rw [a]
    exact exp_le_exp.mpr (by push_cast; linarith [l.2])
  obtain ⟨c, c1, c2, far⟩ := Exp.Run.clear ok swept lo hi sk
  obtain ⟨inside, hY, near⟩ := cell_at ax
    (by rw [← hX, step, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
        push_cast; field_simp) c1 c2
  obtain ⟨F, up, dn⟩ := cell_near inside hY near
  obtain ⟨-, l2, l3⟩ := lead_near c
  have range := fraction_range inside
  have split := exp_split c (real a)
  have Q0 : (0:ℝ) < 2^(c/32) := by positivity
  have f0 : 0 ≤ fraction c (real a) := by linarith
  have K0 : 0 ≤ c/32 := by
    by_contra n
    have p : (2:ℝ)^(c/32) ≤ 2^(0:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have v : fraction c (real a) ≤ 2.1 := range.2.trans (by norm_num)
    have b : exp (real a) ≤ 2^(0:ℤ)*2.1 := by rw [split]; gcongr
    norm_num at b flat; linarith
  have gapK : Exp.gapOf (c/32) = 524 := by unfold Exp.gapOf; omega
  rw [gapK, rel] at far
  have sep (z : ℤ) (hz : z % 2 = 1) : (2:ℝ)^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100)*((194 + 41*2^e)/2^50) ≤
      |2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100*
        ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ)/2^448)) - z*(2^(c/32)/2^24)| := by
    have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at f
    generalize ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = P at *
    generalize (entry (2*(c%32).toNat+1) : ℝ) = T at *
    generalize (2:ℝ)^(c/32) = Q at *
    have h1 : (2:ℝ)^524 = 2^398*(2^100*2^26) := by rw [← pow_add, ← pow_add]
    have h2 : (2:ℝ)^448 = 2^398*2^50 := by rw [← pow_add]
    rw [h1] at f
    rw [h2]
    have B0 : (0:ℝ) < 2^398 := by positivity
    generalize (2:ℝ)^398 = B at *
    have a : Q*(T/2^100*(P/(B*2^50))) - z*(Q/2^24) = Q/(2^100*(B*2^50))*(T*P - z*(B*(2^100*2^26))) := by
      field_simp
    rw [a, abs_mul, abs_of_pos (show 0 < Q/(2^100*(B*2^50)) by positivity)]
    calc _ = Q/(2^100*(B*2^50))*(T*((194 + 41*2^e)*B)) := by field_simp
      _ ≤ _ := by gcongr
  have pM : (0:ℝ) < 2^e := by positivity
  have pT : (2:ℝ)^e ≤ 128 := by
    calc _ ≤ (2:ℝ)^7 := pow_le_pow_right₀ (by norm_num) e7
      _ = _ := by norm_num
  rw [twice_exp, show exp (real a) + exp (-real a) - 2 = exp (real a) + (exp (-real a) - 2) by ring]
  have side : |exp (-real a) - 2| ≤ exp (real a)/2^50 := by
    rw [le_div_iff₀ (by positivity), abs_of_nonpos (by linarith)]
    norm_num at flat ⊢; linarith
  have side' := abs_le.mp side
  have T0 : 0 < (entry (2*(c%32).toNat+1) : ℝ)/2^100 := by linarith
  rw [split] at err side side' ⊢
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = T at *
  generalize ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^448 = P at *
  generalize fraction c (real a) = V' at *
  generalize exp (-real a) - 2 = m at *
  generalize (2:ℝ)^e = p at *
  have b1 : (2:ℝ)^(c/32)*(1 - 1/2^28) ≤ 2^(c/32)*V' := by gcongr; exact range.1
  have b2 : (2:ℝ)^(c/32)*V' ≤ 2^(c/32)*(2*(1 + 1/2^27)) := by gcongr; exact range.2
  have := transfer (j := 1) (K := c/32) (F := 2^(c/32)*V' + m) (W := V) (P := 2^(c/32)*(T*P))
    (e1 := 2^(c/32)*T*(5/2^50)) (e2 := ((2.001*(17 + 5*p) + 6.1)/2^48 + 1/2^50)*(2^(c/32)*V')) le_rfl (by omega)
    (by norm_num at b1 b2 side' ⊢; linarith) (by norm_num at b1 b2 side' ⊢; linarith)
    (by
      rw [show 2^(c/32)*(T*P) - (2^(c/32)*V' + m) = -(2^(c/32)*(V' - T*P)) + -m by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul, abs_of_pos Q0]
      have a : 2^(c/32)*|V' - T*P| ≤ 2^(c/32)*(T*(1.1*(0.75/2^48))) := by gcongr
      have b : 2^(c/32)*V' ≤ 2^(c/32)*(1.0114*T) := by gcongr
      calc _ ≤ 2^(c/32)*(T*(1.1*(0.75/2^48))) + 2^(c/32)*(1.0114*T)/2^50 := by gcongr; linarith
        _ = 2^(c/32)*T*((1.1*0.75*4 + 1.0114)/2^50) := by ring
        _ ≤ _ := by gcongr; norm_num)
    (by
      rw [show V - (2^(c/32)*V' + m) = (V - 2^(c/32)*V') + -m by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      calc _ ≤ (2.001*(17 + 5*p) + 6.1)/2^48*(2^(c/32)*V') + 2^(c/32)*V'/2^50 := by gcongr
        _ = _ := by ring)
    sep
    (by
      have b : 2^(c/32)*V' ≤ 2^(c/32)*(1.0114*T) := by gcongr
      calc _ ≤ 2^(c/32)*T*(5/2^50) + ((2.001*(17 + 5*p) + 6.1)/2^48 + 1/2^50)*(2^(c/32)*(1.0114*T)) := by gcongr
        _ = 2^(c/32)*T*((5 + 1.0114*(4*(2.001*(17 + 5*p) + 6.1) + 1))/2^50) := by ring
        _ < _ := by gcongr ?_*(?_/_); linarith)
    (by
      calc _ ≤ ((2.001*(17 + 5*128) + 6.1)/2^48 + 1/2^50)*((2:ℝ)^(c/32)*(2*(1 + 1/2^27))) := by gcongr
        _ = (2:ℝ)^(c/32)*(((2.001*(17 + 5*128) + 6.1)/2^48 + 1/2^50)*(2*(1 + 1/2^27))) := by ring
        _ ≤ (2:ℝ)^(c/32)*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) Q0.le
        _ = _ := by ring)
    (by rw [pow_one]; exact plain (by positivity) N)
  rwa [pow_one] at this

/-- `36 ≤ a` below the overflow. -/
theorem large_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x42100000 ≤ a.toNat)
    (h2 : a.toNat < 0x42b2d4fe) (soft : a ∉ hardWords) (o : outcome a = Coshm1.top a) :
    Nearest (cosh (real a) - 1) (Coshm1.top a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have hX := word_real (by omega) e
  obtain ⟨-, Z1, Z2⟩ := positive hX (by omega) (by omega)
  obtain ⟨r0, r1, -⟩ : run0 ∈ runs ∧ run1 ∈ runs ∧ True := ⟨by simp [runs], by simp [runs], trivial⟩
  rcases (by omega : g = 18 ∨ g = 17) with c | c <;> subst c
  · obtain ⟨swept, points⟩ := all_runs run0 r0
    have x36 : 36 ≤ real a := by
      have : ((36*2^18 : ℤ) : ℝ) ≤ s := by exact_mod_cast (show 36*2^18 ≤ s by omega)
      rw [← hX] at this; push_cast at this; norm_num at this; linarith
    exact run_rounds fa (g := 18) (r := run0) (e := 5) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) swept points (show (9437184:ℤ) ≤ s by omega) (show s < 16777216 by omega) e w soft
      (size_bound e (by omega) (by omega)) x36 (Z2.trans (by norm_num)) o
  · obtain ⟨swept, points⟩ := all_runs run1 r1
    exact run_rounds fa (g := 17) (r := run1) (e := 6) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) swept points (show (8388608:ℤ) ≤ s by omega) (show s < 11719934 by omega) e w soft
      (size_bound e (by omega) (by omega)) (le_trans (by norm_num) Z1) (Z2.trans (by norm_num)) o

/-- The comparison of two positive words. -/
theorem fle_nat {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    fle a b = decide (a.toNat ≤ b.toNat) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have ca := val_code a
  have cb := val_code b
  rw [Nat.mod_eq_of_lt (by omega)] at ca cb
  have a0 := ca.2.1 (by omega)
  have b0 := cb.2.1 (by omega)
  rw [Bool.eq_iff_iff, fle_iff fa fb, decide_eq_true_eq, ← value_le]
  omega

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (low' : a.toNat < 2^31) (h1 : 0x1a000000 ≤ a.toNat)
    (h2 : a.toNat < 0x42b2d4fe) (soft : a ∉ hardWords) : Nearest (cosh (real a) - 1) (outcome a) := by
  by_cases l : a.toNat < 0x39000000
  · have o : outcome a = low a := by unfold outcome; rw [BitVec.ult, decide_eq_true (by exact l), cond_t]
    by_cases l' : a.toNat < 0x34000000
    · rw [o]; exact exact_rounds low' h1 l'
    · rw [o]; exact low_rounds low' (by omega) l soft o
  have o0 : outcome a = cond (fle a 0x3f000000#32) (near a) (cond (fle 0x42100000#32 a) (Coshm1.top a) (middle a)) := by
    unfold outcome; rw [BitVec.ult, decide_eq_false (by exact l), cond_f]
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low'] at hg hs
  rw [fle_nat (by omega) (by decide), fle_nat (by decide) (by omega), show (0x3f000000#32 : W).toNat = 0x3f000000 from rfl,
    show (0x42100000#32 : W).toNat = 0x42100000 from rfl] at o0
  by_cases n : a.toNat ≤ 0x3f000000
  · have o : outcome a = near a := by rw [o0, decide_eq_true n, cond_t]
    by_cases q : a.toNat = 0x3f000000
    · -- `1/2` is the end of the last span.
      have g24 : g = 24 := by omega
      have se : s = 2^23 := by omega
      subst g24 se
      rw [o]; exact span_rounds fa (s := 2^24) (by omega) (by omega) (by rw [e]; norm_num) (by rw [← w]; decide) soft o
    by_cases g25 : g = 25
    · subst g25; rw [o]; exact span_rounds fa (by omega) (by omega) e w soft o
    · rw [o]; exact patch_rounds fa (by omega) (by omega) (by omega) (by omega) e w soft o
  rw [decide_eq_false n, cond_f] at o0
  by_cases m : 0x42100000 ≤ a.toNat
  · have o : outcome a = Coshm1.top a := by rw [o0, decide_eq_true m, cond_t]
    rw [o]; exact large_rounds fa low' m h2 soft o
  · have o : outcome a = middle a := by rw [o0, decide_eq_false m, cond_f]
    rw [o]
    exact middle_rounds fa (by omega) (by omega) (by unfold first; split <;> omega)
      (by unfold last; split <;> [omega; split <;> omega]) e w soft o

/-- `|x| < 2^-75`: the result is 0. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x1a000000) : Nearest (cosh (real x) - 1) 0#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have up : (val x).natAbs < 2^74 := by
    rw [(val_code x).1, show 2^74 = value F.n 0x1a000000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have x1 : |real x| ≤ 1/2^75 := by
    unfold real
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, ← Int.cast_abs, ← Nat.cast_natAbs]
    have : ((val x).natAbs : ℝ) ≤ ((2^74 : ℕ) : ℝ) := by exact_mod_cast up.le
    refine this.trans ?_
    norm_num
  have two := (abs_le.mp (two_terms (x1.trans (by norm_num)))).2
  have sq : real x^2 ≤ (1/2^75)^2 := by rw [← sq_abs]; gcongr
  have s0 : 0 ≤ real x^2 := by positivity
  have p4 : real x^4 ≤ real x^2 := by
    rw [show real x^4 = real x^2*real x^2 by ring]
    exact mul_le_of_le_one_left s0 (sq.trans (by norm_num))
  have p6 : real x^6 ≤ real x^2 := by
    rw [show real x^6 = real x^2*real x^2*real x^2 by ring]
    refine mul_le_of_le_one_left s0 ?_
    calc _ ≤ ((1:ℝ)/2^75)^2*(1/2^75)^2 := by gcongr
      _ ≤ 1 := by norm_num
  refine nearest_zero ?_
  norm_num at sq ⊢; linarith

/-- `a ≥ 89.416`: overflow. -/
theorem high_exp {a : W} (h : 0x42b2d4fe ≤ a.toNat) (h' : a.toNat < 2^31) :
    (2:ℝ)^129*(1 + 1/2^17) ≤ exp (real a) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xb2d4fe*2^132 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x42b2d4fe ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42b2d4fe = 0xb2d4fe*2^132 by decide +kernel, ← c] at this
    omega
  have X : (0xb2d4fe/2^17 : ℝ) ≤ real a := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((0xb2d4fe*2^132 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have l := abs_le.mp ln2_near
  have n : 129*(ln2 + 1/2^99) + 1/2^17 ≤ 0xb2d4fe/2^17 := by unfold ln2; norm_num
  have p : (2:ℝ)^129 = exp (log 2*(129:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
  have b := add_one_le_exp ((1:ℝ)/2^17)
  calc _ ≤ exp (log 2*(129:ℕ))*exp (1/2^17) := by rw [← p]; gcongr; linarith
    _ = exp (log 2*(129:ℕ) + 1/2^17) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith [l.2])

theorem high_rounds {a : W} (h : 0x42b2d4fe ≤ a.toNat) (h' : a.toNat < 2^31) :
    Nearest (cosh (real a) - 1) 0x7f800000#32 := by
  have e := high_exp h h'
  have m := exp_pos (-real a)
  refine nearest_top ?_
  rw [cosh_eq]
  norm_num at e ⊢; linarith

/-- Between the overflow of the function and the branch for it, the arithmetic overflows. -/
theorem top_infinite {a : W} (fa : finite a) (h : 0x42b2d4fe ≤ a.toNat) (h' : a.toNat < 0x42b40000) :
    Coshm1.top a = 0x7f800000#32 := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^31 by omega)] at hg hs
  have g17 : g = 17 := by omega
  subst g17
  have hX := word_real (by omega) e
  obtain ⟨-, Z1, Z2⟩ := positive hX (by omega) (by omega)
  obtain ⟨V, N, V0, err⟩ := top_value (e := 6) fa (by omega) (size_bound e (by omega) (by omega))
    (le_trans (by norm_num) Z1) (Z2.trans (by norm_num))
  have big := high_exp h (by omega)
  refine (plain (by positivity) N).unique (nearest_top ?_)
  have := (abs_le.mp err).1
  norm_num at this big ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (cosh |real x| - 1) (as_if_coshm1f_cr x) := by
  have m := hard_mag h
  have ok := List.all_eq_true.mp entries_ok _ m
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ok, even⟩ := ok
  have same : as_if_coshm1f_cr x = as_if_coshm1f_cr (x &&& 0x7fffffff#32) := by
    have e := mag_eq x
    have lt := x.isLt
    by_cases s : x.toNat < 2^31
    · exact congrArg _ (BitVec.eq_of_toNat_eq (by rw [e]; omega))
    · rw [← even]
      refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
      exact (by rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega)
  rw [same, ← mag_real]
  generalize x &&& 0x7fffffff#32 = a at *
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨-, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have x128 : |real a| ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have := nearest_of_between (den := 2) (by norm_num) hX x128 b
  rw [← twice_half]
  exact_mod_cast this

end AsIfReal.Coshm1

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.Coshm1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Coshm1

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- **`as_if_coshm1f_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `cosh x - 1`, ties to even, with gradual underflow and overflow to infinity. -/
theorem coshm1f_correct {x : BitVec 32} (fx : finite x) : Nearest (cosh (real x) - 1) (as_if_coshm1f_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  rw [of_number (by omega)]
  by_cases tiny : x.toNat % 2^31 < 0x1a000000
  · rw [of_tiny (by omega)]; exact tiny_rounds tiny
  rw [← cosh_abs]
  by_cases top : 0x42b40000 ≤ x.toNat % 2^31
  · rw [of_high (by omega) (by omega), ← ra]; exact high_rounds (by omega) (by omega)
  by_cases hard : x ∈ hardWords
  · rw [← of_number (by omega)]; exact hard_rounds hard
  rw [Coshm1.ordinary (by omega) (by omega) hard, ← ra]
  have soft : x &&& 0x7fffffff#32 ∉ hardWords := fun h => hard (hard_both h)
  by_cases high : 0x42b2d4fe ≤ x.toNat % 2^31
  · have o : outcome (x &&& 0x7fffffff#32) = Coshm1.top (x &&& 0x7fffffff#32) := by
      unfold outcome
      rw [BitVec.ult, decide_eq_false (by change ¬ (x &&& 0x7fffffff#32).toNat < 0x39000000; omega), cond_f,
        fle_nat (by omega) (by decide), fle_nat (by decide) (by omega),
        decide_eq_false (by change ¬ (x &&& 0x7fffffff#32).toNat ≤ 0x3f000000; omega), cond_f,
        decide_eq_true (by change 0x42100000 ≤ (x &&& 0x7fffffff#32).toNat; omega), cond_t]
    rw [o, top_infinite fa (by omega) (by omega)]
    exact high_rounds (by omega) (by omega)
  · exact ordinary_rounds fa (by omega) (by omega) (by omega) soft

/-- The remaining inputs: both infinities give `+inf`, and a NaN gives a NaN. -/
theorem coshm1f_special : as_if_coshm1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_coshm1f_cr 0xff800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_coshm1f_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide), show (0x7f800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_number (by decide), show (0xff800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  rw [Coshm1.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
