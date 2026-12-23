import AsIfReal.TgammaCodes
import AsIfReal.BesselIScaledNear
import AsIf.MathCore.CauchyLast
import AsIf.MathCore.Log2Decode

/-!
`Γ(x)` for `|x| < 2^-53`. The number `1/|x|` stays away from the midpoints, and `|Γ(x)|` is close to it.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### `d*|Γ(±d)|` next to zero -/

/-- `±γ` to ten digits. -/
noncomputable def slope (neg : Bool) : ℝ := cond neg (-(5772156649/10^10)) (5772156649/10^10)

/-- The polynomial for `2^120*R(±(d-1/2))` in `2^26*d`. -/
noncomputable def lowOk (neg : Bool) : Bool := part 26 (-2^25) 3 (ref neg) 0 fun l e =>
  match l with
  | [a, b, c] => decide (|a - 2^120*cond neg 2 1| ≤ 2^62 ∧ |b*10^10 - 2^94*cond neg (-(3*10^10-2*5772156649)) (10^10-5772156649)| ≤ 2^94 ∧ |c| ≤ 2^69 ∧ e ≤ 2^60)
  | _ => false

theorem low_ok : ∀ neg, lowOk neg = true := by decide +kernel

theorem refl_low (neg : Bool) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1/2^26) :
    |refl neg (d-1/2) - (cond neg 2 1 + cond neg (-(3-2*(5772156649/10^10))) (1-5772156649/10^10)*d)| ≤ 1/2^57 + 2*d^2 := by
  obtain ⟨l, e, eq, near⟩ := gives_part (α := Bool) (ref_near neg) 26 3 (c := -2^25) (by norm_num) fun l e =>
    match l with
    | [a, b, c] => decide (|a - 2^120*cond neg 2 1| ≤ 2^62 ∧ |b*10^10 - 2^94*cond neg (-(3*10^10-2*5772156649)) (10^10-5772156649)| ≤ 2^94 ∧ |c| ≤ 2^69 ∧ e ≤ 2^60)
    | _ => false
  have ok := eq.symm.trans (low_ok neg)
  split at ok
  case h_2 => exact absurd ok (by decide)
  case h_1 a b c =>
  rw [decide_eq_true_eq] at ok
  obtain ⟨h1, h2, h3, h4⟩ := ok
  have h1 : |(a:ℝ) - 2^120*cond neg 2 1| ≤ 2^62 := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> exact_mod_cast h1
  have h2 : |(b:ℝ)*10^10 - 2^94*cond neg (-(3*10^10-2*5772156649)) (10^10-5772156649)| ≤ 2^94 := by
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at h2 ⊢ <;> exact_mod_cast h2
  have h3 : |(c:ℝ)| ≤ 2^69 := by exact_mod_cast h3
  have h4 : (e:ℝ) ≤ 2^60 := by exact_mod_cast h4
  obtain ⟨w, hw⟩ : ∃ w, w = 2^26*d := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have w1 : w ≤ 1 := by rw [hw]; linarith [mul_le_mul_of_nonneg_left d1 (by norm_num : (0:ℝ) ≤ 2^26)]
  have dw : d = w/2^26 := by rw [hw]; field_simp
  have n := near w (by rw [abs_of_nonneg w0]; exact w1)
  beta_reduce at n
  rw [show (w + ((-2^25 : ℤ) : ℝ))/2^26 = d - 1/2 by rw [dw]; push_cast; ring] at n
  simp only [ev, mul_zero, add_zero] at n
  have e3 : |w*(w*(c:ℝ))| ≤ 2^69*w^2 := by
    rw [show w*(w*(c:ℝ)) = c*w^2 by ring, abs_mul, abs_of_nonneg (sq_nonneg w)]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg w)
  have b' : |((b:ℝ)*10^10 - 2^94*cond neg (-(3*10^10-2*5772156649)) (10^10-5772156649))*w| ≤ 2^94*w := by
    rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul_of_nonneg_right h2 w0
  have w2 : 0 ≤ w^2 := sq_nonneg w
  obtain ⟨F, hF⟩ : ∃ F, F = refl neg (d-1/2) := ⟨_, rfl⟩
  rw [← hF] at n ⊢
  rw [dw]
  rw [abs_le] at n h1 b' e3 ⊢
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at h1 b' ⊢ <;> constructor <;> nlinarith [n.1, n.2, h1.1, h1.2, b'.1, b'.2, e3.1, e3.2]

theorem amp0_low (neg : Bool) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1/2^26) : |amp0 neg d - (1 - slope neg*d)| ≤ 1/2^56 + 3*d^2 := by
  have r := abs_le.mp (refl_low neg d0 d1)
  have d2 : 0 ≤ d^2 := sq_nonneg d
  have d3 : d*d^2 ≤ 1/2^26*d^2 := mul_le_mul_of_nonneg_right d1 d2
  have d30 : 0 ≤ d*d^2 := mul_nonneg d0 d2
  unfold amp0 slope
  obtain ⟨F, hF⟩ : ∃ F, F = refl neg (d-1/2) := ⟨_, rfl⟩
  rw [← hF] at r ⊢
  cases neg
  · simp only [Bool.cond_false] at r ⊢
    have p : 0 < 1 + d := by linarith
    rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]
    constructor <;> nlinarith
  · simp only [Bool.cond_true] at r ⊢
    have p : 1 ≤ (1-d)*(2-d) := by nlinarith
    have p' : 0 < (1-d)*(2-d) := by linarith
    rw [div_sub' p'.ne', abs_div, abs_of_pos p', div_le_iff₀ p', abs_le]
    constructor <;> nlinarith

/-- `|x| *|Γ(x)|` for small `x`. -/
theorem gamma_recip {x : ℝ} (x0 : x ≠ 0) (x1 : |x| ≤ 1/2^26) : |(|Gamma x| *|x|) - (1 - 5772156649/10^10*x)| ≤ 1/2^55 + 3*x^2 := by
  obtain ⟨neg, hn⟩ : ∃ neg : Bool, x = cond neg (-|x|) |x| := by
    rcases le_total 0 x with h | h
    · exact ⟨false, (abs_of_nonneg h).symm⟩
    · exact ⟨true, by rw [Bool.cond_true, abs_of_nonpos h, neg_neg]⟩
  have d0 : 0 < |x| := abs_pos.mpr x0
  have m := pole_near (neg := neg) d0 (by linarith [(by norm_num : (1:ℝ)/2^26 < 1)]) 0
  rw [show -((0:ℕ):ℝ) + cond neg (-|x|) |x| = x by rw [← hn]; simp] at m
  have a := abs_le.mp (amp0_low neg d0.le x1)
  have sl : slope neg*|x| = 5772156649/10^10*x := by
    obtain ⟨u, hu⟩ : ∃ u, u = |x| := ⟨_, rfl⟩
    rw [← hu] at hn ⊢
    rw [hn, slope]
    cases neg
    · simp only [Bool.cond_false]
    · simp only [Bool.cond_true]; ring
  rw [sq_abs, sl] at a
  obtain ⟨V0, m⟩ := m
  have e : amp neg 0 |x|/|x| *|x| = amp0 neg |x| := by rw [div_mul_cancel₀ _ d0.ne']; rfl
  have m := abs_le.mp m
  have s : x^2 ≤ 1/2^52 := by
    rw [← sq_abs]
    calc |x|^2 ≤ (1/2^26)^2 := by gcongr
      _ = 1/2^52 := by norm_num
  have g := abs_le.mp x1
  have hi := mul_le_mul_of_nonneg_right m.2 d0.le
  have lo := mul_le_mul_of_nonneg_right m.1 d0.le
  rw [abs_le]
  constructor <;> nlinarith

/-! ### `1/|x|` and the midpoints -/

theorem cut_strict {i j : ℕ} (h : i < j) : cut i < cut j := by
  unfold cut mid
  have a : value F.n i < value F.n j := value_strict h
  have b : value F.n (i+1) ≤ value F.n (j+1) := value_le.mpr (by omega)
  have : ((value F.n i + value F.n (i+1) : ℕ):ℝ) < (value F.n j + value F.n (j+1) : ℕ) := by exact_mod_cast (by omega)
  gcongr

theorem cut_mono {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := (Nat.lt_or_eq_of_le h).elim (fun h => (cut_strict h).le) (fun h => h ▸ le_refl _)

/-- A midpoint times a number with 24 bits is not close to 1. -/
theorem odd_gap {m M : ℕ} (m1 : m < 2^24) (M0 : 2^23 ≤ M) (M1 : M < 2^24) (a b : ℕ) : 1/2^48 ≤ |(m:ℝ)*(2*M+1)*2^a/2^b - 1| := by
  have key : ∀ c : ℕ, 1/2^48 ≤ |(m:ℝ)*(2*M+1)/2^c - 1| := by
    intro c
    have P : (0:ℝ) < 2^c := by positivity
    obtain ⟨n, hn⟩ : ∃ n, n = m*(2*M+1) := ⟨_, rfl⟩
    have nr : (m:ℝ)*(2*M+1) = n := by rw [hn]; push_cast; ring
    have top : n + 2^24 ≤ 2^49 := by
      rw [hn]
      have := Nat.mul_le_mul (show m ≤ 2^24-1 by omega) (show 2*M+1 ≤ 2^25-1 by omega)
      omega
    have top' : (n:ℝ) + 2^24 ≤ 2^49 := by exact_mod_cast top
    rw [nr]
    rcases Nat.lt_or_ge 48 c with h | h
    · have : (2:ℝ)^49 ≤ 2^c := pow_le_pow_right₀ (by norm_num) h
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : (n:ℝ)/2^c ≤ n/2^49 := by gcongr
      have : (n:ℝ)/2^49 ≤ (2^49 - 2^24)/2^49 := by gcongr; linarith
      norm_num at this ⊢; linarith
    · have ne : n ≠ 2^c := by
        intro e
        have d : 2*M+1 ∣ 2^c := by rw [← e, hn]; exact Nat.dvd_mul_left _ _
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
        rcases j with _ | j
        · omega
        · rw [pow_succ] at hj; omega
      have one : (1:ℝ) ≤ |(n:ℝ) - 2^c| := by
        have : ((n:ℤ) - 2^c) ≠ 0 := by intro z; exact ne (by have : (n:ℤ) = 2^c := by linarith
                                                             exact_mod_cast this)
        have := Int.one_le_abs this
        exact_mod_cast this
      rw [div_sub_one P.ne', abs_div, abs_of_pos P, div_le_div_iff₀ (by positivity) P, one_mul]
      calc (2:ℝ)^c ≤ 2^48 := pow_le_pow_right₀ (by norm_num) h
        _ ≤ |(n:ℝ) - 2^c| *2^48 := le_mul_of_one_le_left (by positivity) one
  rcases Nat.le_total a b with h | h
  · have := key (b-a)
    rwa [show (m:ℝ)*(2*M+1)*2^a/2^b = m*(2*M+1)/2^(b-a) by
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]; congr 2; omega]
  · obtain ⟨n, hn⟩ : ∃ n, n = m*(2*M+1)*2^(a-b) := ⟨_, rfl⟩
    have e : (m:ℝ)*(2*M+1)*2^a/2^b = n := by
      rw [hn, div_eq_iff (by positivity)]; push_cast; rw [mul_assoc _ ((2:ℝ)^(a-b)), ← pow_add]; congr 2; omega
    rw [e]
    have ne : n ≠ 1 := by
      intro z
      rw [hn] at z
      have d : 2*M+1 ∣ 1 := ⟨m*2^(a-b), by rw [show (2*M+1)*(m*2^(a-b)) = m*(2*M+1)*2^(a-b) by ring]; exact z.symm⟩
      have := Nat.le_of_dvd Nat.one_pos d
      omega
    have : ((n:ℤ) - 1) ≠ 0 := by omega
    have := Int.one_le_abs this
    have : (1:ℝ) ≤ |(n:ℝ) - 1| := by exact_mod_cast this
    exact le_trans (by norm_num) this

theorem recip_gap {x : W} (big : 2^23 ≤ (val x).natAbs ∨ (val x).natAbs < 2^23 ∧ val x ≠ 0) (i : ℕ) (hi : 2^23 ≤ i) : 1/2^48 ≤ |(|real x| *cut i) - 1| := by
  obtain ⟨m, c, m1, e⟩ : ∃ m c, m < 2^24 ∧ (val x).natAbs = m*2^c := by
    rcases big with h | h
    · obtain ⟨c, m, -, m2, e⟩ := word_parts h; exact ⟨m, c, m2, e⟩
    · exact ⟨(val x).natAbs, 0, by omega, by omega⟩
  obtain ⟨M, E, eM, M1, -, M0⟩ := mid_spec i
  have M0 : 2^23 ≤ M := by
    rcases M0 with z | h
    · subst z
      have : mid (2^23) ≤ mid i := mid_mono hi
      rw [show mid (2^23) = 2^24+1 by decide +kernel, eM] at this
      omega
    · exact h
  have := odd_gap m1 M0 M1 (c+E) 299
  rwa [show (m:ℝ)*(2*M+1)*2^(c+E)/2^299 = |real x| *cut i by
    rw [real_mag, e]; unfold cut; rw [eM, show 299 = 149+150 by norm_num, pow_add, pow_add]; push_cast; field_simp] at this

/-- A number on the same sides of the midpoints rounds to the same word. -/
theorem nearest_same {u v : ℝ} {y : W} (n : Nearest u y) (same : ∀ i, (cut i < u ∧ cut i < v) ∨ (u < cut i ∧ v < cut i)) : Nearest v y := by
  refine ⟨n.1, fun i hi => ?_⟩
  rw [n.2 i hi]
  rcases same i with h | h
  · exact ⟨fun _ => .inl h.2, fun _ => .inl h.1⟩
  · exact ⟨fun q => q.elim (fun a => absurd a (by linarith [h.1])) (fun a => absurd a.1 (by linarith [h.1])),
      fun q => q.elim (fun a => absurd a (by linarith [h.2])) (fun a => absurd a.1 (by linarith [h.2]))⟩

theorem gamma_same {x : W} (nz : val x ≠ 0) (hi : |real x| ≤ 1/2^53) {y : W} (n : Nearest (1/|real x|) y) : Nearest |Gamma (real x)| y := by
  have x0 : real x ≠ 0 := by
    unfold real; exact div_ne_zero (by exact_mod_cast nz) (by positivity)
  have d0 : 0 < |real x| := abs_pos.mpr x0
  have g := gamma_recip x0 (hi.trans (by norm_num))
  obtain ⟨d, hd⟩ : ∃ d, d = |real x| := ⟨_, rfl⟩
  have g : |(|Gamma (real x)| *d) - 1| < 1/2^49 := by
    have s : (real x)^2 ≤ 1/2^106 := by
      rw [← sq_abs]
      calc |real x|^2 ≤ (1/2^53)^2 := by gcongr
        _ = 1/2^106 := by norm_num
    have b := abs_le.mp hi
    have g' := abs_le.mp g
    rw [hd, abs_lt]; constructor <;> linarith [g'.1, g'.2, b.1, b.2]
  rw [← hd] at hi d0 n
  have g := abs_lt.mp g
  refine nearest_same n fun i => ?_
  rcases Nat.lt_or_ge i (2^23) with h | h
  · have small : cut i ≤ 1 := by
      calc cut i ≤ cut (2^23) := cut_mono h.le
        _ ≤ 1 := by unfold cut; rw [show mid (2^23) = 2^24+1 by decide +kernel]; norm_num
    left
    constructor
    · rw [lt_div_iff₀ d0]; nlinarith
    · refine lt_of_mul_lt_mul_right (a := d) ?_ d0.le
      nlinarith
  · have q := recip_gap (x := x) (by omega) i h
    rw [← hd] at q
    rcases le_abs.mp q with q | q
    · right
      constructor
      · rw [div_lt_iff₀ d0]; linarith
      · refine lt_of_mul_lt_mul_right (a := d) ?_ d0.le
        linarith [g.2]
    · left
      constructor
      · rw [lt_div_iff₀ d0]; linarith
      · refine lt_of_mul_lt_mul_right (a := d) ?_ d0.le
        linarith [g.1]

/-! ### Exponents -/

theorem cut_shift {i : ℕ} (h : 2^23 ≤ i) (k : ℕ) : cut (i + k*2^23) = cut i*2^k := by
  unfold cut mid
  rw [show i + k*2^23 + 1 = (i+1) + k*2^23 by omega, AsIf.Cauchy.value_shift h, AsIf.Cauchy.value_shift (by omega)]
  push_cast; ring

/-- Rounding above the subnormal numbers does not depend on the exponent. -/
theorem nearest_shift {v : ℝ} {y z : W} {k : ℕ} (n : Nearest v y) (ny : 2^23 < y.toNat) (e : z.toNat = y.toNat + k*2^23) (top : z.toNat ≤ 0x7f800000) :
    Nearest (v*2^k) z := by
  have P : (0:ℝ) < 2^k := by positivity
  refine ⟨top, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i (2^23 + k*2^23) with h | h
  · have low : cut (2^23) ≤ v := by
      rcases (n.2 (2^23) (by decide)).mp ny with q | q
      · exact q.le
      · exact q.1.le
    have b : cut i < v*2^k := by
      have mono : cut i < cut (2^23 + k*2^23) := by
        unfold cut mid
        have a : value F.n i < value F.n (2^23+k*2^23) := value_strict h
        have b : value F.n (i+1) ≤ value F.n (2^23+k*2^23+1) := value_le.mpr (by omega)
        have : ((value F.n i + value F.n (i+1) : ℕ):ℝ) < (value F.n (2^23+k*2^23) + value F.n (2^23+k*2^23+1) : ℕ) := by exact_mod_cast (by omega)
        gcongr
      calc cut i < cut (2^23 + k*2^23) := mono
        _ = cut (2^23)*2^k := cut_shift (le_refl _) k
        _ ≤ v*2^k := mul_le_mul_of_nonneg_right low P.le
    exact ⟨fun _ => .inl b, fun _ => by omega⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k*2^23 := ⟨i - k*2^23, by omega⟩
    have q := n.2 j (by omega)
    rw [cut_shift (by omega) k, e, mul_lt_mul_iff_left₀ P, mul_left_inj' P.ne', show (j + k*2^23) % 2 = j % 2 by omega, ← q]
    omega

/-- The rounded reciprocal of a word of either sign. -/
theorem recip_word {b : W} (fb : finite b) (nb : val b ≠ 0) (small : 1 ≤ |real b| *2^100) :
    ∃ y : W, y.toNat < 0x7f800000 ∧ (fdiv 0x3f800000#32 b).toNat = y.toNat + cond (decide (2^31 ≤ b.toNat)) (2^31) 0 ∧ Nearest (1/|real b|) y := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨p, z⟩ := word_ne nb
  have fb' := fb
  unfold finite at fb'
  have mag := val_mag b
  obtain ⟨d, hd⟩ : ∃ d, d = value F.n (b.toNat % F.sign) := ⟨_, rfl⟩
  have sm : 2^149 ≤ d*2^100 := by
    rw [real_mag, mag, ← hd, div_mul_eq_mul_div, le_div_iff₀ T, one_mul] at small
    exact_mod_cast small
  have form := fdiv_form (a := 0x3f800000#32) (b := b) (by rw [F_sign, F_inf]; decide) fb' z
  rw [← hd] at form p
  have one : value F.n ((0x3f800000#32 : W).toNat % F.sign) = 2^149 := by rw [F_sign]; exact value_one
  rw [one] at form
  have fin := quotient_fin p sm
  obtain ⟨r, hr⟩ : ∃ r, r = round F d (2^149*2^F.q) := ⟨_, rfl⟩
  rw [← hr] at form fin
  rw [F_inf] at fin
  have ry : (BitVec.ofNat 32 r).toNat = r := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨BitVec.ofNat 32 r, by rw [ry]; exact fin, ?_, ?_⟩
  · rw [form, ry, F_sign, decide_eq_false (show ¬ 2^31 ≤ (0x3f800000#32 : W).toNat by decide), Bool.false_xor]
    unfold Format.pack
    rw [F_sign, BitVec.toNat_ofNat]
    by_cases s : 2^31 ≤ b.toNat
    · rw [decide_eq_true s, Bool.cond_true]; simp only [↓reduceIte]; omega
    · rw [decide_eq_false s, Bool.cond_false]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have n := AsIfReal.BesselI.nearest_round p (2^149*2^F.q) (w := BitVec.ofNat 32 r) (by rw [ry]; exact hr)
    convert n using 1
    have D : (0:ℝ) < d := by exact_mod_cast p
    rw [real_mag, mag, ← hd, show F.q = 149 from rfl]; push_cast; field_simp; norm_num

/-! ### `|x| < 2^-53` -/

/-- The sign of the result is the sign of the input. -/
theorem rounds_sign {x y z : W} (x0 : real x ≠ 0) (x1 : |real x| < 1) (n : Nearest |Gamma (real x)| z)
    (e : y.toNat = z.toNat + cond (decide (2^31 ≤ x.toNat)) (2^31) 0) : Rounds (Gamma (real x)) y := by
  have b := abs_lt.mp x1
  have top := n.1
  rcases lt_or_gt_of_ne x0 with h | h
  · have s := (Softsign.real_sign x).2 h
    have g : Gamma (real x) < 0 := by
      have : Gamma (real x + 1) = real x*Gamma (real x) := Gamma_add_one x0
      have p : 0 < Gamma (real x + 1) := Gamma_pos_of_pos (by linarith)
      rw [this] at p
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos p with q | q
      · linarith [q.1]
      · exact q.2
    rw [decide_eq_true s, Bool.cond_true] at e
    refine .inr ⟨g, by omega, ?_⟩
    rw [abs_of_neg g] at n
    have : y &&& 0x7fffffff#32 = z := by
      apply BitVec.eq_of_toNat_eq; rw [mag_eq]; omega
    rw [this]; exact n
  · have s := (Softsign.real_sign x).1 h
    have g := Gamma_pos_of_pos h
    rw [decide_eq_false (by omega), Bool.cond_false, Nat.add_zero] at e
    rw [abs_of_pos g] at n
    rw [BitVec.eq_of_toNat_eq e]
    exact .inl ⟨g, n⟩

theorem mask_part (y : W) : ((127#32 <<< 23) ||| (y &&& 0x7fffff#32)) &&& 0x7fffff#32 = y &&& 0x7fffff#32 := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, show (0x7fffff#32 : W) &&& 0x7fffff#32 = 0x7fffff#32 by decide,
    show (127#32 <<< 23 : W) &&& 0x7fffff#32 = 0#32 by decide, BitVec.zero_or]

theorem tiny_eq (x : W) : branchTiny x =
    fdiv 0x3f800000#32 ((((x >>> 31) <<< 31) ||| ((Log2.decode (x &&& 0x7fffffff#32)).1 &&& 0x7fffff#32)) ||| 0x3f800000#32) +
      ((-(Log2.decode (x &&& 0x7fffffff#32)).2) <<< 23) := by
  unfold branchTiny Log2.decode
  dsimp only
  cases BitVec.ult (x &&& 0x7fffffff#32) 0x800000#32
  · rfl
  · simp only [Bool.cond_true, mask_part]

theorem unit_word {t m : ℕ} (b : t < 2) (m1 : m < 2^23) : (t*2^31 + m) ||| 127*2^23 = t*2^31 + 127*2^23 + m := by
  have parts : (t*2^31 + m) ||| 127*2^23 = ((t*2^8) ||| 127)*2^23 + m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases c : i < 23
    · rw [show t*2^31 + m = 2^23*(t*2^8) + m by ring, show ((t*2^8) ||| 127)*2^23 + m = 2^23*((t*2^8) ||| 127) + m by ring,
        show 127*2^23 = 2^23*127 + 0 by norm_num, Nat.testBit_two_pow_mul_add _ m1, Nat.testBit_two_pow_mul_add _ m1,
        Nat.testBit_two_pow_mul_add _ (by norm_num), ite_eq_left c, ite_eq_left c, ite_eq_left c, Nat.zero_testBit, Bool.or_false]
    · rw [show t*2^31 + m = 2^23*(t*2^8) + m by ring, show ((t*2^8) ||| 127)*2^23 + m = 2^23*((t*2^8) ||| 127) + m by ring,
        show 127*2^23 = 2^23*127 + 0 by norm_num, Nat.testBit_two_pow_mul_add _ m1, Nat.testBit_two_pow_mul_add _ m1,
        Nat.testBit_two_pow_mul_add _ (by norm_num), ite_eq_right c, ite_eq_right c, ite_eq_right c, Nat.testBit_or]
  have : (t*2^8) ||| 127 = t*2^8 + 127 := by interval_cases t <;> decide
  rw [parts, this]; ring

theorem tiny_split {x : W} (lo : 0x200000 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x25000000) : ∃ k m : ℕ, ∃ w : W, 54 ≤ k ∧ k ≤ 128 ∧ m < 2^23 ∧
    |real x| = (1 + (m:ℝ)/2^23)/2^k ∧ branchTiny x = fdiv 0x3f800000#32 w + BitVec.ofNat 32 (k*2^23) ∧ w.toNat = x.toNat/2^31*2^31 + 0x3f800000 + m := by
  have bx := x.isLt
  obtain ⟨a, ha⟩ : ∃ a, a = x &&& 0x7fffffff#32 := ⟨_, rfl⟩
  have an : a.toNat = x.toNat % 2^31 := by rw [ha, mag_eq]
  obtain ⟨e, m, D⟩ := Log2.decoded (x := a) (by omega) (by omega)
  have v := Log2.val_pos (x := a) (by omega)
  have v1 : 2^21 < val a := by
    have := value_strict (show 2^21 < a.toNat by omega)
    rw [show value F.n (2^21) = 2^21 by decide +kernel] at this
    rw [v]; exact_mod_cast this
  have v2 : val a < 2^96 := by
    have := value_strict (show a.toNat < 0x25000000 by omega)
    rw [show value F.n 0x25000000 = 2^96 by decide +kernel] at this
    rw [v]; exact_mod_cast this
  have value := D.value
  have m1 := D.bound
  have xa : |real x| = (val a : ℝ)/2^149 := by
    rw [real_mag, val_mag, F_sign, ← an, v, Int.cast_natCast]
  have key : 54 ≤ -e ∧ -e ≤ 128 ∧ (val a : ℝ)*2^(-e).toNat = (2^23+m)*2^126 := by
    rcases Int.le_total (-126) e with h | h
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, e = (j:ℤ) - 126 := ⟨(e+126).toNat, by omega⟩
      rw [show (-126 - e).toNat = 0 by omega, show (e+126).toNat = j by omega] at value
      have value : val a = ((2^23+m)*2^j : ℕ) := by push_cast at value ⊢; linarith
      have j73 : j < 73 := by
        by_contra g
        have : 2^73 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.mul_le_mul (show 2^23 ≤ 2^23+m by omega) this
        rw [value] at v2
        have v2 : (2^23+m)*2^j < 2^96 := by exact_mod_cast v2
        omega
      refine ⟨by omega, by omega, ?_⟩
      rw [value, show (-e).toNat = 126 - j by omega]; push_cast
      rw [mul_assoc, ← pow_add, show j + (126-j) = 126 by omega]; norm_num
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, e = -126 - (j:ℤ) := ⟨(-126-e).toNat, by omega⟩
      rw [show (-126 - e).toNat = j by omega, show (e+126).toNat = 0 by omega] at value
      have value : val a*2^j = (2^23+m : ℕ) := by push_cast at value ⊢; linarith
      have j2 : j ≤ 2 := by
        by_contra g
        have : (2:ℤ)^3 ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (2:ℤ)^21*2^3 ≤ val a*2^j := mul_le_mul v1.le this (by positivity) (by linarith)
        rw [value] at this
        have : 2^21*2^3 ≤ 2^23+m := by exact_mod_cast this
        omega
      have value : (val a:ℝ)*2^j = 2^23+m := by exact_mod_cast value
      refine ⟨by omega, by omega, ?_⟩
      rw [show (-e).toNat = j + 126 by omega, pow_add, ← mul_assoc, value]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e = -(k:ℤ) := ⟨(-e).toNat, by omega⟩
  rw [show (-e).toNat = k by omega] at key
  obtain ⟨k1, k2, key⟩ := key
  refine ⟨k, m, (((x >>> 31) <<< 31) ||| ((Log2.decode a).1 &&& 0x7fffff#32)) ||| 0x3f800000#32, by omega, by omega, m1, ?_, ?_, ?_⟩
  · rw [xa, div_eq_div_iff (by positivity) (by positivity), key]; ring
  · have ne : -(Log2.decode a).2 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_neg, D.exp, hk, neg_neg, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Int.bmod_def]
      split <;> omega
    have sh : (BitVec.ofNat 32 k) <<< 23 = BitVec.ofNat 32 (k*2^23) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show k < 2^32 by omega)]
    rw [tiny_eq, ← ha, ne, sh]
  · have s : ((x >>> 31) <<< 31 : W).toNat = x.toNat/2^31*2^31 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    have o1 : (((x >>> 31) <<< 31) ||| ((Log2.decode a).1 &&& 0x7fffff#32) : W).toNat = x.toNat/2^31*2^31 + m := by
      rw [or_eq_add (k := 31) (by rw [D.frac]; omega) (by rw [s]; exact Nat.mul_mod_left _ _), s, D.frac]
    rw [BitVec.toNat_or, o1, show (0x3f800000#32 : W).toNat = 127*2^23 from rfl]
    exact unit_word (by omega) m1

theorem unit_code {m : ℕ} (h : m < 2^23) : value F.n (0x3f800000 + m) = (2^23+m)*2^126 := by
  have := AsIf.MathCore.value_at (k := 126) (m := 2^23+m) (by omega) (by omega)
  rwa [show 126*2^23 + (2^23+m) = 0x3f800000 + m by omega] at this

theorem unit_cut : cut 0x3f800000 = 1 + 1/2^24 ∧ cut (2^23) < 1/2 := by
  unfold cut
  rw [show mid 0x3f800000 = 2^150 + 2^126 by decide +kernel, show mid (2^23) = 2^24+1 by decide +kernel]
  constructor <;> norm_num

theorem tiny_rounds {x : W} (h : x ∉ hardInputs) (lo : 0x200000 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x25000000) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have bx := x.isLt
  rw [at_small h lo (by omega), decide_eq_true hi, Bool.cond_true]
  obtain ⟨k, m, w, k1, k2, m1, rx, out, code⟩ := tiny_split lo hi
  have wm : w.toNat % F.sign = 0x3f800000 + m := by rw [F_sign]; omega
  have fw : finite w := by unfold finite; rw [wm, F_inf]; omega
  have vw : (val w).natAbs = (2^23+m)*2^126 := by rw [val_mag, wm]; exact unit_code m1
  have rw' : |real w| = 1 + (m:ℝ)/2^23 := by rw [real_mag, vw]; push_cast; ring
  have m0 : (0:ℝ) ≤ (m:ℝ)/2^23 := by positivity
  have mt : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast m1
  obtain ⟨y, y1, e, n⟩ := recip_word fw (by intro z; rw [z] at vw; simp at vw) (by rw [rw']; linarith [(by norm_num : (2:ℝ) ≤ 2^100)])
  rw [rw'] at n
  have p : 0 < 1 + (m:ℝ)/2^23 := by linarith
  have ylo : 2^23 < y.toNat := (n.2 (2^23) (by decide)).mpr (.inl (unit_cut.2.trans (by rw [div_lt_div_iff₀ (by norm_num) p]; linarith)))
  have yhi : y.toNat ≤ 0x3f800000 := by
    by_contra g
    have : 1/(1 + (m:ℝ)/2^23) ≤ 1 := by rw [div_le_one p]; linarith
    have s : (0:ℝ) < 1/2^24 := by positivity
    rcases (n.2 0x3f800000 (by decide)).mp (not_le.mp g) with q | q
    · linarith [unit_cut.1]
    · linarith [unit_cut.1, q.1]
  have zn : (BitVec.ofNat 32 (y.toNat + k*2^23)).toNat = y.toNat + k*2^23 := by rw [BitVec.toNat_ofNat]; omega
  have n' := nearest_shift n ylo zn (by rw [zn]; omega)
  have P : (0:ℝ) < 2^k := by positivity
  rw [show 1/(1 + (m:ℝ)/2^23)*2^k = 1/|real x| by rw [rx]; field_simp] at n'
  have nz : val x ≠ 0 := by
    intro z
    rw [real_mag, z] at rx
    have : 0 < (1 + (m:ℝ)/2^23)/2^k := by positivity
    rw [← rx] at this; simp at this
  have small : |real x| ≤ 1/2^53 := by
    rw [rx, div_le_div_iff₀ P (by positivity)]
    have : (2:ℝ)^54 ≤ 2^k := pow_le_pow_right₀ (by norm_num) k1
    have e : (2:ℝ)^54 = 2*2^53 := by norm_num
    rw [one_mul]
    calc (1 + (m:ℝ)/2^23)*2^53 ≤ 2*2^53 := by gcongr; linarith
      _ ≤ 2^k := by rw [← e]; exact this
  have x0 : real x ≠ 0 := by
    unfold real; exact div_ne_zero (by exact_mod_cast nz) (by positivity)
  refine rounds_sign x0 (lt_of_le_of_lt small (by norm_num)) (gamma_same nz small n') ?_
  rw [out, BitVec.toNat_add, e, zn, BitVec.toNat_ofNat, code]
  by_cases s : 2^31 ≤ x.toNat
  · rw [decide_eq_true s, decide_eq_true (by omega), Bool.cond_true]; omega
  · rw [decide_eq_false s, decide_eq_false (by omega), Bool.cond_false]; omega

end AsIfReal.Tgamma
