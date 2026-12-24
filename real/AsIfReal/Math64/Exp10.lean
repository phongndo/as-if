import AsIfReal.Math64.Convert
import AsIfReal.Math64.Midpoint
import AsIfReal.Math64.Ten
import AsIf.Math64.Source.Exp10

/-!
**`as_if_exp10_cr` rounds `10^x` correctly for every binary64 `x`**: `exp10_correct` for the finite
ones and `exp10_special` for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Exp10
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real
open ExpCore (near_trans size_near size_add size_mul const range fma_op)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem big {v : ℝ} (h : |v| ≤ 2^20) : |v| ≤ 2^1020 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem up : (2:ℝ)^1020 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The first part of `log₁₀ 2 / 128`. -/
noncomputable def H : ℝ := 2585827973/2^40

/-- The rest of it, times `log 10`. -/
noncomputable def K : ℝ := 0x1348e4c44056f6/2^97

/-- The two words of `log 10`. -/
noncomputable def T1 : ℝ := 0x126bb1bbb55516/2^51
noncomputable def T2 : ℝ := -(0x1f48ad494ea3e9/2^105)

/-- The constants of the program. -/
theorem words : real64 0x407a934f0979a371#64 = 0x1a934f0979a371/2^44 ∧
    real64 0x3f63441350a00000#64 = H ∧ real64 0x3d2348e4c44056f6#64 = K ∧
    real64 0x40026bb1bbb55516#64 = T1 ∧ real64 (dneg 0x3caf48ad494ea3e9#64) = T2 := by
  unfold H K T1 T2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [const (m := 0x1a934f0979a371) (k := 1030) (n := 44) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 2585827973) (k := 1034) (n := 40) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x1348e4c44056f6) (k := 977) (n := 97) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x126bb1bbb55516) (k := 1023) (n := 51) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [real64_dneg, const (m := 0x1f48ad494ea3e9) (k := 969) (n := 105) (by decide +kernel)
      (by norm_num)]
    norm_num

/-- What the constants stand for. -/
theorem values : |T1 + T2 - log 10| ≤ 1/2^106 ∧ |H*log 10 - log 2/128 - K| ≤ 1/2^99 ∧
    |(0x1a934f0979a371/2^44 : ℝ)*(log 2/128) - log 10| ≤ 1/2^50 := by
  have a := abs_le.mp ExpTable.ln2_near
  have b := abs_le.mp Ten.ln10_near
  unfold ExpTable.ln2 at a
  unfold Ten.ln10 at b
  unfold H K T1 T2
  norm_num at a b
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num <;>
    linarith [a.1, a.2, b.1, b.2]

/-- **An exact difference**, as in `ExpStep.difference`, for half of its bounds. -/
theorem difference {x c : W64} (fx : finite x) (fc : finite c) {B : ℤ} (hc : real64 c = B/2^62)
    (far : 1/2^10 ≤ |real64 x| ∨ real64 c = 0) (near : |real64 x - real64 c| ≤ 1/2^9) :
    finite (dsub x c) ∧ real64 (dsub x c) = real64 x - real64 c := by
  have r := dsub_rounded fx fc
  rcases far with far | z
  · obtain ⟨m, e, hx, hm, -, -, -⟩ := mantissa fx
    have he : -62 ≤ e := by
      by_contra n
      have : |real64 x| < 1/2^10 := by
        have hm : |(m:ℝ)| < 2^(53:ℤ) := by rw [← Int.cast_abs]; exact_mod_cast hm
        have p : (0:ℝ) < 2^e := by positivity
        rw [hx, abs_mul, abs_of_pos p]
        calc |(m:ℝ)| * 2^e < 2^(53:ℤ) * 2^e := mul_lt_mul_of_pos_right hm p
          _ ≤ 2^(53:ℤ) * 2^(-63:ℤ) := by
            gcongr
            · norm_num
            · omega
          _ = 1/2^10 := by norm_num
      linarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, e + 62 = k := ⟨(e+62).toNat, by omega⟩
    have eq : real64 x - real64 c = ((m*2^k - B : ℤ) : ℝ) * 2^(-62:ℤ) := by
      rw [hx, hc, show e = k + (-62:ℤ) by omega, zpow_add₀ (by norm_num), zpow_natCast]
      push_cast
      norm_num
      ring
    refine r.exact_of eq ?_ (by norm_num) (ExpCore.range near (by norm_num))
    rw [eq, abs_mul, abs_of_pos (show (0:ℝ) < 2^(-62:ℤ) by positivity),
      ← le_div_iff₀ (by positivity), ← Int.cast_abs] at near
    have : ((|m*2^k - B| : ℤ) : ℝ) ≤ ((2^53 : ℤ) : ℝ) := near.trans (by norm_num)
    exact_mod_cast this
  · exact r.exact fx (by rw [z, sub_zero])

/-- The integer next to `x * 128 * log₂ 10`, and what it leaves of `x * log 10`. -/
theorem index {x : W64} (fx : finite x) (h : |real64 x| ≤ 324) :
    let k := drint (dmul x 0x407a934f0979a371#64)
    ∃ n : ℤ, finite k ∧ real64 k = n ∧ |n| ≤ 137800 ∧
      |real64 x*log 10 - n*(log 2/128)| ≤ 0.0027079 ∧ (n ≠ 0 → 1/2^10 ≤ |real64 x|) := by
  intro k
  have cc := words.1
  have mc : |real64 0x407a934f0979a371#64| ≤ 425.21 := by rw [cc]; norm_num [abs_le]
  have size := size_mul h mc
  obtain ⟨fp, hp⟩ := dmul_spec fx (b := 0x407a934f0979a371#64) (by unfold finite; decide)
    ((big (size.trans (by norm_num))).trans up)
  have hp := hp.trans (add_le_add (div_le_div_of_nonneg_right size (by positivity)) ExpCore.small)
  obtain ⟨n, fk, hk, near, -⟩ := drint_spec fp
  rw [abs_sub_comm] at near
  have near := near_trans near hp
  rw [cc] at near
  have h' := abs_le.mp h
  have near := abs_le.mp near
  norm_num at near
  have n1 : |(n:ℝ)| ≤ 137800 := by rw [abs_le]; constructor <;> linarith
  refine ⟨n, fk, hk, by rw [← Int.cast_abs] at n1; exact_mod_cast n1, ?_, fun nz => ?_⟩
  · -- `x*t - n*l = (x*c - n)*l - x*(c*l - t)`
    have b := ExpTable.ln2_bounds
    have l0 : |log 2/128| ≤ 0.005415625 := by
      rw [abs_of_nonneg (by norm_num at b; linarith [b.1])]; norm_num at b ⊢; linarith [b.2]
    have q : |real64 x*(0x1a934f0979a371/2^44) - n| ≤ 0.5000001 := by
      rw [abs_le]; constructor <;> norm_num <;> linarith
    have e := (abs_sub _ _).trans (add_le_add (size_mul q l0) (size_mul h values.2.2))
    rw [show (real64 x*(0x1a934f0979a371/2^44) - n)*(log 2/128) -
      real64 x*((0x1a934f0979a371/2^44 : ℝ)*(log 2/128) - log 10) =
        real64 x*log 10 - n*(log 2/128) by ring] at e
    exact e.trans (by norm_num)
  · by_contra s
    have s := abs_lt.mp (not_le.mp s)
    have o : (1:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs nz
    norm_num at s
    have : |(n:ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith

/-- The sum of both parts, as `Exp.pair`, for a second part with a larger error. -/
theorem pair {a t : W64} {T : ℝ} (fa : finite a) (ft : finite t) (ha : |real64 a| ≤ 0.00270792)
    (ht : |real64 t - T| ≤ 6/10^25) (hT : |T| ≤ 4.73/10^9) :
    let r := asif_m64_fast_two_sum a t
    finite r.hi ∧ finite r.lo ∧ |real64 r.hi| ≤ 0.00271 ∧ |real64 r.lo| ≤ 1/2^61 ∧
      |real64 r.hi + real64 r.lo - (real64 a + T)| ≤ 1.7/10^24 := by
  intro r
  have st : |real64 t| ≤ 4.74/10^9 := (size_near ht hT).trans (by norm_num)
  obtain ⟨⟨f1, f2⟩, h1, h2⟩ := fast_two_sum_any fa ft (big (ha.trans (by norm_num)))
    (big (st.trans (by norm_num)))
  obtain ⟨-, d1⟩ := ExpCore.add_op fa ft (size_add ha st) (by norm_num)
  change finite r.hi at f1
  change finite r.lo at f2
  change r.hi = _ at h1
  change |real64 r.hi + real64 r.lo - (real64 a + real64 t)| ≤ _ at h2
  rw [← h1] at d1
  clear_value r
  have h2 : |real64 r.hi + real64 r.lo - (real64 a + real64 t)| ≤ 1.06/10^24 := by
    refine h2.trans ?_
    norm_num at st ⊢
    linarith
  have e : |(real64 a + real64 t) - (real64 a + T)| ≤ 6/10^25 := by
    rw [add_sub_add_left_eq_sub]; exact ht
  have l := (abs_sub _ _).trans (add_le_add h2 d1)
  rw [show real64 r.hi + real64 r.lo - (real64 a + real64 t) -
    (real64 r.hi - (real64 a + real64 t)) = real64 r.lo by ring] at l
  exact ⟨f1, f2, (size_near d1 (size_add ha st)).trans (by norm_num), l.trans (by norm_num),
    (near_trans h2 e).trans (by norm_num)⟩

/-- The second word: `d * log 10` without its first word, and `K` for every step. -/
theorem second {k d l : W64} {n : ℤ} (fk : finite k) (hk : real64 k = n) (n1 : |(n:ℝ)| ≤ 137800)
    (fd : finite d) (d1 : |real64 d| ≤ 0.00118) (fl : finite l) (l1 : |real64 l| ≤ 1/2^61) :
    let t := dfma k 0x3d2348e4c44056f6#64 (dfma d (dneg 0x3caf48ad494ea3e9#64) l)
    finite t ∧ |real64 t - (n*K + (real64 d*T2 + real64 l))| ≤ 6/10^25 ∧
      |n*K + (real64 d*T2 + real64 l)| ≤ 4.73/10^9 := by
  intro t
  obtain ⟨-, -, w3, -, w5⟩ := words
  have s2 : |real64 d*T2| ≤ 0.00118*(1/2^52) :=
    size_mul d1 (by unfold T2; rw [abs_neg, abs_of_pos] <;> norm_num)
  have s3 := size_add s2 l1
  obtain ⟨f1, e1⟩ := fma_op fd (b := dneg 0x3caf48ad494ea3e9#64) (c := l) (M := 1/2^60)
    (by unfold finite; decide) fl (by rw [w5]; exact s3.trans (by norm_num)) (by norm_num)
  rw [w5] at e1
  have g1 := size_near e1 s3
  have s1 : |(n:ℝ)*K| ≤ 137800*(3.42566/10^14) :=
    size_mul n1 (by unfold K; rw [abs_of_pos] <;> norm_num)
  obtain ⟨f2, e2⟩ := fma_op fk (b := 0x3d2348e4c44056f6#64) (M := 4.73/10^9)
    (by unfold finite; decide) f1 (by rw [hk, w3]; exact (size_add s1 g1).trans (by norm_num))
    (by norm_num)
  rw [hk, w3] at e2
  refine ⟨f2, ?_, (size_add s1 s3).trans (by norm_num)⟩
  have e : |(n*K + real64 (dfma d (dneg 0x3caf48ad494ea3e9#64) l)) -
      (n*K + (real64 d*T2 + real64 l))| ≤ 1/2^60/2^53 + 1/2^300 := by
    rw [add_sub_add_left_eq_sub]; exact e1
  exact (near_trans e2 e).trans (by norm_num)

/-- `x*log 10 = n*log 2/128 + r` with `r` in two words. -/
theorem reduce {x : W64} (fx : finite x) (h : |real64 x| ≤ 324) :
    let k := drint (dmul x 0x407a934f0979a371#64)
    let d := dsub x (dmul k 0x3f63441350a00000#64)
    let a := asif_m64_two_prod d 0x40026bb1bbb55516#64
    let r := asif_m64_fast_two_sum a.hi
      (dfma k 0x3d2348e4c44056f6#64 (dfma d (dneg 0x3caf48ad494ea3e9#64) a.lo))
    ∃ n : ℤ, (d2i32 k).toInt = n ∧ |n| ≤ 137800 ∧ finite r.hi ∧ finite r.lo ∧
      |real64 r.hi| ≤ 0.00271 ∧ |real64 r.lo| ≤ 1/2^61 ∧
      |real64 r.hi + real64 r.lo - (real64 x*log 10 - n*(log 2/128))| ≤ 1/2^78 := by
  intro k d a r
  obtain ⟨n, fk, hk, n1, near, far⟩ := index fx h
  obtain ⟨-, w2, -, w4, -⟩ := words
  obtain ⟨v1, v2, -⟩ := values
  have n2 := abs_le.mp n1
  have n3 : |(n:ℝ)| ≤ 137800 := by rw [← Int.cast_abs]; exact_mod_cast n1
  -- The product and the difference are exact.
  have m1 : |(n:ℝ)*H| ≤ 137800*0.0024 := size_mul n3 (by unfold H; rw [abs_of_pos] <;> norm_num)
  obtain ⟨fm, hm⟩ := (dmul_rounded fk (b := 0x3f63441350a00000#64)
    (by unfold finite; decide)).exact_of (m := n*2585827973) (e := -40)
    (by rw [hk, w2]; unfold H; push_cast; norm_num; ring)
    (by rw [abs_mul]; norm_num; omega) (by norm_num)
    (by rw [hk, w2]; exact (big (m1.trans (by norm_num))).trans up)
  rw [hk, w2] at hm
  have m2 := size_mul n3 v2
  have m3 : |(n:ℝ)*K| ≤ 137800*(3.42566/10^14) :=
    size_mul n3 (by unfold K; rw [abs_of_pos] <;> norm_num)
  have ten := Ten.ln10_bounds
  -- `(x - n*H)*log 10` and `x*log 10 - n*log 2/128` differ by `n*K`.
  have big' : |(real64 x - n*H)*log 10| ≤ 0.00270791 := by
    have q : |n*(H*log 10 - log 2/128) - n*K| ≤ 137800*(1/2^99) := by rw [← mul_sub]; exact m2
    have e := (abs_sub _ _).trans (add_le_add (size_near q m3) near)
    rw [show n*(H*log 10 - log 2/128) - (real64 x*log 10 - n*(log 2/128)) =
      -((real64 x - n*H)*log 10) by ring, abs_neg] at e
    exact e.trans (by norm_num)
  have near' : |real64 x - n*H| ≤ 0.00118 := by
    rw [abs_mul, abs_of_pos (show 0 < log 10 by linarith [ten.1])] at big'
    have := abs_nonneg (real64 x - n*H)
    by_contra c
    have c := not_le.mp c
    have := mul_lt_mul'' c ten.1 (by norm_num) (by norm_num)
    norm_num at this big'
    linarith
  obtain ⟨fd, hd⟩ := difference fx fm (B := n*2585827973*2^22)
    (by rw [hm]; unfold H; push_cast; norm_num; ring) (by
      by_cases z : n = 0
      · right; rw [hm, z]; simp
      · exact .inl (far z)) (by rw [hm]; exact near'.trans (by norm_num))
  change finite d at fd
  change real64 d = _ at hd
  rw [hm] at hd
  rw [← hd] at near' big'
  clear_value d
  -- The product with `log 10`.
  have t1 : |T1| ≤ 2.31 := by unfold T1; rw [abs_of_pos] <;> norm_num
  have p0 : |real64 d*T1| ≤ 0.002707911 := by
    have e : |T1 - log 10| ≤ 1/2^50 := by
      have v := abs_le.mp v1
      unfold T2 at v
      norm_num at v
      rw [abs_le]; constructor <;> norm_num <;> linarith [v.1, v.2]
    have e := size_mul near' e
    rw [mul_sub] at e
    have := size_near e big'
    exact this.trans (by norm_num)
  obtain ⟨⟨fa, fl⟩, ha, pe, pl⟩ := two_prod fd (b := 0x40026bb1bbb55516#64)
    (by unfold finite; decide) (by rw [w4]; exact range p0 (by norm_num))
  rw [w4] at pe pl
  change finite a.hi at fa
  change finite a.lo at fl
  change |real64 a.hi + real64 a.lo - _| ≤ _ at pe
  change |real64 a.lo| ≤ _ at pl
  have ti := ExpCore.small
  have pl : |real64 a.lo| ≤ 1/2^61 := by
    refine pl.trans ((add_le_add (div_le_div_of_nonneg_right p0 (by positivity))
      (mul_le_mul_of_nonneg_left ti (by norm_num))).trans (by norm_num))
  clear_value a
  have pe := pe.trans ti
  have ah : |real64 a.hi| ≤ 0.00270792 := by
    have := (abs_sub _ _).trans (add_le_add (size_near pe p0) pl)
    rw [show real64 a.hi + real64 a.lo - real64 a.lo = real64 a.hi by ring] at this
    exact this.trans (by norm_num)
  obtain ⟨ft, e1, e2⟩ := second fk hk n3 fd near' fl pl
  obtain ⟨f1, f2, h1, h2, h3⟩ := pair fa ft ah e1 e2
  refine ⟨n, d2i32_int hk (by omega) (by omega), n1, f1, f2, h1, h2, ?_⟩
  -- The sum of the parts.
  have c1 := size_mul near' v1
  have g : (real64 a.hi + (n*K + (real64 d*T2 + real64 a.lo))) -
      (real64 x*log 10 - n*(log 2/128)) =
      real64 a.hi + real64 a.lo - real64 d*T1 + real64 d*(T1 + T2 - log 10) +
        -(n*(H*log 10 - log 2/128 - K)) := by
    rw [hd]; ring
  have m2' := m2
  rw [← abs_neg] at m2'
  have g' := size_add (size_add pe c1) m2'
  rw [← g] at g'
  exact (near_trans h3 g').trans (by norm_num)

private theorem top_words : real64 0x40734413509f79fe#64 = 0x134413509f79fe/2^44 ∧
    real64 0x40734413509f79ff#64 = 0x134413509f79ff/2^44 := by
  constructor
  · rw [const (m := 0x134413509f79fe) (k := 1030) (n := 44) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x134413509f79ff) (k := 1030) (n := 44) (by decide +kernel) (by norm_num)]
    norm_num

/-- `1024 * log₁₀ 2` is between two words that follow each other. -/
theorem top_bounds : (0x134413509f79fe/2^44 : ℝ) * log 10 ≤ 1024 * log 2 - 1/2^46 ∧
    1024 * log 2 ≤ (0x134413509f79ff/2^44 : ℝ) * log 10 := by
  have a := abs_le.mp ExpTable.ln2_near
  have b := abs_le.mp Ten.ln10_near
  unfold ExpTable.ln2 at a
  unfold Ten.ln10 at b
  norm_num at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem exp_top : exp (1024 * log 2) = 2^1024 := by
  rw [mul_comm, ← rpow_def_of_pos (by norm_num)]; norm_cast

theorem ten_exp (t : ℝ) : (10:ℝ)^t = exp (t * log 10) := by
  rw [rpow_def_of_pos (by norm_num), mul_comm]

theorem mantissa_ten : Mantissa (0x280000000000000#64) := by constructor <;> decide

theorem scaled_ten : scaled 0x280000000000000#64 3#32 = 10 := by
  rw [scaled, show (0x280000000000000#64).toNat = 5*2^55 from rfl,
    show (3#32).toInt = 3 from rfl]
  norm_num

theorem power_ten (x : W64) : PowerRound.power x 0x280000000000000#64 3#32 = 10^(real64 x) := by
  rw [PowerRound.power, lnBase, ite_eq_right (by decide), scaled_ten, ten_exp]

/-- The path without an early result. -/
theorem main {x : W64} (fx : finite x) (lo : -324 < real64 x)
    (hi : real64 x ≤ 0x134413509f79fe/2^44) (n23 : real64 x ≠ 23) :
    ∃ n y, Nearest64 (10^(real64 x)) y ∧ ∀ fuel ≥ n,
      (let k : W64 := drint (dmul x 0x407a934f0979a371#64)
       let n : W := d2i32 k
       let d : W64 := dsub x (dmul k 0x3f63441350a00000#64)
       let a : Sdd := asif_m64_two_prod d 0x40026bb1bbb55516#64
       let low : W64 := dfma k 0x3d2348e4c44056f6#64 (dfma d (dneg 0x3caf48ad494ea3e9#64) a.lo)
       let r : Sdd := asif_m64_fast_two_sum a.hi low
       let p : Sdd := asif_m64_exp_core r.hi r.lo (n &&& 127#32)
       asif_m64_power_round fuel p (n.sshiftRight 7) x 0x280000000000000#64 3#32) = some y := by
  extract_lets k w d a low r p
  have size : |real64 x| ≤ 324 := by
    norm_num at hi; rw [abs_le]; constructor <;> linarith
  obtain ⟨n, hw, n1, g1, g2, h1, h2, h3⟩ := reduce fx size
  obtain ⟨j1, j2, j3⟩ := ExpStep.split_word hw
  have n1 := abs_le.mp n1
  have e := power_ten x
  have c : PowerRound.Close p (w.sshiftRight 7)
      (PowerRound.power x 0x280000000000000#64 3#32) := by
    refine ExpStep.close g1 g2 h1 h2 j3 h3 ?_
    have two (t : ℝ) : (2:ℝ)^t = exp (log 2 * t) := rpow_def_of_pos (by norm_num) t
    rw [e, j2, ← rpow_intCast, two, two, ten_exp, ← exp_sub, ← exp_add]
    congr 1
    have a : (((w &&& 127#32).toNat : ℤ) : ℝ) = ((n % 128 : ℤ) : ℝ) := by rw [j1]
    have b : (n:ℝ) = 128 * ((n/128 : ℤ) : ℝ) + ((n%128 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 128).symm
    rw [Int.cast_natCast] at a
    rw [a, b]
    ring
  have top : (10:ℝ)^(real64 x) ≤ 2^1024 * (1 - 1/2^50) := by
    rw [← exp_top, ten_exp]
    have := Ten.ln10_bounds.1
    exact ExpStep.exp_below ((mul_le_mul_of_nonneg_right hi (by linarith)).trans top_bounds.1)
  obtain ⟨N, y, hy, all⟩ := PowerRound.round_spec c (by rw [j2]; omega) (by rw [j2]; omega)
    (by rw [e]; exact top) (size.trans_lt (by norm_num)) (.inr mantissa_ten) (fun j => by
      obtain ⟨m, q, hx, -, -, -, -⟩ := mantissa fx
      rw [e, hx]
      exact ten_rpow_ne_cut (by rw [← hx]; exact n23) j)
  rw [e] at hy
  exact ⟨N, y, hy, all⟩

private theorem c324 : real64 (dneg 0x4074400000000000#64) = -324 := by
  rw [real64_dneg, const (m := 324) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
  norm_num

private theorem c23 : real64 0x4037000000000000#64 = 23 := by
  rw [const (m := 23) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
  norm_num

/-- **`as_if_exp10_cr` returns the rounding of `10^x`** for every finite `x`, for every large enough
number of steps. Overflow gives infinity. -/
theorem _root_.AsIfReal.Math64.exp10_correct {x : W64} (fx : finite x) :
    ∃ n y, Nearest64 ((10:ℝ)^(real64 x)) y ∧ ∀ fuel ≥ n, as_if_exp10_cr fuel x = some y := by
  have f1 : finite (dneg 0x4074400000000000#64) := by unfold finite; decide
  have f2 : finite 0x40734413509f79fe#64 := by unfold finite; decide
  have f3 : finite 0x4037000000000000#64 := by unfold finite; decide
  have lo := dlt_iff f1 fx
  have hi := dle_iff fx f2
  have eq := deq_iff fx f3
  rw [c324] at lo
  rw [c23] at eq
  have p := dlt_iff finite_zero fx
  have m := dlt_iff fx finite_zero
  rw [real64_zero] at p m
  obtain ⟨t1, t2⟩ := top_words
  have ten := Ten.ln10_bounds
  unfold as_if_exp10_cr
  by_cases h1 : -324 < real64 x
  · by_cases h2 : real64 x ≤ real64 0x40734413509f79fe#64
    · rw [lo.mpr h1, hi.mpr h2]
      by_cases h3 : real64 x = 23
      · rw [eq.mpr h3, h3]
        refine ⟨0, _, ?_, fun _ _ => rfl⟩
        rw [show (23:ℝ) = ((23:ℕ):ℝ) by norm_num, rpow_natCast]
        exact ten_23
      · rw [Bool.eq_false_iff.mpr (mt eq.mp h3)]
        exact main fx h1 (by rw [← t1]; exact h2) h3
    · have h3 := (ExpStep.border (x := x) (c := 0x40734413509f79fe#64)
        (d := 0x40734413509f79ff#64) (by decide) (by decide)).2 (not_le.mp h2)
      rw [t2] at h3
      rw [lo.mpr h1, Bool.eq_false_iff.mpr (mt hi.mp h2), p.mpr (by norm_num at h3; linarith)]
      refine ⟨0, _, ExpStep.nearest_inf ?_, fun _ _ => rfl⟩
      rw [← exp_top, ten_exp]
      exact exp_le_exp.mpr
        (top_bounds.2.trans (mul_le_mul_of_nonneg_right h3 (by linarith [ten.1])))
  · have h1 := not_lt.mp h1
    rw [Bool.eq_false_iff.mpr (mt lo.mp (not_lt.mpr h1)), m.mpr (by linarith),
      Bool.eq_false_iff.mpr (mt p.mp (not_lt.mpr (by linarith))), Bool.and_false]
    refine ⟨0, _, ExpStep.nearest_zero ?_, fun _ _ => rfl⟩
    rw [← rpow_intCast, rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ten_exp]
    refine exp_le_exp.mpr ?_
    have a := ExpTable.ln2_bounds.2
    have b := mul_le_mul_of_nonneg_right h1 (show 0 ≤ log 10 by linarith [ten.1])
    push_cast
    norm_num at a ten
    linarith [ten.1]

/-- `10^∞ = ∞`, `10^(-∞) = 0`, and a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.exp10_special (fuel : ℕ) :
    as_if_exp10_cr fuel 0x7ff0000000000000#64 = some 0x7ff0000000000000#64 ∧
    as_if_exp10_cr fuel 0xfff0000000000000#64 = some 0x0000000000000000#64 ∧
    ∀ x, isNaN x → as_if_exp10_cr fuel x = some 0x7ff8000000000000#64 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · unfold as_if_exp10_cr
    rw [show dle 0x7ff0000000000000#64 0x40734413509f79fe#64 = false by decide +kernel,
      show dlt 0x0000000000000000#64 0x7ff0000000000000#64 = true by decide +kernel, Bool.false_and]
    rfl
  · unfold as_if_exp10_cr
    rw [show dlt (dneg 0x4074400000000000#64) 0xfff0000000000000#64 = false by decide +kernel,
      show dlt 0x0000000000000000#64 0xfff0000000000000#64 = false by decide +kernel,
      show dlt 0xfff0000000000000#64 0x0000000000000000#64 = true by decide +kernel, Bool.and_false]
    rfl
  · unfold as_if_exp10_cr
    have l (b : W64) : dlt b x = false ∧ dlt x b = false :=
      ⟨(compare_nan (.inr h)).1, (compare_nan (.inl h)).1⟩
    rw [(l _).1, (l 0x0000000000000000#64).1, (l 0x0000000000000000#64).2, Bool.and_false,
      show dadd x x = _ from (nan_result (.inl h) 0#64).1]
    rfl

end AsIfReal.Math64.Exp10
