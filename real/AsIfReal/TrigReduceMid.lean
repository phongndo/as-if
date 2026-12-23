import AsIfReal.TrigReduceFar
import AsIfReal.TrigPi

/-!
The branch of `asif_mc_trig_reduce` with three words of `π/2`. The first two steps are exact; only the last word of `π/2` is rounded.
-/

namespace AsIfReal.Trig.Reduce
open Real AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trig.Reduce Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Exact pairs -/

theorem pair_negative {x : ℤ} {r : DF} (p : Pair x r) : Pair (-x) ⟨fneg r.hi, fneg r.lo⟩ := by
  have a : val (fneg r.hi) = -val r.hi := neg_val _
  have b : val (fneg r.lo) = -val r.lo := neg_val _
  refine ⟨finite_neg p.hi, finite_neg p.lo, ?_, ?_⟩
  · have := p.sum
    dsimp only; rw [a, b]; omega
  · dsimp only; rw [a]; exact p.near.negate

theorem round_scaled (n : ℕ) : round F (2^149) (2^149*n) = round F 1 n := by
  have p : 0 < 2^149 := by decide
  apply Nat.le_antisymm
  · exact round_mono F p (by decide) (by omega)
  · exact round_mono F (by decide) p (by omega)

/-- A product that is a multiple of the last place is exact. -/
theorem prod_pair {a b : W} {x : ℤ} (fa : finite a) (fb : finite b) (fp : finite (fmul a b))
    (e : val a * val b = 2^149*x) : Alg.Pair x (asif_df_2prod a b) := by
  have sc : Product.scale F = 2^149 := by decide
  have sc' : ((Product.scale F : ℕ) : ℤ) = 2^149 := by rw [sc]; norm_num
  have r := product_result fa fb fp
  have ex := r.exact.mpr ⟨x, by rw [e, sc']⟩
  have n : (val a * val b).natAbs = 2^149 * x.natAbs := by rw [e, Int.natAbs_mul]; rfl
  have rd : round F (Product.scale F) (val a * val b).natAbs = round F 1 x.natAbs := by rw [n, sc, round_scaled]
  refine ⟨fp, r.low, ?_, ?_⟩
  · rw [e, sc'] at ex
    exact (mul_left_cancel₀ (by norm_num) ex).symm
  · obtain ⟨fin, mag, pos, neg⟩ := r.product
    rw [rd] at fin mag
    refine ⟨fin, mag, fun h => pos ?_, fun h => neg ?_⟩
    · rw [e]; exact mul_nonneg (by norm_num) h
    · rw [e]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

/-! ### Exact sums -/

/-- Rounding keeps the divisibility by a power of two. -/
theorem rn_dvd {x : ℤ} {w : W} {k : ℕ} (fw : finite w) (r : RN F x (val w)) (hk : k ≤ 200) (d : (2:ℤ)^k ∣ x) : (2:ℤ)^k ∣ val w := by
  obtain ⟨y, hy⟩ := d
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2^k := ⟨_, rfl⟩
  have cast : (2:ℤ)^k = (K:ℤ) := by rw [hK]; push_cast; rfl
  have ax : x.natAbs = y.natAbs*2^k := by rw [hy, Int.natAbs_mul, cast, Int.natAbs_natCast, hK, Nat.mul_comm]
  by_cases c : y.natAbs ≤ 2^24
  · rw [r.exact (fits_of y.natAbs k ax c (by omega))]; exact ⟨y, hy⟩
  · have big : 2^24*K ≤ x.natAbs := by rw [ax, ← hK]; exact Nat.mul_le_mul_right _ (by omega)
    have f1 : Fits F ((2^24*K : ℕ):ℤ) := fits_of (2^24) k (by rw [Int.natAbs_natCast, hK]) le_rfl (by omega)
    have f2 : Fits F (-((2^24*K : ℕ):ℤ)) := fits_of (2^24) k (by rw [Int.natAbs_neg, Int.natAbs_natCast, hK]) le_rfl (by omega)
    have b1 := r.best f1
    have b2 := r.best f2
    have large : 2^24*K ≤ (val w).natAbs := by omega
    obtain ⟨m, s, e, hm, -, -⟩ := mantissa fw
    rw [e, hK] at large
    have : k ≤ s := by
      by_contra no
      have := Nat.mul_le_mul hm.le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ k))
      have p : 0 < 2^s := Nat.two_pow_pos s
      have q := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : s < k)
      have : m*2^s < 2^24*2^k := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm p) (Nat.mul_le_mul_left _ q.le)
      omega
    apply Int.natAbs_dvd_natAbs.mp
    rw [e, cast, Int.natAbs_natCast, hK]
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 this) m

/-- A word from 1/2 on is a multiple of `2^-24`. -/
theorem grid_half {x : W} (fx : finite x) (h : 2^148 ≤ val x) : (2:ℤ)^125 ∣ val x := by
  obtain ⟨m, s, e, hm, -, -⟩ := mantissa fx
  have : 125 ≤ s := by
    by_contra no
    have p := Nat.mul_le_mul (by omega : m ≤ 2^24-1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 124))
    rw [← e] at p
    omega
  apply Int.natAbs_dvd_natAbs.mp
  rw [e]
  exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 this) m

theorem two_exact {a b : W} (fa : finite a) (fb : finite b) (h : |real a| + |real b| ≤ 2^126) (fit : Fits F (val a + val b)) :
    finite (asif_df_2sum a b).hi ∧ finite (asif_df_2sum a b).lo ∧ val (asif_df_2sum a b).hi = val a + val b ∧
      val (asif_df_2sum a b).lo = 0 := by
  have p := two_pair fa fb h
  have e := p.near.exact fit
  have s := p.sum
  exact ⟨p.hi, p.lo, e, by omega⟩

/-- `x` plus a pair, when the high parts cancel and the result is one word. -/
theorem add_word {x : W} {r : DF} (fx : finite x) (rh : finite r.hi) (rl : finite r.lo) (size : |real r.hi| + |real x| ≤ 2^126)
    (f1 : Fits F (val r.hi + val x)) (f2 : Fits F (val r.hi + val x + val r.lo))
    (order : (val r.lo).natAbs ≤ (val r.hi + val x).natAbs ∨ val r.hi + val x = 0) :
    finite (asif_df_add_f r x).hi ∧ finite (asif_df_add_f r x).lo ∧ val (asif_df_add_f r x).hi = val r.hi + val x + val r.lo ∧
      val (asif_df_add_f r x).lo = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := two_exact rh fx size f1
  change finite (asif_df_fast2sum (asif_df_2sum r.hi x).hi (fadd (asif_df_2sum r.hi x).lo r.lo)).hi ∧
    finite (asif_df_fast2sum (asif_df_2sum r.hi x).hi (fadd (asif_df_2sum r.hi x).lo r.lo)).lo ∧
    val (asif_df_fast2sum (asif_df_2sum r.hi x).hi (fadd (asif_df_2sum r.hi x).lo r.lo)).hi = _ ∧
    val (asif_df_fast2sum (asif_df_2sum r.hi x).hi (fadd (asif_df_2sum r.hi x).lo r.lo)).lo = 0
  generalize asif_df_2sum r.hi x = s at *
  obtain ⟨b1, b2⟩ := fadd_exact a2 rl (by rw [a4, Int.zero_add]; exact fits rl)
  rw [a4, Int.zero_add] at b2
  generalize fadd s.lo r.lo = l at *
  have c := fadd_exact a1 b1 (by rw [a3, b2]; exact f2)
  have p := pair_fast a1 b1 c.1 (by rw [a3, b2]; exact order)
  rw [a3, b2] at p
  have e := p.near.exact f2
  have s := p.sum
  exact ⟨p.hi, p.lo, e, by omega⟩

theorem sum_small {X Y sh sl bh bl : ℤ} (s : sh + sl = X + bh) (b : bh + bl = Y) (s0 : 2^24*sl.natAbs ≤ sh.natAbs)
    (b0 : 2^24*bl.natAbs ≤ bh.natAbs) (x0 : X.natAbs ≤ 2^149) (y0 : Y.natAbs ≤ 2^139) (far : 2^118 ≤ (X+Y).natAbs) :
    (sl + bl).natAbs ≤ 2^126 ∧ (sl + bl).natAbs ≤ sh.natAbs := by
  have c1 : bl.natAbs ≤ 2^116 := by omega
  have c2 : sl.natAbs ≤ 2^125 + 2^117 := by omega
  constructor
  · omega
  · by_contra no
    have : sh.natAbs ≤ 2^117 := by omega
    omega

/-- A word plus a pair on a common grid is exact. -/
theorem add_grid {a b : DF} {X Y : ℤ} (ah : finite a.hi) (al : finite a.lo) (hX : val a.hi = X) (h0 : val a.lo = 0) (pb : Pair Y b)
    (dX : (2:ℤ)^102 ∣ X) (dY : (2:ℤ)^102 ∣ Y) (x0 : X.natAbs ≤ 2^149) (y0 : Y.natAbs ≤ 2^139) (far : 2^118 ≤ (X+Y).natAbs) :
    Pair (X+Y) (asif_df_add a b) := by
  have dh : (2:ℤ)^102 ∣ val b.hi := rn_dvd pb.hi pb.near (by decide) dY
  have dl : (2:ℤ)^102 ∣ val b.lo := by
    have := Int.dvd_sub dY dh
    rwa [show Y - val b.hi = val b.lo by have := pb.sum; omega] at this
  have bs := pb.small
  have bsum := pb.sum
  have r1 : |real a.hi| ≤ 1 := by
    unfold real
    rw [hX, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_one₀ (by positivity), abs_int]
    exact_mod_cast x0
  have r2 : |real b.hi| ≤ 1 := by
    unfold real
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_one₀ (by positivity), abs_int]
    exact_mod_cast (show (val b.hi).natAbs ≤ 2^149 by omega)
  have r3 : |real b.lo| ≤ 1 := by
    unfold real
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_one₀ (by positivity), abs_int]
    exact_mod_cast (show (val b.lo).natAbs ≤ 2^149 by omega)
  have r4 : |real a.lo| = 0 := by unfold real; rw [h0]; simp
  have ps := two_pair ah pb.hi (by norm_num at *; linarith)
  obtain ⟨t1, t2, t3, t4⟩ := two_exact al pb.lo (by rw [r4]; norm_num at *; linarith) (by rw [h0, Int.zero_add]; exact fits pb.lo)
  rw [h0, Int.zero_add] at t3
  rw [hX] at ps
  change Pair (X+Y) (asif_df_fast2sum
    (asif_df_fast2sum (asif_df_2sum a.hi b.hi).hi (fadd (asif_df_2sum a.hi b.hi).lo (asif_df_2sum a.lo b.lo).hi)).hi
    (fadd (asif_df_fast2sum (asif_df_2sum a.hi b.hi).hi (fadd (asif_df_2sum a.hi b.hi).lo (asif_df_2sum a.lo b.lo).hi)).lo
      (asif_df_2sum a.lo b.lo).lo))
  generalize asif_df_2sum a.hi b.hi = s at *
  generalize asif_df_2sum a.lo b.lo = t at *
  have ssum := ps.sum
  have dsh : (2:ℤ)^102 ∣ val s.hi := rn_dvd ps.hi ps.near (by decide) (Int.dvd_add dX dh)
  have dsl : (2:ℤ)^102 ∣ val s.lo := by
    have := Int.dvd_sub (Int.dvd_add dX dh) dsh
    rwa [show X + val b.hi - val s.hi = val s.lo by omega] at this
  obtain ⟨m1, m2⟩ := sum_small ssum bsum ps.small bs x0 y0 far
  have fit : Fits F (val s.lo + val b.lo) := by
    obtain ⟨c, hc⟩ := Int.dvd_add dsl dl
    have e : (val s.lo + val b.lo).natAbs = c.natAbs*2^102 := by rw [hc, Int.natAbs_mul, Nat.mul_comm]; rfl
    exact fits_of c.natAbs 102 e (by omega) (by decide)
  obtain ⟨l1, l2⟩ := fadd_exact ps.lo t1 (by rw [t3]; exact fit)
  rw [t3] at l2
  generalize fadd s.lo t.hi = l at *
  have u := pair_fast ps.hi l1 (fadd_finite ps.hi l1 (by rw [l2]; have := ps.small; omega)) (by rw [l2]; exact .inl m2)
  rw [l2, show val s.hi + (val s.lo + val b.lo) = X+Y by omega] at u
  generalize asif_df_fast2sum s.hi l = v at *
  obtain ⟨n1, n2⟩ := fadd_exact u.lo t2 (by rw [t4, Int.add_zero]; exact fits u.lo)
  rw [t4, Int.add_zero] at n2
  generalize fadd v.lo t.lo = n at *
  have us := u.small
  have usum := u.sum
  have z := pair_fast u.hi n1 (fadd_finite u.hi n1 (by rw [n2]; omega)) (by rw [n2]; exact .inl (by omega))
  rwa [n2, usum] at z

/-! ### The three words of `π/2` -/

def H1 : ℚ := 13176795/2^23
def H2 : ℚ := -6151831/2^47
def H3 : ℚ := -16198893/2^73

theorem words_rat : |piT/2 - (H1+H2+H3)| ≤ 1/2^76 - 1/2^320 := by decide +kernel

theorem half_pi : |π/2 - ((H1:ℝ)+H2+H3)| ≤ 1/2^76 := by
  have a : |(piT:ℝ)/2 - ((H1:ℝ)+H2+H3)| ≤ 1/2^76 - 1/2^320 := by
    have := (Rat.cast_le (K := ℝ)).mpr words_rat; push_cast at this; exact this
  have b := pi_near
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2, (by positivity : (0:ℝ) < 1/2^320)]

theorem word_vals : (finite 0x3fc90fdb#32 ∧ val 0x3fc90fdb#32 = 13176795*2^126) ∧ (finite 0xb33bbd2e#32 ∧ val 0xb33bbd2e#32 = -6151831*2^102) ∧
    (finite 0xa6f72ced#32 ∧ val 0xa6f72ced#32 = -16198893*2^76) ∧ (finite 0x3f22f983#32 ∧ val 0x3f22f983#32 = 10680707*2^125) := by
  decide +kernel

/-- The quadrant `n`, and the rest. -/
theorem nearest_quadrant {x : W} (fx : finite x) (x0 : 0.785 ≤ real x) (x1 : real x ≤ 2^15) : ∃ n : ℕ, n ≤ 20862 ∧
    finite (rintf (fmul x 0x3f22f983#32)) ∧ val (rintf (fmul x 0x3f22f983#32)) = n*2^149 ∧
      toInt (rintf (fmul x 0x3f22f983#32)) = BitVec.ofNat 32 n ∧ |real x - n*(π/2)| ≤ 0.79 := by
  obtain ⟨-, -, -, fi, vi⟩ := word_vals
  have ri : real 0x3f22f983#32 = 10680707/2^24 := by unfold real; rw [vi]; norm_num
  have ax : |real x * real 0x3f22f983#32| = real x*(10680707/2^24) := by rw [ri]; exact abs_of_nonneg (by positivity)
  obtain ⟨fa, na⟩ := mul_real fx fi (by rw [ax]; norm_num at *; linarith)
  rw [ax, ri] at na
  generalize fmul x 0x3f22f983#32 = a at *
  have na' := abs_le.mp na
  have a0 : 0.4 ≤ real a := by norm_num at *; linarith [na'.1]
  have a1 : real a ≤ 20861.5 := by norm_num at *; linarith [na'.2]
  have small : (val a).natAbs ≤ 2^170 := by
    have : |real a| ≤ 2^21 := by rw [abs_of_nonneg (by linarith)]; norm_num at *; linarith
    unfold real at this
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity), abs_int] at this
    have : ((val a).natAbs : ℝ) ≤ ((2^170 : ℕ):ℝ) := this.trans (by norm_num)
    exact_mod_cast this
  obtain ⟨n, f, v, i, b1, b2⟩ := rint_spec fa small
  have r1 : 2*real a - 1 ≤ 2*n := by
    have : (2*(val a:ℝ) - 2^149) ≤ 2*(n*2^149) := by exact_mod_cast b1
    unfold real
    rw [← mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^149)]
    calc _ = 2*(val a:ℝ) - 2^149 := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have r2 : 2*(n:ℝ) ≤ 2*real a + 1 := by
    have : (2*((n:ℝ)*2^149)) ≤ 2*(val a:ℝ) + 2^149 := by exact_mod_cast b2
    unfold real
    rw [← mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^149)]
    calc _ = 2*((n:ℝ)*2^149) := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  have n0 : 0 ≤ n := by
    have : (-1:ℝ) < n := by linarith
    have : (-1:ℤ) < n := by exact_mod_cast this
    omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le n0
  have m1 : m ≤ 20862 := by
    have : (m:ℝ) ≤ ((20862 : ℕ):ℝ) := by push_cast at r2 ⊢; norm_num at a1; linarith
    exact_mod_cast this
  refine ⟨m, m1, f, v, by rw [i, BitVec.ofInt_natCast], ?_⟩
  push_cast at r1 r2
  have hp := abs_le.mp half_pi
  have q1 : |1 - 10680707/2^24*(π/2)| ≤ 5/10^8 := by
    unfold H1 H2 H3 at hp
    rw [abs_le]; norm_num at hp ⊢
    constructor <;> linarith [hp.1, hp.2]
  have p2 : π/2 ≤ 1.5708 := by linarith [Real.pi_lt_d4]
  have p0 : (0:ℝ) < π/2 := by positivity
  have e : real x - m*(π/2) = real x*(1 - 10680707/2^24*(π/2)) - (real a - real x*(10680707/2^24))*(π/2) + (real a - m)*(π/2) := by ring
  have t1 : |real x*(1 - 10680707/2^24*(π/2))| ≤ 2^15*(5/10^8) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ real x)]; gcongr
  have t2 : |(real a - real x*(10680707/2^24))*(π/2)| ≤ 0.0013*1.5708 := by
    rw [abs_mul, abs_of_pos p0]
    exact mul_le_mul (na.trans (by norm_num at *; linarith)) p2 p0.le (by norm_num)
  have t3 : |(real a - m)*(π/2)| ≤ 1/2*1.5708 := by
    rw [abs_mul, abs_of_pos p0]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) p2 p0.le (by norm_num)
  rw [e]
  have s1 := abs_add_le (real x*(1 - 10680707/2^24*(π/2)) - (real a - real x*(10680707/2^24))*(π/2)) ((real a - m)*(π/2))
  have s2 := abs_sub (real x*(1 - 10680707/2^24*(π/2))) ((real a - real x*(10680707/2^24))*(π/2))
  norm_num [-abs_mul] at *; linarith

theorem int_le {u v : ℤ} (h : (u:ℝ)/2^149 ≤ (v:ℝ)/2^149) : u ≤ v := by
  rw [div_le_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

theorem natAbs_le_real {u : ℤ} {n : ℕ} (h : |(u:ℝ)/2^149| ≤ (n:ℝ)/2^149) : u.natAbs ≤ n := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_div_iff_of_pos_right (by positivity), abs_int] at h
  exact_mod_cast h

/-- `x` minus the first product is one word. -/
theorem first_step {x : W} {p : DF} {n : ℕ} (fx : finite x) (x0 : 0.785 ≤ real x) (xv : 13176795*2^125 ≤ val x) (x1 : real x ≤ 2^15)
    (P1 : Pair (-(n*(13176795*2^126))) p) (tn : |real x - n*(π/2)| ≤ 0.79) (n1 : n ≤ 20862)
    (mb : n ≠ 0 → |real p.hi + n*(13176795/2^23)| ≤ 1/2^20*(n:ℝ)) : (val x - n*(13176795*2^126)).natAbs ≤ 2^149 ∧
      finite (asif_df_add_f p x).hi ∧ finite (asif_df_add_f p x).lo ∧ val (asif_df_add_f p x).hi = val x - n*(13176795*2^126) ∧
      val (asif_df_add_f p x).lo = 0 := by
  have n1r : (n:ℝ) ≤ 20862 := by exact_mod_cast n1
  have n0r : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have c1 := Real.pi_gt_d20
  have c2 := Real.pi_lt_d20
  have g1 : (n:ℝ)*(13176795/2^23) ≤ n*(π/2) + 0.01 := by
    have : (n:ℝ)*(13176795/2^23 - π/2) ≤ 20862*(1/2^24) := by
      apply mul_le_mul n1r _ _ (by norm_num) <;> norm_num at * <;> linarith
    norm_num at *; linarith
  have g2 : (n:ℝ)*(π/2) ≤ n*(13176795/2^23) := by
    apply mul_le_mul_of_nonneg_left _ n0r; norm_num at *; linarith
  have t1 := abs_le.mp tn
  have small : (val x - n*(13176795*2^126)).natAbs ≤ 2^149 := by
    apply natAbs_le_real
    have e : ((val x - n*(13176795*2^126) : ℤ):ℝ)/2^149 = real x - n*(13176795/2^23) := by unfold real; push_cast; ring
    rw [e, abs_le]
    norm_num at *; constructor <;> linarith [t1.1, t1.2]
  have fit : Fits F (val x - n*(13176795*2^126)) := by
    obtain ⟨c, hc⟩ := grid_half fx (by omega)
    have e : (val x - n*(13176795*2^126)).natAbs = (c - n*(13176795*2)).natAbs*2^125 := by
      rw [hc, show (2:ℤ)^125*c - n*(13176795*2^126) = 2^125*(c - n*(13176795*2)) by ring, Int.natAbs_mul, Nat.mul_comm]; rfl
    exact fits_of _ 125 e (by omega) (by decide)
  have ps := P1.sum
  rcases Nat.eq_zero_or_pos n with z | pos
  · subst z
    have hz := P1.near.exact (by simpa using Fits.zero F)
    have h0 : val p.hi = 0 := by simpa using hz
    have l0 : val p.lo = 0 := by rw [h0] at ps; simpa using ps
    have r0 : |real p.hi| = 0 := by unfold real; rw [h0]; simp
    have b := add_word fx P1.hi P1.lo (by rw [r0, abs_of_nonneg (by norm_num at *; linarith)]; norm_num at *; linarith)
      (by rw [h0, Int.zero_add]; exact fits fx) (by rw [h0, l0, Int.zero_add, Int.add_zero]; exact fits fx) (.inl (by rw [l0]; exact Nat.zero_le _))
    refine ⟨small, b.1, b.2.1, ?_, b.2.2.2⟩
    rw [b.2.2.1, h0, l0]; simp
  · have p1 : (1:ℝ) ≤ n := by exact_mod_cast pos
    have m := abs_le.mp (mb (by omega))
    have low : real p.hi < 0 := by have := m.2; norm_num at this; linarith
    have hneg : val p.hi < 0 := by
      by_contra no
      have : (0:ℝ) ≤ real p.hi := by unfold real; exact div_nonneg (by exact_mod_cast (not_lt.mp no)) (by positivity)
      linarith
    have ratio1 : -val p.hi ≤ 2*val x := by
      by_cases two : 2 ≤ n
      · apply int_le
        have p2 : (2:ℝ) ≤ n := by exact_mod_cast two
        have e1 : ((-val p.hi : ℤ):ℝ)/2^149 = -real p.hi := by unfold real; push_cast; ring
        have e2 : ((2*val x : ℤ):ℝ)/2^149 = 2*real x := by unfold real; push_cast; ring
        rw [e1, e2]
        have g3 : (n:ℝ)*3.14 ≤ 2*(n*(π/2)) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (3.14:ℝ) ≤ π) n0r
          linarith
        have a1 := m.1; have a2 := t1.1; norm_num at a1 a2 g3 ⊢; linarith
      · obtain rfl : n = 1 := by omega
        have := P1.near.exact (fits_of 13176795 126 (by decide +kernel) (by decide) (by decide))
        push_cast at this
        omega
    have ratio2 : val x ≤ 2*(-val p.hi) := by
      apply int_le
      have e1 : ((val x : ℤ):ℝ)/2^149 = real x := rfl
      have e2 : ((2*(-val p.hi) : ℤ):ℝ)/2^149 = -2*real p.hi := by unfold real; push_cast; ring
      rw [e1, e2]
      have a1 := m.2; have a2 := t1.2; norm_num at a1 a2 g1 g2 ⊢; linarith
    have q := pair_negative P1
    have qs := q.sum
    dsimp only at qs
    rw [← qs] at q
    have hv : val (fneg p.hi) = -val p.hi := neg_val _
    have lv : val (fneg p.lo) = -val p.lo := neg_val _
    obtain ⟨u1, u2, u3⟩ := cancel fx q (.inl ⟨by omega, by omega⟩) (by omega) (by omega)
    have f1 : Fits F (val p.hi + val x) := by
      have := fits u1
      rwa [u2, hv, show val x - -val p.hi = val p.hi + val x by omega] at this
    have size : |real p.hi| + |real x| ≤ 2^126 := by
      rw [abs_of_neg low, abs_of_nonneg (by norm_num at *; linarith)]
      norm_num at *; linarith [m.1]
    have b := add_word fx P1.hi P1.lo size f1
      (by rw [show val p.hi + val x + val p.lo = val x - n*(13176795*2^126) by omega]; exact fit) (by omega)
    refine ⟨small, b.1, b.2.1, ?_, b.2.2.2⟩
    rw [b.2.2.1]; omega

/-! ### The estimates -/

/-- `y` is `x` minus two words of `k*(π/2)`, `q` the third word. -/
theorem mid_parts {N X t y q : ℝ} (n0 : 0 ≤ N) (n1 : N ≤ 20862) (x0 : 0.785 ≤ X) (ht : t = X - N*(π/2)) (tn : |t| ≤ 0.79) (far : 1/2^30 ≤ |t|)
    (hy : y = X - N*(13176795/2^23) + N*(6151831/2^47)) (nq : |q - N*(16198893/2^73)| ≤ 8388609/2^47*(N*(16198893/2^73)) + 1/2^149) :
    1/2^31 ≤ |y| ∧ |y| ≤ 1 ∧ |y - t| ≤ 0.01*(X/2^40) ∧ |y + q - t| ≤ 0.7*(X/2^72) ∧ |q| ≤ 1/2^32 := by
  have hp := abs_le.mp half_pi
  rw [show (H1:ℝ) = 13176795/2^23 by unfold H1; norm_num, show (H2:ℝ) = -6151831/2^47 by unfold H2; norm_num,
    show (H3:ℝ) = -16198893/2^73 by unfold H3; norm_num] at hp
  have xn : N ≤ 1.278*X := by
    have := (abs_le.mp tn).1
    have c := Real.pi_gt_d4
    have : N*1.57075 ≤ N*(π/2) := mul_le_mul_of_nonneg_left (by linarith) n0
    norm_num at *; linarith
  have r1 : |N*(π/2 - 13176795/2^23 - -6151831/2^47)| ≤ N*(1/2^49) := by
    rw [abs_mul, abs_of_nonneg n0]
    apply mul_le_mul_of_nonneg_left _ n0
    rw [abs_le]; norm_num at *; constructor <;> linarith [hp.1, hp.2]
  have r2 : |N*(π/2 - (13176795/2^23 + -6151831/2^47 + -16198893/2^73))| ≤ N*(1/2^76) := by
    rw [abs_mul, abs_of_nonneg n0]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hp) n0
  have e1 : y - t = N*(π/2 - 13176795/2^23 - -6151831/2^47) := by rw [hy, ht]; ring
  have e2 : y + q - t = N*(π/2 - (13176795/2^23 + -6151831/2^47 + -16198893/2^73)) + (q - N*(16198893/2^73)) := by rw [hy, ht]; ring
  rw [← e1] at r1
  have b1 := abs_sub_abs_le_abs_sub t y
  rw [abs_sub_comm] at b1
  have b2 := abs_sub_abs_le_abs_sub y t
  have b3 : |y + q - t| ≤ 0.7*(X/2^72) := by
    rw [e2]
    refine (abs_add_le _ _).trans ((add_le_add r2 nq).trans ?_)
    clear hp r1 r2 e1 e2 b1 b2 nq hy ht tn far
    norm_num at *; linarith
  have b4 : |q| ≤ |q - N*(16198893/2^73)| + N*(16198893/2^73) := by
    have := abs_add_le (q - N*(16198893/2^73)) (N*(16198893/2^73))
    rwa [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ N*(16198893/2^73))] at this
  clear hp r2 e1 e2 hy ht
  refine ⟨?_, ?_, ?_, b3, ?_⟩ <;> norm_num [-abs_nonneg] at * <;> linarith

/-- The error of the last sum: `h` and `l` are the words of `y`. -/
theorem mid_total {X t y q h l w s : ℝ} (x0 : 0.785 ≤ X) (hl : h + l = y) (n1 : |y - t| ≤ 0.01*(X/2^40)) (n2 : |y + q - t| ≤ 0.7*(X/2^72))
    (small : |l| ≤ 1/2^24*|h|) (big : |h| ≤ (1+1/2^23)*|y|) (w1 : |w| ≤ 1/2^24*(1+1/2^20)*|h + q|)
    (w2 : |s - (y + q)| ≤ 1/2^24*(1+1/2^20)*(|w| + |l|)) : |s - t| ≤ 2.1/2^48*|t| + X/2^72 := by
  have a1 := abs_sub (y + q) l
  rw [show y + q - l = h + q by rw [← hl]; ring] at a1
  have a2 := abs_sub_abs_le_abs_sub (y + q) t
  have a3 := abs_sub_abs_le_abs_sub y t
  have a4 := abs_sub_le s (y + q) t
  have a5 := abs_nonneg t
  clear hl
  norm_num [-abs_nonneg] at *; linarith

theorem mid_shape {x : W} (lo : 0x3f490fdb ≤ x.toNat) (hi : x.toNat < 0x47000000) : asif_mc_trig_reduce x =
    (toInt (rintf (fmul x 0x3f22f983#32)) &&& 3#32,
      asif_df_add_f (asif_df_add (asif_df_add_f (asif_df_2prod (fneg (rintf (fmul x 0x3f22f983#32))) 0x3fc90fdb#32) x)
        (asif_df_2prod (fneg (rintf (fmul x 0x3f22f983#32))) 0xb33bbd2e#32)) (fmul (fneg (rintf (fmul x 0x3f22f983#32))) 0xa6f72ced#32)) := by
  have m : x &&& 0x7fffffff#32 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 31).trans (Nat.mod_eq_of_lt (by omega))
  have c1 : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 = false := by
    rw [m]; exact decide_eq_false (Nat.not_lt.mpr lo)
  have c2 : BitVec.ule 0x47000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [m]; exact decide_eq_false (Nat.not_le.mpr hi)
  unfold asif_mc_trig_reduce
  dsimp only
  rw [c1, c2]
  rfl

/-- **The branch below `2^15`.** -/
theorem mid_near {x : W} (lo : 0x3f490fdb ≤ x.toNat) (hi : x.toNat < 0x47000000) : ∃ (k : ℤ) (q : ℕ) (t : ℝ), q < 4 ∧
    k%4 = q ∧ (asif_mc_trig_reduce x).1 = BitVec.ofNat 32 q ∧ real x = k*(π/2) + t ∧ |t| ≤ 0.79 ∧
      Ok (asif_mc_trig_reduce x).2 ∧ |dv (asif_mc_trig_reduce x).2 - t| ≤ 2.1/2^48*|t| + real x/2^72 := by
  have hx : x.toNat < 0x7f800000 := by omega
  have fx : finite x := by
    unfold finite; rw [F_inf, Nat.mod_eq_of_lt (by change _ < 2^31; omega)]; exact hx
  have vx : val x = (value F.n x.toNat : ℤ) := by
    have c := val_code x
    rw [Nat.mod_eq_of_lt (by omega)] at c
    have := c.2.1 (by omega); omega
  have xe : real x = (value F.n x.toNat : ℝ)/2^149 := by unfold real; rw [vx, Int.cast_natCast]
  have l0 : value F.n 0x3f490fdb = 13176795*2^125 := by decide +kernel
  have l1 : value F.n 0x47000000 = 2^164 := by decide +kernel
  have v0 : 13176795*2^125 ≤ value F.n x.toNat := by rw [← l0]; exact value_le.mpr lo
  have v1 : value F.n x.toNat ≤ 2^164 := by rw [← l1]; exact value_le.mpr hi.le
  have x0 : (13176795:ℝ)/2^24 ≤ real x := by
    rw [xe, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (13176795:ℝ)*2^125 ≤ (value F.n x.toNat : ℝ) := by exact_mod_cast v0
    calc (13176795:ℝ)*2^149 = 13176795*2^125*2^24 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have x1 : real x ≤ 2^15 := by
    rw [xe, div_le_iff₀ (by positivity)]
    have := (Nat.cast_le (α := ℝ)).mpr v1
    norm_num at this ⊢; linarith
  have xv0 : 13176795*2^125 ≤ val x := by rw [vx]; exact_mod_cast v0
  obtain ⟨n, n1, fk, vk, ik, tn⟩ := nearest_quadrant fx (by norm_num at *; linarith) x1
  have far := far_from_multiples (x := x) (Nat.le_trans (by decide) lo) hx n
  rw [mid_shape lo hi, ik]
  generalize rintf (fmul x 0x3f22f983#32) = kf at *
  obtain ⟨⟨f1, w1⟩, ⟨f2, w2⟩, ⟨f3, w3⟩, -⟩ := word_vals
  have nk : finite (fneg kf) := finite_neg fk
  have wk : val (fneg kf) = -(n*2^149) := by rw [show val (fneg kf) = -val kf from neg_val kf, vk]
  have rk : real (fneg kf) = -(n:ℝ) := by
    unfold real; rw [wk]; push_cast; rw [neg_div]; congr 1; rw [div_eq_iff (by positivity)]; norm_num
  have n1r : (n:ℝ) ≤ 20862 := by exact_mod_cast n1
  have n0r : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have q1 : real 0x3fc90fdb#32 = H1 := by unfold real H1; rw [w1]; norm_num
  have q2 : real 0xb33bbd2e#32 = H2 := by unfold real H2; rw [w2]; norm_num
  have q3 : real 0xa6f72ced#32 = H3 := by unfold real H3; rw [w3]; norm_num
  obtain ⟨t, ht⟩ : ∃ t, t = real x - n*(π/2) := ⟨_, rfl⟩
  push_cast at far
  rw [← ht] at tn far
  have h1v : (H1:ℝ) = 13176795/2^23 := by unfold H1; norm_num
  have h2v : (H2:ℝ) = -6151831/2^47 := by unfold H2; norm_num
  have h3v : (H3:ℝ) = -16198893/2^73 := by unfold H3; norm_num
  rw [h1v] at q1
  rw [h2v] at q2
  rw [h3v] at q3
  -- the exact products
  have m1 := mul_real nk f1 (by
    rw [rk, q1, neg_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ n*(13176795/2^23))]; norm_num; linarith)
  have m2 := mul_real nk f2 (by
    rw [rk, q2, show -(n:ℝ)*(-6151831/2^47) = n*(6151831/2^47) by ring, abs_of_nonneg (by positivity : (0:ℝ) ≤ n*(6151831/2^47))]; norm_num; linarith)
  have P1 := prod_pair (x := -(n*(13176795*2^126))) nk f1 m1.1 (by rw [wk, w1]; ring)
  have P2 := prod_pair (x := n*(6151831*2^102)) nk f2 m2.1 (by rw [wk, w2]; ring)
  have mb : n ≠ 0 → |real (asif_df_2prod (fneg kf) 0x3fc90fdb#32).hi + n*(13176795/2^23)| ≤ 1/2^20*(n:ℝ) := by
    intro p
    have := m1.2
    rw [rk, q1, neg_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ n*(13176795/2^23)), sub_neg_eq_add] at this
    refine this.trans ?_
    have : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero p
    norm_num; linarith
  obtain ⟨s0, s1, s2, s3, s4⟩ := first_step fx (by norm_num at *; linarith) xv0 x1 P1 (by rw [← ht]; exact tn) n1 mb
  -- the second word
  have m3 := mul_real nk f3 (by
    rw [rk, q3, show -(n:ℝ)*(-16198893/2^73) = n*(16198893/2^73) by ring, abs_of_nonneg (by positivity : (0:ℝ) ≤ n*(16198893/2^73))]
    norm_num; linarith)
  rw [rk, q3, show -(n:ℝ)*(-16198893/2^73) = n*(16198893/2^73) by ring, abs_of_nonneg (by positivity : (0:ℝ) ≤ n*(16198893/2^73))] at m3
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((val x - n*(13176795*2^126) + n*(6151831*2^102) : ℤ):ℝ)/2^149 := ⟨_, rfl⟩
  have x785 : 0.785 ≤ real x := by norm_num at x0 ⊢; linarith
  obtain ⟨ylow, yhigh, near1, near2, qs⟩ := mid_parts n0r n1r x785 ht tn far (y := y) (by rw [hy]; unfold real; push_cast; ring) m3.2
  have far2 : 2^118 ≤ (val x - n*(13176795*2^126) + n*(6151831*2^102)).natAbs := by
    have yl := ylow
    rw [hy, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), le_div_iff₀ (by positivity), abs_int] at yl
    have : ((2^118 : ℕ):ℝ) ≤ ((val x - n*(13176795*2^126) + n*(6151831*2^102)).natAbs : ℝ) := by
      refine le_trans ?_ yl; norm_num
    exact_mod_cast this
  have R := add_grid s1 s2 s3 s4 P2 (by
      obtain ⟨c, hc⟩ := grid_half fx (by omega)
      exact ⟨2^23*c - n*(13176795*2^24), by rw [hc]; ring⟩) ⟨n*6151831, by ring⟩ s0 (by omega) far2
  obtain ⟨ok, dvr⟩ := ok_of_pair R
  rw [← hy] at dvr
  generalize asif_df_add (asif_df_add_f (asif_df_2prod (fneg kf) 0x3fc90fdb#32) x) (asif_df_2prod (fneg kf) 0xb33bbd2e#32) = r at *
  generalize fmul (fneg kf) 0xa6f72ced#32 = q at *
  -- the last sum
  obtain ⟨p1', p2'⟩ := Erf.parts_of ok
  rw [dvr] at p1' p2'
  have sum : real r.hi + real r.lo = y := dvr
  have hiq' : |y + real q| ≤ |real r.hi + real q| + |real r.lo| := by
    have := abs_add_le (real r.hi + real q) (real r.lo)
    rwa [show real r.hi + real q + real r.lo = y + real q by rw [← sum]; ring] at this
  have keep : |y| ≤ |y + real q| + |real q| := by
    have := abs_sub (y + real q) (real q)
    rwa [add_sub_cancel_right] at this
  have B := addf_real ok.hi ok.lo (ok.small.trans (by gcongr <;> norm_num)) m3.1
    (by clear hy near1 near2 hiq' keep; norm_num [-abs_nonneg] at *; linarith)
    (by clear hy near1 near2; norm_num [-abs_nonneg] at *; linarith)
  have T : |dv (asif_df_add_f r q) - t| ≤ 2.1/2^48*|t| + real x/2^72 := by
    obtain ⟨-, w, -, -, w1, w2⟩ := B
    rw [dvr] at w2
    exact mid_total x785 sum near1 near2 ok.small p1' w1 w2
  refine ⟨n, n%4, t, Nat.mod_lt _ (by decide), by push_cast; rfl, ?_, by rw [ht]; push_cast; ring, tn, B.1, T⟩
  apply BitVec.eq_of_toNat_eq
  dsimp only
  rw [BitVec.toNat_and, show (3#32).toNat = 2^2-1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end AsIfReal.Trig.Reduce
