import AsIfReal.ErfTools
import AsIfReal.Exprel
import AsIfReal.Logit
import AsIfReal.Asinh
import AsIf.MathCore.Log1pRuns
import AsIf.MathCore.Log2p1SmallNear

/-! `log1pf` up to 1/8: the arithmetic, the Taylor polynomial of the sweeps, and the step from the sweeps to correct rounding. -/

namespace AsIfReal.Log1p
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Log AsIfReal.Softsign
open AsIf.Model (Within)
open AsIf.LogTools (Inside)
open AsIf.Log2p1 (p1C p2C stepC a1_near a2_near rangeA1 rangeA2 coefA1 pairU)
open AsIf.Log1p (delta small coeffs clearWith needOf)
open AsIf.Erf (Piece chain_spec)
open AsIfReal.Asinh (within_real unit_real)
open AsIfReal.Erf (ev piece_nearest)
open AsIfReal.Softplus (Rel)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The arithmetic -/

/-- The words of `asif_df_mul_f` for a pair that need not be normalized. -/
theorem mulf_words {p : DF} {x : W} (h1 : finite p.hi) (h2 : finite p.lo) (a : |real p.hi| ≤ 1) (b : |real p.lo| ≤ 1/2^20)
    (fx : finite x) (hx : |real x| ≤ 1/8) : finite (asif_df_mul_f p x).hi ∧ finite (asif_df_mul_f p x).lo ∧
    |real (asif_df_mul_f p x).hi| ≤ 1/4 ∧ |real (asif_df_mul_f p x).lo| ≤ 1/2^20 := by
  have m1 : |real p.hi*real x| ≤ 1*(1/8) := by rw [abs_mul]; gcongr
  have m2 : |real p.lo*real x| ≤ 1/2^20*(1/8) := by rw [abs_mul]; gcongr
  obtain ⟨f1, f2, -, e2, e3⟩ := prod_real h1 fx (m1.trans (by norm_num))
  change let v := asif_df_fast2sum (asif_df_2prod p.hi x).hi (fmaf p.lo x (asif_df_2prod p.hi x).lo)
    finite v.hi ∧ finite v.lo ∧ |real v.hi| ≤ 1/4 ∧ |real v.lo| ≤ 1/2^20
  dsimp only
  generalize asif_df_2prod p.hi x = P at *
  have t := abs_add_le (real p.lo*real x) (real P.lo)
  obtain ⟨g1, g2⟩ := fma_real h2 fx f2 (by crunch)
  have n1 := AsIfReal.Softsign.abs_near g2
  have n2 := AsIfReal.Softsign.abs_near e2
  generalize fmaf p.lo x P.lo = L at *
  obtain ⟨k1, k2, -, k4, k5⟩ := fast_crude f1 g1 (by crunch)
  have t2 := abs_add_le (real P.hi) (real L)
  exact ⟨k1, k2, by crunch, by crunch⟩

/-- A sum of two such pairs is normalized if it is not small. -/
theorem sum_ok {r s : DF} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi) (s2 : finite s.lo) (rh : |real r.hi| ≤ 1)
    (rl : |real r.lo| ≤ 1/2^18) (sh : |real s.hi| ≤ 1) (sl : |real s.lo| ≤ 1/2^18) (big : 1/2^8 ≤ |dv (asif_df_add r s)|) :
    Ok (asif_df_add r s) := by
  obtain ⟨o1, e1⟩ := two_real r1 s1 (by crunch)
  obtain ⟨o2, e2⟩ := two_real r2 s2 (by crunch)
  unfold asif_df_add at big ⊢
  dsimp only at big ⊢
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Ss := o1.small
  have Ts := o2.small
  have Sh : |real S.hi| ≤ 3 := by
    have t := abs_add_le (real r.hi + real s.hi) (-real S.lo)
    rw [abs_neg, ← e1, show dv S + -real S.lo = real S.hi by unfold dv; ring, e1] at t
    have := abs_add_le (real r.hi) (real s.hi)
    crunch
  have Th : |real T.hi| ≤ 1/2^16 := by
    have t := abs_add_le (real r.lo + real s.lo) (-real T.lo)
    rw [abs_neg, ← e2, show dv T + -real T.lo = real T.hi by unfold dv; ring, e2] at t
    have := abs_add_le (real r.lo) (real s.lo)
    crunch
  have t1 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by crunch)
  have n1 := AsIfReal.Softsign.abs_near d1
  generalize fadd S.lo T.hi = L at *
  have l1 : |real L| ≤ 1/2^15 := by crunch
  obtain ⟨g1, g2, -, h2, l2⟩ := fast_crude o1.hi f1 (by crunch)
  have t2 := abs_add_le (real S.hi) (real L)
  generalize asif_df_fast2sum S.hi L = V at *
  have vl : |real V.lo| ≤ 1/2^18 := by crunch
  have vh : |real V.hi| ≤ 4 := by crunch
  have t3 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f3, d3⟩ := add_real g2 o2.lo (by crunch)
  have n3 := AsIfReal.Softsign.abs_near d3
  generalize fadd V.lo T.lo = N at *
  have l3 : |real N| ≤ 1/2^10 := by crunch
  exact Softplus.fast_ok g1 f3 l3 (vh.trans (by norm_num)) big

theorem p2C_ok {x : W} (fx : finite x) (h : |real x| ≤ 1/8) (f1 : finite (p1C x).hi) (f2 : finite (p1C x).lo)
    (a : |real (p1C x).hi| ≤ 1) (b : |real (p1C x).lo| ≤ 1/2^20) (big : 1/2^8 ≤ |dv (p2C x (p1C x))|) : Ok (p2C x (p1C x)) := by
  have c1 : real 0x3eaaaaab#32 = 11184811/2^25 := (Sigmoid1.real_const (q := 11184811/2^25) (by decide +kernel)).trans (by push_cast; norm_num)
  have c2 : real 0xb22aaaab#32 = -11184811/2^50 := (Sigmoid1.real_const (q := -11184811/2^50) (by decide +kernel)).trans (by push_cast; norm_num)
  have c3 : real (fneg 0x3f000000#32) = -1/2 := (Sigmoid1.real_const (q := -1/2) (by decide +kernel)).trans (by push_cast; norm_num)
  have z : real 0x00000000#32 = 0 := (Sigmoid1.real_const (q := 0) (by decide +kernel)).trans (by norm_num)
  obtain ⟨m1, m2, m3, m4⟩ := mulf_words f1 f2 a b fx h
  have w1 : |real 0x3eaaaaab#32| ≤ 0.34 := by rw [c1, abs_le]; constructor <;> norm_num
  have w2 : |real 0xb22aaaab#32| ≤ 1/2^24 := by rw [c2, abs_le]; constructor <;> norm_num
  obtain ⟨n1, n2, n3, n4⟩ := add_crude (r := ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩) (s := asif_df_mul_f (p1C x) x) (M := 1)
    (by unfold finite; decide) (by unfold finite; decide) m1 m2 (w1.trans (by norm_num)) (w2.trans (by norm_num))
    (m3.trans (by norm_num)) (m4.trans (by norm_num)) (by norm_num)
  unfold p2C stepC at big ⊢
  generalize asif_df_mul_f (p1C x) x = s at *
  have d1 : |dv ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ + dv s| ≤ 0.6 := by
    have t1 := abs_add_le (real 0x3eaaaaab#32) (real 0xb22aaaab#32)
    have t2 := abs_add_le (real s.hi) (real s.lo)
    refine (abs_add_le _ _).trans ?_
    unfold dv; dsimp only
    crunch
  generalize asif_df_add ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ s = q at *
  have q1 : |real q.hi| ≤ 1 := by
    have n := AsIfReal.Softsign.abs_near n3
    have t := abs_add_le (dv q) (-real q.lo)
    rw [abs_neg, show dv q + -real q.lo = real q.hi by unfold dv; ring] at t
    crunch
  obtain ⟨k1, k2, k3, k4⟩ := mulf_words n1 n2 q1 (by crunch) fx h
  exact sum_ok (by unfold finite; decide) (by unfold finite; decide) k1 k2 (by dsimp only; rw [c3, abs_le]; constructor <;> norm_num)
    (by dsimp only; rw [z, abs_zero]; positivity) (k3.trans (by norm_num)) (k4.trans (by norm_num)) big

/-- `p2C (p1C x)` is close to the polynomial of the C code. -/
theorem poly_real {x : W} (fx : finite x) (h : |real x| ≤ 1/8) : Ok (p2C x (p1C x)) ∧
    |dv (p2C x (p1C x)) - ((Log.poly coefA1 (real x)*real x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160)*real x - 1/2)| ≤ 3/2^46 ∧
    1/3 ≤ |dv (p2C x (p1C x))| ∧ |dv (p2C x (p1C x))| ≤ 2/3 := by
  have U : (0:ℝ) < 2^160 := by positivity
  have go {w : W} {c : ℤ} {r : ℕ} (h : |real w*2^160 - (c:ℝ)| ≤ (r:ℝ)) :
      Within (Real32.rv w*AsIf.Model.unit - (c : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv] at h
    have h' : |Real32.rv w*2^160 - (c:ℚ)| ≤ (r:ℚ) := by exact_mod_cast h
    exact abs_le.mp h'
  have b := abs_le.mp h
  have X : Within (Real32.rv x*AsIf.Model.unit - ((0:ℤ) : ℚ)) ((2^157 : ℕ) : ℚ) := go (by
    rw [Int.cast_zero, _root_.sub_zero, abs_mul, abs_of_pos U]; push_cast; norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨f1, f2, s1, s2, n1⟩ := a1_near (x := x) ⟨⟨fx, X⟩, trivial⟩
  obtain ⟨g1, g2, t1, t2, n2⟩ := a2_near (x := x) (a := (p1C x).hi) (b := (p1C x).lo) ⟨⟨fx, X⟩, ⟨f1, by
    have := s1
    rw [Rat.add_mul, Rat.div_mul_cancel (by decide +kernel)] at this
    rw [Int.cast_neg, sub_neg_eq_add]
    exact this⟩, ⟨f2, by rw [Int.cast_zero, _root_.sub_zero]; exact s2⟩, trivial⟩
  have n1 := within_real n1
  have n2 := within_real n2
  have t1 := within_real t1
  have t2 := within_real t2
  have s1 := within_real s1
  have s2 := within_real s2
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U] at n1 n2 t1 t2 s1 s2
  rw [Rat.cast_sub, Rat.cast_add, Logf.ln_series, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv] at n1
  rw [Rat.cast_add, ← Softsign.real_rv, Rat.cast_div, unit_real] at t1 s1
  rw [← Softsign.real_rv] at t2 s2
  have c2 : ((pairU 0xbf000000#32 0x00000000#32 : ℤ) : ℝ)/2^160 = -(1/2) := by
    rw [show pairU 0xbf000000#32 0x00000000#32 = -2^159 by decide +kernel]; push_cast; norm_num
  rw [Rat.cast_sub, Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_div,
    unit_real, Rat.cast_intCast, Rat.cast_intCast, c2, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv] at n2
  have D1 : dv (p1C x) = real (p1C x).hi + real (p1C x).lo := rfl
  have D2 : dv (p2C x (p1C x)) = real (p2C x (p1C x)).hi + real (p2C x (p1C x)).lo := rfl
  rw [← D1] at n1 n2
  rw [← D2] at n2
  push_cast at n1 n2 t1 t2 s1 s2
  have n1 : |dv (p1C x) - Log.poly coefA1 (real x)| ≤ 1/2^40 := by norm_num [-abs_nonneg] at *; linarith
  have n2 : |dv (p2C x (p1C x)) - ((dv (p1C x)*real x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160)*real x + -(1/2))| ≤ 1/2^45 := by
    norm_num [-abs_nonneg] at *; linarith
  have t1 : |real (p2C x (p1C x)).hi + 1/2| ≤ 1/2^4 := by norm_num [-abs_nonneg] at *; linarith
  have t2 : |real (p2C x (p1C x)).lo| ≤ 1/2^24 := by norm_num [-abs_nonneg] at *; linarith
  have t1' := abs_le.mp t1
  have t2' := abs_le.mp t2
  have s1 : |real (p1C x).hi| ≤ 1 := by
    have s1 : |real (p1C x).hi + 1/4| ≤ 1/2^5 := by norm_num [-abs_nonneg] at *; linarith
    have := abs_le.mp s1
    rw [abs_le]; constructor <;> linarith
  have s2 : |real (p1C x).lo| ≤ 1/2^20 := by norm_num [-abs_nonneg] at *; linarith
  refine ⟨p2C_ok fx h f1 f2 s1 s2 (by rw [D2, abs_of_neg (by linarith)]; linarith), ?_, ?_, ?_⟩
  · have x2 : real x^2 ≤ 1/64 := by rw [← sq_abs]; nlinarith [abs_nonneg (real x)]
    have m : |(dv (p1C x) - Log.poly coefA1 (real x))*real x^2| ≤ 1/2^40*(1/64) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (real x))]; gcongr
    have t := abs_add_le (dv (p2C x (p1C x)) - ((dv (p1C x)*real x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160)*real x + -(1/2)))
      ((dv (p1C x) - Log.poly coefA1 (real x))*real x^2)
    refine le_trans (le_of_eq ?_) (t.trans ((add_le_add n2 m).trans (by norm_num)))
    congr 1; ring
  · rw [D2, abs_of_neg (by linarith)]; linarith
  · rw [D2, abs_of_neg (by linarith)]; linarith

/-- The polynomial of the C code is close to `(log(1+x) - x)/x^2`. -/
theorem poly_near {x : ℝ} (h : |x| ≤ 1/8) :
    |x^2*((Log.poly coefA1 x*x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160)*x - 1/2) - (log (1 + x) - x)| ≤ x^2*(3/4/2^42) := by
  have term {c d δ : ℝ} (i : ℕ) (n : |c - d| ≤ δ) : |c*x^i - d*x^i| ≤ δ*(1/8)^i := by
    rw [← sub_mul, abs_mul, abs_pow]
    have : 0 ≤ δ := (abs_nonneg _).trans n
    gcongr
  have t1 := term 1 (c := (487167212443633873376490066336458629010616745984)/2^160) (d := (1/3)) (δ := 1/2^51) (by norm_num [abs_le])
  have t3 := term 3 (c := (253530120045645824004345298944)/2^100) (d := (1/5)) (δ := 1/2^54) (by norm_num [abs_le])
  have t4 := term 4 (c := (-211275100038038045932799393792)/2^100) (d := -(1/6)) (δ := 1/2^52) (by norm_num [abs_le])
  have t5 := term 5 (c := (181092942889746976935249969152)/2^100) (d := (1/7)) (δ := 1/2^53) (by norm_num [abs_le])
  have t7 := term 7 (c := (140850067741440263026221514752)/2^100) (d := (1/9)) (δ := 1/2^30) (by norm_num [abs_le])
  have t8 := term 8 (c := (-126765061911769533297528406016)/2^100) (d := -(1/10)) (δ := 1/2^29) (by norm_num [abs_le])
  have t9 := term 9 (c := (115240967091560114950351355904)/2^100) (d := (1/11)) (δ := 1/2^28) (by norm_num [abs_le])
  have t10 := term 10 (c := (-105637553167263438704488742912)/2^100) (d := -(1/12)) (δ := 1/2^28) (by norm_num [abs_le])
  have t11 := term 11 (c := (97511588265530325399473487872)/2^100) (d := (1/13)) (δ := 1/2^28) (by norm_num [abs_le])
  have t12 := term 12 (c := (-90546475492616228280888983552)/2^100) (d := -(1/14)) (δ := 1/2^28) (by norm_num [abs_le])
  have t13 := term 13 (c := 0) (d := (1/15)) (δ := 1/15) (by norm_num [abs_le])
  have t14 := term 14 (c := 0) (d := -(1/16)) (δ := 1/16) (by norm_num [abs_le])
  have expand : Log.poly coefA1 x*x = (-316912650057057350374175801344)/2^100*x^1 +
      (253530120045645824004345298944)/2^100*x^2 +
      (-211275100038038045932799393792)/2^100*x^3 +
      (181092942889746976935249969152)/2^100*x^4 +
      (-158456325028528675187087900672)/2^100*x^5 +
      (140850067741440263026221514752)/2^100*x^6 +
      (-126765061911769533297528406016)/2^100*x^7 +
      (115240967091560114950351355904)/2^100*x^8 +
      (-105637553167263438704488742912)/2^100*x^9 +
      (97511588265530325399473487872)/2^100*x^10 +
      (-90546475492616228280888983552)/2^100*x^11 := by
    rw [show coefA1 = [-316912650057057350374175801344, 253530120045645824004345298944, -211275100038038045932799393792, 181092942889746976935249969152, -158456325028528675187087900672, 140850067741440263026221514752, -126765061911769533297528406016, 115240967091560114950351355904, -105637553167263438704488742912, 97511588265530325399473487872, -90546475492616228280888983552] by decide +kernel]
    simp only [Log.poly]; push_cast; ring
  have c3 : ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ) = 487167212443633873376490066336458629010616745984 := by
    rw [show pairU 0x3eaaaaab#32 0xb22aaaab#32 = 487167212443633873376490066336458629010616745984 by decide +kernel]; norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (-(1/2) + x/3 - x^2/4 + x^3/5 - x^4/6 + x^5/7 - x^6/8 + x^7/9 - x^8/10 + x^9/11 - x^10/12 + x^11/13 - x^12/14 + x^13/15 - x^14/16) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (Log.poly coefA1 x*x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160)*x - 1/2 := ⟨_, rfl⟩
  have R : P - Q = ((487167212443633873376490066336458629010616745984)/2^160*x^1 - (1/3)*x^1) +
      ((253530120045645824004345298944)/2^100*x^3 - (1/5)*x^3) +
      ((-211275100038038045932799393792)/2^100*x^4 - -(1/6)*x^4) +
      ((181092942889746976935249969152)/2^100*x^5 - (1/7)*x^5) +
      ((140850067741440263026221514752)/2^100*x^7 - (1/9)*x^7) +
      ((-126765061911769533297528406016)/2^100*x^8 - -(1/10)*x^8) +
      ((115240967091560114950351355904)/2^100*x^9 - (1/11)*x^9) +
      ((-105637553167263438704488742912)/2^100*x^10 - -(1/12)*x^10) +
      ((97511588265530325399473487872)/2^100*x^11 - (1/13)*x^11) +
      ((-90546475492616228280888983552)/2^100*x^12 - -(1/14)*x^12) +
      (0*x^13 - (1/15)*x^13) + (0*x^14 - -(1/16)*x^14) := by
    rw [hP, hQ, expand, c3]; ring
  have b : |P - Q| ≤ (3/4 - 1/7)/2^42 := by
    rw [R]
    clear R expand c3 hP hQ
    rw [abs_le] at *
    constructor <;> norm_num at * <;> linarith [t1.1, t1.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2,
      t11.1, t11.2, t12.1, t12.2, t13.1, t13.2, t14.1, t14.2]
  -- The rest of the series.
  have s := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 16
  rw [abs_neg, sub_neg_eq_add] at s
  have sum : ∑ i ∈ Finset.range 16, (-x)^(i+1)/((i:ℝ)+1) = -x - x^2*Q := by
    rw [hQ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [sum] at s
  have x0 := abs_nonneg x
  have tail : |x|^(16+1)/(1 - |x|) ≤ x^2*(1/7/2^42) := by
    have p : |x|^15 ≤ (1/8)^15 := pow_le_pow_left₀ x0 h 15
    rw [div_le_iff₀ (by linarith), show 16+1 = 2+15 from rfl, pow_add, sq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left (p.trans ?_) (sq_nonneg x)
    calc (1/8:ℝ)^15 = 1/7/2^42*(1 - 1/8) := by norm_num
      _ ≤ _ := by gcongr
  have b2 : |x^2*(P - Q)| ≤ x^2*((3/4 - 1/7)/2^42) := by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]; gcongr
  rw [← hP]
  have t := abs_sub_le (x^2*P) (x^2*Q) (log (1 + x) - x)
  rw [← mul_sub, show x^2*Q - (log (1 + x) - x) = -(-x - x^2*Q + log (1 + x)) by ring, abs_neg] at t
  refine t.trans ((add_le_add b2 (s.trans tail)).trans (le_of_eq (by ring)))

theorem small_real {x : W} (fx : finite x) (lo : 1/2^25 ≤ |real x|) (h : |real x| ≤ 1/8) : Ok (delta x) ∧
    |real x + dv (delta x) - log (1 + real x)| ≤ real x^2/2^41 ∧ |dv (delta x)| ≤ 3/4*real x^2 := by
  obtain ⟨op, near, p1, p2⟩ := poly_real fx h
  obtain ⟨os, es⟩ := Logit.square_ok fx (le_trans (by norm_num) lo) (by linarith)
  have pn := poly_near h
  have x2 : 1/2^50 ≤ real x^2 := by
    rw [← sq_abs]; calc (1:ℝ)/2^50 = (1/2^25)^2 := by norm_num
      _ ≤ _ := by gcongr
  have x2' : real x^2 ≤ 1/64 := by rw [← sq_abs]; nlinarith [abs_nonneg (real x)]
  have r1 : Rel (asif_df_2prod x x) (real x^2) 0 := ⟨os, by rw [es, _root_.sub_self, abs_zero]; positivity⟩
  have r2 : Rel (p2C x (p1C x)) (dv (p2C x (p1C x))) 0 := ⟨op, by rw [_root_.sub_self, abs_zero]; positivity⟩
  have size : |real x^2*dv (p2C x (p1C x))| = real x^2*|dv (p2C x (p1C x))| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have m := r1.mul r2 (by norm_num) (by norm_num) (by norm_num)
    (by rw [size]; calc (1:ℝ)/2^59 ≤ 1/2^50*(1/3) := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [size]; calc real x^2*|dv (p2C x (p1C x))| ≤ 1/64*(2/3) := by gcongr
          _ ≤ _ := by norm_num)
    (τ := 7) (by norm_num)
  change Rel (delta x) _ _ at m
  have e := m.err
  rw [size] at e
  have e1 : 7/2^48*(real x^2*|dv (p2C x (p1C x))|) ≤ 7/2^48*(real x^2*(2/3)) := by gcongr
  have e := e.trans e1
  have k : |real x^2*(dv (p2C x (p1C x)) - ((Log.poly coefA1 (real x)*real x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160)*real x - 1/2))|
      ≤ real x^2*(3/2^46) := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; gcongr
  have s1 : |real x^2*dv (p2C x (p1C x))| ≤ real x^2*(2/3) := by rw [size]; gcongr
  refine ⟨m.ok, ?_, ?_⟩
  · rw [abs_le] at *
    constructor <;> norm_num at * <;> nlinarith [e.1, e.2, k.1, k.2, pn.1, pn.2]
  · rw [abs_le] at *
    constructor <;> norm_num at * <;> nlinarith [e.1, e.2, s1.1, s1.2]

/-- The sum of the input and the correction is rounded once. -/
theorem small_rounds {x : W} (fx : finite x) (lo : 1/2^25 ≤ |real x|) (h : |real x| ≤ 1/8) :
    Rounds (real x + dv (delta x)) (small x) := by
  obtain ⟨o, -, size⟩ := small_real fx lo h
  have T : (0:ℝ) < 2^149 := by positivity
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have x2 : real x^2 ≤ 1/8*|real x| := by rw [← sq_abs]; nlinarith
  have size : |dv (delta x)| ≤ 1/10*|real x| := by linarith
  obtain ⟨d1, -, d3⟩ := Rsqrt1p.ok_parts o
  obtain ⟨os, es⟩ := two_real fx o.hi (by norm_num [-abs_nonneg] at *; linarith)
  have sum : |real x + real (delta x).hi| ≤ 9/8*|real x| ∧ 7/8*|real x| ≤ |real x + real (delta x).hi| := by
    have a := abs_add_le (real x) (real (delta x).hi)
    have b := abs_add_le (real x + real (delta x).hi) (-real (delta x).hi)
    rw [abs_neg, add_neg_cancel_right] at b
    constructor <;> norm_num [-abs_nonneg] at * <;> linarith
  obtain ⟨s1, s2, s3⟩ := Rsqrt1p.ok_parts os
  rw [es] at s1 s2 s3
  unfold small
  generalize asif_df_2sum x (delta x).hi = s at *
  generalize delta x = d at *
  have eq : real x + dv d = real s.hi + real s.lo + real d.lo := by
    have : dv s = real s.hi + real s.lo := rfl
    have : dv d = real d.hi + real d.lo := rfl
    linarith
  have a0 : 0 < |real s.hi| :=
    lt_of_lt_of_le (mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos (by norm_num) x0) sum.2)) s2
  have size (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  have sm : 32*(|real s.lo| + |real d.lo|) ≤ |real s.hi| := by norm_num [-abs_nonneg] at *; linarith
  have r := AsIf.LogTools.rto_sum os.hi os.lo o.lo (by
      rw [size, size, size, ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at sm
      exact_mod_cast sm)
    (by intro z; unfold real at a0; rw [z] at a0; simp at a0)
    (by
      have a1 : |real s.hi| ≤ 2^10 := by norm_num [-abs_nonneg] at *; linarith
      rw [size, div_le_iff₀ T] at a1
      have : ((val s.hi).natAbs : ℝ) ≤ ((2^240 : ℕ) : ℝ) := a1.trans (by norm_num)
      exact_mod_cast this)
  dsimp only at r
  obtain ⟨ne, code, -⟩ := r
  have N := Expm1.rounds_code (p := 0) (q := 0) ne (by rw [pow_zero, mul_one]; exact code)
  rwa [show ((val s.hi + val s.lo + val d.lo : ℤ) : ℝ)/2^149*(2^0/2^0) = real x + dv d by
    rw [eq]; unfold real; push_cast; ring] at N

/-! ### The sweeps -/

/-- The magnitude of the function at `X`, or at `-X` when `neg`. -/
noncomputable def F (neg : Bool) (X : ℝ) : ℝ := cond neg (-log (1 - X)) (log (1 + X))

theorem F_mono (neg : Bool) {X Y : ℝ} (X0 : 0 ≤ X) (h : X ≤ Y) (Y1 : Y ≤ 1/8) : F neg X ≤ F neg Y := by
  cases neg
  · exact log_le_log (by linarith) (by linarith)
  · exact neg_le_neg (log_le_log (by linarith) (by linarith))

theorem ev_append (l r : List ℤ) (x : ℝ) : ev (l ++ r) x = ev l x + x^l.length*ev r x := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => rw [List.cons_append, ev, ev, ih, List.length_cons, pow_succ]; ring

theorem ev_range (n : ℕ) (φ : ℕ → ℤ) (x : ℝ) : ev ((List.range n).map φ) x = ∑ i ∈ Finset.range n, (φ i : ℝ)*x^i := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [List.range_succ, List.map_append, ev_append, ih, Finset.sum_range_succ, List.length_map, List.length_range]
    simp only [List.map_cons, List.map_nil, ev, mul_zero, add_zero]
    ring

/-- The sign of the coefficient `i+1`. -/
def sg (neg : Bool) (i : ℕ) : ℤ := if !neg && i % 2 = 1 then -1 else 1

theorem sg_abs (neg : Bool) (i : ℕ) : |(sg neg i : ℝ)| = 1 := by unfold sg; split <;> simp

/-- The series with exact coefficients. -/
theorem series_F (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) :
    |∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1) - F neg X| ≤ X/2^59 := by
  have tail : X^(20+1)/(1 - X) ≤ X/2^59 := by
    have p : X^20 ≤ (1/8)^20 := pow_le_pow_left₀ X0 X1 20
    rw [div_le_iff₀ (by linarith), pow_succ', div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (p.trans ?_) X0
    rw [le_div_iff₀ (by positivity)]
    norm_num; linarith
  cases neg
  · have t := abs_log_sub_add_sum_range_le (x := -X) (by rw [abs_neg, abs_of_nonneg X0]; linarith) 20
    rw [abs_neg, abs_of_nonneg X0, sub_neg_eq_add] at t
    have s (i : ℕ) : (sg false i : ℝ)*X^(i+1)/((i:ℝ)+1) = -((-X)^(i+1)/((i:ℝ)+1)) := by
      rw [neg_pow]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have o : Odd (i+1) := by rw [Nat.odd_iff]; omega
        simp only [sg, h, o.neg_one_pow, Bool.not_false, Bool.true_and]
        norm_num
        ring
      · have o : Even (i+1) := by rw [Nat.even_iff]; omega
        simp only [sg, h, o.neg_one_pow, Bool.not_false, Bool.true_and]
        norm_num
        ring
    rw [Finset.sum_congr rfl fun i _ => s i, Finset.sum_neg_distrib, ← abs_neg]
    refine le_trans (le_of_eq ?_) (t.trans tail)
    congr 1; unfold F; rw [Bool.cond_false]; ring
  · have t := abs_log_sub_add_sum_range_le (x := X) (by rw [abs_of_nonneg X0]; linarith) 20
    rw [abs_of_nonneg X0] at t
    refine le_trans (le_of_eq ?_) (t.trans tail)
    congr 1; unfold F sg
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Int.cast_one, one_mul, Bool.cond_true]
    ring

/-- **The polynomial of the sweeps** is the function up to `X/2^58`. -/
theorem taylor_near (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) : |ev (coeffs neg) X/2^100 - F neg X| ≤ X/2^58 := by
  have S := series_F neg X0 X1
  have P : |ev (coeffs neg) X/2^100 - ∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1)| ≤ X/2^99 := by
    rw [show coeffs neg = 0 :: (List.range 20).map fun i => sg neg i * (2^100/((i+1 : ℕ) : ℤ)) from rfl, ev, ev_range, Int.cast_zero,
      zero_add, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have term (i : ℕ) : |X*(((sg neg i * (2^100/((i+1 : ℕ) : ℤ)) : ℤ) : ℝ)*X^i)/2^100 - (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1)| ≤
        X/2^100*(1/8)^i := by
      have i0 : (0:ℝ) < (i:ℝ)+1 := by positivity
      have c : |(((2^100/((i+1 : ℕ) : ℤ)) : ℤ) : ℝ)/2^100 - 1/((i:ℝ)+1)| ≤ 1/2^100 := by
        have I0 : (0:ℤ) < ((i+1 : ℕ) : ℤ) := by positivity
        have h1 := Int.ediv_mul_le (2^100 : ℤ) I0.ne'
        have h2 := Int.lt_ediv_add_one_mul_self (2^100 : ℤ) I0
        generalize 2^100/((i+1 : ℕ) : ℤ) = q at *
        have h1 : (q:ℝ)*((i:ℝ)+1) ≤ 2^100 := by exact_mod_cast h1
        have h2 : (2:ℝ)^100 < ((q:ℝ)+1)*((i:ℝ)+1) := by exact_mod_cast h2
        have a1 : (q:ℝ) ≤ 2^100/((i:ℝ)+1) := by rwa [le_div_iff₀ i0]
        have a2 : 2^100/((i:ℝ)+1) < (q:ℝ)+1 := by rwa [div_lt_iff₀ i0]
        have e : (1:ℝ)/((i:ℝ)+1) = 2^100/((i:ℝ)+1)/2^100 := by field_simp
        rw [e, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
        gcongr
        rw [abs_le]; constructor <;> linarith
      have e : X*(((sg neg i * (2^100/((i+1 : ℕ) : ℤ)) : ℤ) : ℝ)*X^i)/2^100 - (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1) =
          (sg neg i : ℝ)*X^(i+1)*((((2^100/((i+1 : ℕ) : ℤ)) : ℤ) : ℝ)/2^100 - 1/((i:ℝ)+1)) := by
        rw [Int.cast_mul, pow_succ]; ring
      rw [e, abs_mul, abs_mul, sg_abs, one_mul, abs_of_nonneg (by positivity)]
      have xi : X^i ≤ (1/8)^i := pow_le_pow_left₀ X0 X1 i
      calc X^(i+1)*|_| ≤ (X*(1/8)^i)*(1/2^100) := by
            rw [pow_succ']
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ => term i).trans ?_
    rw [← Finset.mul_sum]
    have g : ∑ i ∈ Finset.range 20, (1/8:ℝ)^i ≤ 2 := by norm_num [Finset.sum_range_succ]
    calc X/2^100*∑ i ∈ Finset.range 20, (1/8:ℝ)^i ≤ X/2^100*2 := by gcongr
      _ = X/2^99 := by ring
  have t := abs_sub_le (ev (coeffs neg) X/2^100) (∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1)) (F neg X)
  have : X/2^99 ≤ X/2^59 := by gcongr <;> norm_num
  have : X/2^58 = X/2^59 + X/2^59 := by ring
  linarith

/-- `Asin.ev_line` for the evaluation of `erff`. -/
theorem line_ev (g n : ℕ) (l : List ℤ) (h : l.length ≤ n+1) (y : ℝ) : ev (Arc.lineFrom g n l) y = 2^(g*n) * ev l (y/2^g) := by
  induction l generalizing n with
  | nil => simp [Arc.lineFrom, ev]
  | cons c l ih =>
    rw [Arc.lineFrom, ev, ev]
    push_cast
    cases l with
    | nil => simp [Arc.lineFrom, ev]; ring
    | cons d l =>
      simp only [List.length_cons] at h ih
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      rw [ih (k+1-1) (by omega), show k+1-1 = k by omega, show g*(k+1) = g*k+g by ring, pow_add]
      field_simp

theorem chain_le {l : List Piece} {a z : ℕ} (h : AsIf.Erf.chain z l a = true) : a ≤ z ∧ ∀ u ∈ l, u.band.lo + u.band.n ≤ z := by
  induction l generalizing a with
  | nil => exact ⟨(Nat.beq_eq.mp h).le, fun _ h => absurd h List.not_mem_nil⟩
  | cons u l ih =>
    rw [AsIf.Erf.chain, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨le, all⟩ := ih h.2
    refine ⟨by omega, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · exact all v hv

theorem shape (E : ℕ) (A : ℝ) : (2:ℝ)^(E*20)*A/2^(100+20*E) = A/2^100 := by
  rw [pow_add, mul_comm 20 E, mul_comm ((2:ℝ)^100), mul_div_mul_left _ _ (by positivity)]

/-- **From a sweep to correct rounding**: `V` is the value of the C code before the last rounding. -/
theorem sweep_nearest {ps : List Piece} {k : ℕ} {neg : Bool} (ok : clearWith ps k neg = true) (k1 : 4 ≤ k) (k2 : k ≤ 25) {m : ℕ}
    (m1 : 2^23 ≤ m) (m2 : m < 2^24 + cond (k == 4) 1 0) {V : ℝ} (hV : |V - F neg (m/2^(k+23))| ≤ (m/2^(k+23) : ℝ)^2/2^41) {y : W}
    (N : Nearest V y) :
    Nearest (F neg (m/2^(k+23))) y ∨ ∃ u ∈ ps, u.g = k+23 ∧ m ∈ u.band.skip ∧ m < u.band.lo + u.band.n := by
  unfold clearWith at ok
  simp only [AsIf.Sweep.forceNat_eq, AsIf.Cell.forceInts_eq, Bool.and_eq_true] at ok
  obtain ⟨cover, all⟩ := ok
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  have a := List.all_eq_true.mp all u hu
  rw [Bool.and_eq_true, Nat.beq_eq] at a
  obtain ⟨ug, a⟩ := a
  by_cases skip : m ∈ u.band.skip
  · exact .inr ⟨u, hu, ug, skip, uh⟩
  left
  have G : (0:ℝ) < 2^(k+23) := by positivity
  have end24 : u.band.lo + u.band.n ≤ 2^24 + 1 := by
    have := (chain_le cover).2 u hu
    cases h : k == 4 <;> rw [h] at this <;> simp only [Bool.cond_true, Bool.cond_false] at this <;> omega
  have small (i : ℕ) (hi : i < u.band.lo + u.band.n) : (i:ℝ)/2^(k+23) ≤ 2/2^k := by
    have : (i:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : i ≤ 2^24)
    calc (i:ℝ)/2^(k+23) ≤ 2^24/2^(k+23) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  have eighth : (2:ℝ)/2^k ≤ 1/8 := by
    have : (2:ℝ)^4 ≤ 2^k := by gcongr; norm_num
    rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have mono {i j : ℕ} (h : i ≤ j) (hj : j < u.band.lo + u.band.n) : F neg ((i:ℝ)/2^(k+23)) ≤ F neg ((j:ℝ)/2^(k+23)) := by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    exact F_mono neg (by positivity) (by gcongr) ((small j hj).trans eighth)
  have near (i : ℕ) (hi : i < u.band.lo + u.band.n) :
      |ev (Arc.lineFrom (k+23) 20 (coeffs neg)) (((i:ℤ)-0 : ℤ) : ℝ)/2^(100+20*(k+23)) - F neg ((i:ℝ)/2^(k+23))| ≤ 2/2^k/2^58 := by
    rw [_root_.sub_zero, Int.cast_natCast, line_ev _ _ _ (by simp [coeffs]), shape]
    refine (taylor_near neg (by positivity) ((small i hi).trans eighth)).trans ?_
    exact div_le_div_of_nonneg_right (small i hi) (by positivity)
  have room : 2/2^k/2^58 + (2/2^k)^2/2^41 ≤ ((needOf k : ℕ) : ℝ)/2^(60+u.g) := by
    rw [ug]
    unfold needOf
    have e1 : ((2:ℝ)/2^k)^2/2^41 = 2^(44-k)/2^(60+(k+23)) := by
      have : (2:ℝ)^44 = 2^(44-k)*2^k := by rw [← pow_add]; congr 1; omega
      rw [show 60+(k+23) = k+83 by omega, pow_add, div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2:ℝ)^k*2^41*this
    have e2 : (2:ℝ)/2^k/2^58 ≤ 2^35/2^(60+(k+23)) := by
      rw [show 60+(k+23) = k+83 by omega, pow_add, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0:ℝ) < 2^k := by positivity
      norm_num; linarith
    rw [e1]; push_cast; rw [add_div]; linarith
  have N : Nearest ((2:ℝ)^(0:ℤ)*V) y := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*F neg ((m:ℝ)/2^(k+23))) y by simpa using h
  have last : u.band.last < u.band.lo + u.band.n := by unfold AsIf.Erf.Band.last; omega
  exact piece_nearest a (f := fun i => F neg ((i:ℝ)/2^(k+23))) (e2 := (2/2^k)^2/2^41) (fun i _ hi => near i hi) room ul uh skip
    (.inl ⟨mono ul uh, mono (by unfold AsIf.Erf.Band.last; omega) last⟩) (hV.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (small m uh) 2) (by positivity))) N

end AsIfReal.Log1p
