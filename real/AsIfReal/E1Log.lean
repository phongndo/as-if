import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.E1Tools
import AsIfReal.LambertWOps
import AsIf.MathCore.E1LogTable

/-!
The sum of two pairs that may cancel, and the error of `asif_lgamma_log_df_pos` for every word up to 5/4.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- A sum of two words in any order: the error and the low word. -/
theorem fast_any {a b : W} (fa : finite a) (fb : finite b) (h : |real a| + |real b| ≤ 2^90) :
    finite (asif_df_fast2sum a b).hi ∧ finite (asif_df_fast2sum a b).lo ∧
    |dv (asif_df_fast2sum a b) - (real a + real b)| ≤ (1/2^23 + 1/2^45)*|real b| ∧
    |real (asif_df_fast2sum a b).hi| ≤ (1 + 1/2^23)*(|real a| + |real b|) ∧
    |real (asif_df_fast2sum a b).lo| ≤ 1/2^24*(1 + 1/2^23)*|real a| + 1/2^21*|real b| := by
  have t := abs_add_le (real a) (real b)
  have a0 := abs_nonneg (real a)
  have b0 := abs_nonneg (real b)
  obtain ⟨f1, f2, e, hh, hl⟩ := fast_crude fa fb (h.trans (by norm_num))
  rcases le_total |real b| |real a| with o | o
  · obtain ⟨ok, ex⟩ := fast_real fa fb (t.trans (h.trans (by norm_num))) o
    refine ⟨f1, f2, by rw [ex, _root_.sub_self, abs_zero]; positivity, hh, ?_⟩
    refine ok.small.trans ?_
    calc 1/2^24*|real (asif_df_fast2sum a b).hi| ≤ 1/2^24*((1 + 1/2^23)*(|real a| + |real b|)) := by gcongr
      _ ≤ _ := by linarith
  · exact ⟨f1, f2, by linarith, hh, by linarith⟩

/-- **The sum of two pairs**, also when the high words cancel. -/
theorem add_any {r s : DF} {L : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi) (s2 : finite s.lo)
    (hl : |real r.lo| + |real s.lo| ≤ L) (big : |real r.hi| + |real s.hi| ≤ 2^60) (L1 : L ≤ 2^60) :
    finite (asif_df_add r s).hi ∧ finite (asif_df_add r s).lo ∧
    |dv (asif_df_add r s) - (dv r + dv s)| ≤ 3/2^24*(1 + 1/2^10)*(2/2^24*|real r.hi + real s.hi| + L) ∧
    |real (asif_df_add r s).lo| ≤ 1/2^22*(|real r.hi + real s.hi| + L) := by
  obtain ⟨H, hH⟩ : ∃ H, H = |real r.hi + real s.hi| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := hH ▸ abs_nonneg _
  have H1 : H ≤ 2^60 := hH ▸ (abs_add_le _ _).trans big
  have L0 : 0 ≤ L := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hl
  have tl := (abs_add_le (real r.lo) (real s.lo)).trans hl
  obtain ⟨o1, e1⟩ := two_real r1 s1 (big.trans (by norm_num))
  obtain ⟨o2, e2⟩ := two_real r2 s2 ((hl.trans L1).trans (by norm_num))
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum r.hi s.hi = p at *
  generalize asif_df_2sum r.lo s.lo = t at *
  -- the first sums are exact
  have p1 := o1.small
  have t1 := o2.small
  have p2 : |real p.hi| ≤ (1 + 1/2^23)*H := by
    have a := abs_near (x := real p.hi) (y := real r.hi + real s.hi) (d := |real p.lo|) (by
      rw [← e1]; unfold dv; rw [show real p.hi - (real p.hi + real p.lo) = -real p.lo by ring, abs_neg])
    rw [← hH] at a
    norm_num [-abs_nonneg] at *; linarith
  have t2 : |real t.hi| ≤ (1 + 1/2^23)*L := by
    have a := abs_near (x := real t.hi) (y := real r.lo + real s.lo) (d := |real t.lo|) (by
      rw [← e2]; unfold dv; rw [show real t.hi - (real t.hi + real t.lo) = -real t.lo by ring, abs_neg])
    norm_num [-abs_nonneg] at *; linarith
  have p3 : |real p.lo| ≤ 1/2^24*((1 + 1/2^23)*H) := p1.trans (by gcongr)
  have t3 : |real t.lo| ≤ 1/2^24*((1 + 1/2^23)*L) := t1.trans (by gcongr)
  have pn := abs_nonneg (real p.hi)
  -- the low words
  have c0 := abs_add_le (real p.lo) (real t.hi)
  obtain ⟨fc, ec⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  generalize fadd p.lo t.hi = c at *
  have c1 := abs_near ec
  have cn := abs_nonneg (real c)
  have c2 : |real c| ≤ (1 + 1/2^21)*(1/2^24*H + L) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨fv, fvl, ev, vh, vl⟩ := fast_any o1.hi fc (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_fast2sum p.hi c = v at *
  have w0 := abs_add_le (real v.lo) (real t.lo)
  obtain ⟨fw, ew⟩ := add_real fvl o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  generalize fadd v.lo t.lo = w at *
  have w1 := abs_near ew
  have wn := abs_nonneg (real w)
  have w2 : |real w| ≤ 1/2^24*(1 + 1/2^20)*H + 1/2^20*(1/2^24*H + L) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨fz, fzl, ez, -, zl⟩ := fast_any fv fw (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_fast2sum v.hi w = z at *
  refine ⟨fz, fzl, ?_, by norm_num [-abs_nonneg] at *; linarith⟩
  have split : dv z - (dv r + dv s) = (dv z - (real v.hi + real w)) + (real w - (real v.lo + real t.lo)) +
      (dv v - (real p.hi + real c)) + (real c - (real p.lo + real t.hi)) := by
    have : dv r + dv s = dv p + dv t := by rw [e1, e2]; unfold dv; ring
    rw [this]; unfold dv; ring
  rw [split]
  have a1 := abs_add_le ((dv z - (real v.hi + real w)) + (real w - (real v.lo + real t.lo)) + (dv v - (real p.hi + real c)))
    (real c - (real p.lo + real t.hi))
  have a2 := abs_add_le ((dv z - (real v.hi + real w)) + (real w - (real v.lo + real t.lo))) (dv v - (real p.hi + real c))
  have a3 := abs_add_le (dv z - (real v.hi + real w)) (real w - (real v.lo + real t.lo))
  norm_num [-abs_nonneg] at *; linarith

/-! ### The logarithm -/

theorem ln2_same : AsIf.Logf.ln2 = Log.ln2 := by decide +kernel

theorem zero_word : finite 0x00000000#32 ∧ real 0x00000000#32 = 0 := by
  refine ⟨by unfold finite; decide, ?_⟩
  unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; simp

set_option maxHeartbeats 1200000 in
/-- **`asif_lgamma_log_df_pos` of a word.** -/
theorem log_near {x : W} (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) :
    finite (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩).hi ∧ finite (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩).lo ∧
    |dv (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩) - log (real x)| ≤ (7.3*|log (real x)| + 7.3)/2^48 ∧
    |real (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩).lo| ≤ 1/2^24*(1 + 1/2^10)*|log (real x)| + 1/2^27 := by
  obtain ⟨e, m, d⟩ := AsIf.Log2.decoded x0 (by omega)
  have m23 := d.bound
  have S0 : (0:ℝ) < 2^149 := by positivity
  -- the exponent is not positive
  have v := AsIf.Log2.val_pos (x := x) (by omega)
  have e0 : e ≤ 0 := by
    apply Int.not_lt.mp
    intro c
    have eq := d.value
    have top : value F.n x.toNat ≤ value F.n 0x3fa00000 := value_le.mpr x1
    have top2 : value F.n 0x3fa00000 < 2^150 := by decide +kernel
    rw [show (-126-e).toNat = 0 by omega, v, Nat.pow_zero, Int.natCast_one, Int.mul_one, ← Int.natCast_mul] at eq
    have eq := Int.ofNat.inj eq
    have := Nat.mul_le_mul (show 2^23 ≤ 2^23+m by omega) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 127 ≤ (e+126).toNat by omega))
    have : 2^23*2^127 = 2^150 := by decide +kernel
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e = -(n:ℤ) := ⟨(-e).toNat, by omega⟩
  subst hn
  have n150 : n < 150 := by have := d.low; omega
  -- the number
  have rx : real x = (1 + (m:ℝ)/2^23)*(1/2^n) := by
    have eq := d.value
    have eq' : (val x : ℝ)*2^(-126 - -(n:ℤ)).toNat = (2^23+m)*2^(-(n:ℤ)+126).toNat := by exact_mod_cast eq
    have p : (2:ℝ)^(-(n:ℤ)+126).toNat*2^n = 2^126*2^(-126 - -(n:ℤ)).toNat := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have q0 : (0:ℝ) < 2^(-126 - -(n:ℤ)).toNat := by positivity
    have n0 : (0:ℝ) < 2^n := by positivity
    have : (val x : ℝ) = (2^23+m)*2^126/2^n := by
      rw [eq_div_iff n0.ne']
      refine mul_right_cancel₀ q0.ne' ?_
      calc (val x : ℝ)*2^n*2^(-126 - -(n:ℤ)).toNat = (val x : ℝ)*2^(-126 - -(n:ℤ)).toNat*2^n := by ring
        _ = (2^23+m)*(2^(-(n:ℤ)+126).toNat*2^n) := by rw [eq']; ring
        _ = _ := by rw [p]; ring
    unfold real; rw [this]; field_simp
  have j65 : (m+2^16)/2^17 < 65 := by omega
  rw [AsIf.E1.log_word d (by omega)]
  have ld := AsIf.E1.lead_near j65 n150
  generalize AsIf.E1.lead ((m+2^16)/2^17) (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) = K at *
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := AsIf.Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
  have tab := Log.table_near j65
  have nc := AsIf.Softplus.near_center m23
  obtain ⟨Kh, Kl, kn, ks⟩ := ld
  rw [Logf.centers_eq _ j65, ln2_same] at kn
  generalize (m+2^16)/2^17 = j at *
  have rc : real (ASIF_LOG2_INVC.getD j 0) = ((AsIf.Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; norm_num; ring
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize AsIf.Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have m0 : (0:ℝ) ≤ (m:ℝ)/2^23 := by positivity
  have m1 : (m:ℝ)/2^23 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast m23.le
  obtain ⟨-, fs, vs⟩ := AsIf.E1.significand_val m23
  have rs : real (AsIf.Log2.significand m) = 1 + (m:ℝ)/2^23 := by
    unfold real; rw [vs]; push_cast; field_simp; norm_num; ring
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have near : |M*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : (((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ).natAbs : ℕ)) : ℝ) ≤ ((77*2^18 - 2^12 : ℕ) : ℝ) := Nat.cast_le.mpr nc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    rw [show M*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hM]; push_cast; field_simp; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  rw [← hM] at rs rx
  obtain ⟨fz, rz⟩ := zero_word
  have ol : Softsign.Ok ⟨AsIf.Log2.significand m, 0x00000000#32⟩ := ⟨fs, fz, by dsimp only; rw [rz, abs_zero]; positivity⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rs fc rc (by linarith) (by linarith) (by linarith) (by linarith) near
  rw [rz, add_zero] at z5
  generalize AsIf.Logcosh.reduced ⟨AsIf.Log2.significand m, 0x00000000#32⟩ c = z at *
  -- the polynomial
  obtain ⟨b1, b2, b3, b4, b5⟩ := AsIf.E1.body_near (inside_small z1 z2 z3 z4)
  generalize AsIf.Logcosh.logBody z = b at *
  have U : (0:ℝ) < 2^160 := by positivity
  have size {w : W} {r : ℕ} (h : AsIf.Model.Within (Real32.rv w*AsIf.Model.unit) (r:ℚ)) : |real w| ≤ r/2^160 := by
    have h := within_real h
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U, Rat.cast_natCast] at h
    rwa [le_div_iff₀ U]
  have b3 := size b3
  have b4 := size b4
  have b5 := within_real b5
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, ← Softsign.real_rv,
    ← Softsign.real_rv, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_natCast,
    ← le_div_iff₀ U] at b5
  change |dv b - Log.poly AsIf.Logf.coeffs (dv z)| ≤ _ at b5
  have C0 : (0:ℝ) < I/256 := by linarith
  have n1 := abs_le.mp near
  have z5' := abs_le.mp z5
  have sz : |dv z| ≤ 77/2^13 := by
    rw [abs_le]; norm_num [-abs_nonneg, -abs_pos] at *; constructor <;> linarith [z5'.1, z5'.2, n1.1, n1.2]
  have p := abs_le.mp (Logf.ln_poly_near sz)
  have cl := Log.log_close (B := 0.99) (by norm_num) (show 0.99 ≤ 1 + dv z by
      have := (abs_le.mp sz).1; norm_num at this ⊢; linarith) (show 0.99 ≤ M*((I:ℝ)/256) by
      linarith [n1.1])
    (show |1 + dv z - M*((I:ℝ)/256)| ≤ 104/10/2^49 by
      rwa [show 1 + dv z - M*((I:ℝ)/256) = dv z - (M*((I:ℝ)/256) - 1) by ring])
  have cl := abs_le.mp cl
  have b5' := abs_le.mp b5
  have low : |dv b - log (M*((I:ℝ)/256))| ≤ 5.6/2^48 := by
    rw [abs_le]
    norm_num at b5' p cl ⊢
    constructor <;> linarith [b5'.1, b5'.2, p.1, p.2, cl.1, cl.2]
  -- the table
  have total : log (real x) = log (M*((I:ℝ)/256)) + (-log ((I:ℝ)/256) - n*log 2) := by
    rw [rx, Real.log_mul (by linarith) (by positivity), Real.log_mul (by linarith) C0.ne', one_div, Real.log_inv, Real.log_pow]
    ring
  have t := abs_le.mp tab
  have l2 := abs_le.mp Log.ln2_near
  have nn : (n:ℝ) ≤ 150 := by exact_mod_cast n150.le
  have n0 := Nat.cast_nonneg (α := ℝ) n
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((Log.lnTable.getD j 0 : ℤ) : ℝ)/2^100 - n*((Log.ln2 : ℝ)/2^100) := ⟨_, rfl⟩
  have Tn : |T - (-log ((I:ℝ)/256) - n*log 2)| ≤ 1/2^90 := by
    have q : |(n:ℝ)*(log 2 - (Log.ln2 : ℝ)/2^100)| ≤ 150*(1/2^99) := by
      rw [abs_mul, abs_of_nonneg n0]; exact mul_le_mul nn Log.ln2_near (abs_nonneg _) (by norm_num)
    have q := abs_le.mp q
    rw [hT, abs_le]
    norm_num at t q ⊢
    constructor <;> linarith [t.1, t.2, q.1, q.2]
  have kv : |dv K - T| ≤ (3.25*|T| + 1/4)/2^48 := by
    have h : ((2*(val K.hi + val K.lo - (Log.lnTable.getD j 0 - n*Log.ln2)*2^49).natAbs : ℕ) : ℝ) ≤
        ((13*(Log.lnTable.getD j 0 - n*Log.ln2).natAbs + 2^100 : ℕ) : ℝ) := by exact_mod_cast kn
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h
    push_cast at h
    have e1 : dv K - T = ((val K.hi : ℝ) + val K.lo - ((Log.lnTable.getD j 0 : ℤ) - n*(Log.ln2 : ℤ))*2^49)/2^149 := by
      unfold dv real; rw [hT]; field_simp
    have e2 : |T| = |((Log.lnTable.getD j 0 : ℤ) : ℝ) - n*(Log.ln2 : ℤ)|/2^100 := by
      rw [hT, show ((Log.lnTable.getD j 0 : ℤ) : ℝ)/2^100 - n*((Log.ln2 : ℝ)/2^100) =
        (((Log.lnTable.getD j 0 : ℤ) : ℝ) - n*(Log.ln2 : ℤ))/2^100 by ring, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    rw [e1, e2, abs_div, abs_of_pos S0, div_le_iff₀ S0]
    have h : |((val K.hi : ℝ) + val K.lo - ((Log.lnTable.getD j 0 : ℤ) - n*(Log.ln2 : ℤ))*2^49)| ≤
        (13*|((Log.lnTable.getD j 0 : ℤ) : ℝ) - n*(Log.ln2 : ℤ)| + 2^100)/2 := by linarith
    refine h.trans (le_of_eq ?_)
    norm_num; ring
  have ksm : |real K.lo| ≤ 1/2^23*|real K.hi| + 1/2^32 := by
    have h : (((val K.lo).natAbs : ℕ) : ℝ)*2^23 ≤ (((val K.hi).natAbs : ℕ) : ℝ) + 2^140 := by exact_mod_cast ks
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h
    unfold real
    rw [abs_div, abs_div, abs_of_pos S0]
    have e : 1/2^23*(|(val K.hi : ℝ)|/2^149) + 1/2^32 = (|(val K.hi : ℝ)| + 2^140)/2^23/2^149 := by field_simp
    rw [e]; gcongr; rw [le_div_iff₀ (by positivity)]; exact h
  -- sizes
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (real x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = log (M*((I:ℝ)/256)) := ⟨_, rfl⟩
  rw [← hℓ] at total ⊢
  rw [← hw] at total low
  have wb : |w| ≤ 78/2^13 := by
    have g := n1
    rw [hw, abs_le]
    have x1 : (0.99:ℝ) ≤ M*((I:ℝ)/256) := by linarith [g.1]
    constructor
    · have h := Real.one_sub_inv_le_log_of_pos (show 0 < M*((I:ℝ)/256) by linarith)
      have k : (M*((I:ℝ)/256))⁻¹ ≤ 1 + 78/2^13 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        have k0 : (1 + 78/2^13 : ℝ)⁻¹ ≤ 1 - 77/2^13 + 1/2^19 := by norm_num
        linarith [g.1]
      linarith
    · have h := Real.log_le_sub_one_of_pos (show 0 < M*((I:ℝ)/256) by linarith)
      linarith [g.2]
  have wb' := abs_le.mp wb
  have Tn' := abs_le.mp Tn
  have Tl : |T| ≤ |ℓ| + 1/2^6 := by
    have : T = ℓ - w + (T - (-log ((I:ℝ)/256) - n*log 2)) := by rw [total]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub ℓ w
    norm_num [-abs_nonneg] at *; linarith
  have ℓb : |ℓ| ≤ 150 := by
    have x0' : 0 < real x := by rw [rx]; have : 0 < M := by linarith
                                positivity
    rw [hℓ, rx, Real.log_mul (by linarith) (by positivity), one_div, Real.log_inv, Real.log_pow, abs_le]
    have a := Real.log_nonneg (show 1 ≤ M by linarith)
    have b := Real.log_le_sub_one_of_pos (show 0 < M by linarith)
    have c := Real.log_two_lt_d9
    have c' := Real.log_two_gt_d9
    constructor <;> nlinarith
  have Kv := abs_near kv
  have Kd : |real K.hi| ≤ |dv K| + |real K.lo| := by
    have := abs_sub (dv K) (real K.lo)
    rwa [show dv K - real K.lo = real K.hi by unfold dv; ring] at this
  have T0 := abs_nonneg T
  have ℓ0 := abs_nonneg ℓ
  have Kh1 : |real K.hi| ≤ |ℓ| + 1/2^5 := by norm_num [-abs_nonneg] at *; linarith
  have lows : |real K.lo| + |real b.lo| ≤ 1/2^23*|ℓ| + 1/2^26 := by norm_num [-abs_nonneg] at *; linarith
  have both : |real K.hi + real b.hi| ≤ |ℓ| + 1/2^20*|ℓ| + 1/2^20 := by
    have e : real K.hi + real b.hi = ℓ + ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w) - (real K.lo + real b.lo)) := by
      rw [total]; unfold dv; ring
    rw [e]
    have a1 := abs_add_le ℓ ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w) - (real K.lo + real b.lo))
    have a2 := abs_sub ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w)) (real K.lo + real b.lo)
    have a3 := abs_add_le ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2))) (dv b - w)
    have a4 := abs_add_le (dv K - T) (T - (-log ((I:ℝ)/256) - n*log 2))
    have a5 := abs_add_le (real K.lo) (real b.lo)
    norm_num [-abs_nonneg] at *; linarith
  have B1 : |real b.hi| ≤ 1 := b3.trans (by norm_num)
  obtain ⟨f1, f2, e1, e2⟩ := add_any Kh Kl b1 b2 lows (by linarith) (by linarith)
  refine ⟨f1, f2, ?_⟩
  have assemble {E : ℝ} (h : |dv (asif_df_add K b) - (dv K + dv b)| ≤ E) :
      |dv (asif_df_add K b) - ℓ| ≤ E + (3.25*(|ℓ| + 1/2^6) + 1/4)/2^48 + 1/2^90 + 5.6/2^48 := by
    have e : dv (asif_df_add K b) - ℓ = (dv (asif_df_add K b) - (dv K + dv b)) + (dv K - T) +
        (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w) := by rw [total]; ring
    rw [e]
    have a1 := abs_add_le ((dv (asif_df_add K b) - (dv K + dv b)) + (dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2))) (dv b - w)
    have a2 := abs_add_le ((dv (asif_df_add K b) - (dv K + dv b)) + (dv K - T)) (T - (-log ((I:ℝ)/256) - n*log 2))
    have a3 := abs_add_le (dv (asif_df_add K b) - (dv K + dv b)) (dv K - T)
    have k : (3.25*|T| + 1/4)/2^48 ≤ (3.25*(|ℓ| + 1/2^6) + 1/4)/2^48 := by gcongr
    linarith
  by_cases big : |ℓ| ≤ 1/2^6
  · have := assemble e1
    constructor
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
  · -- no cancellation
    have big := not_le.mp big
    have away : 1/2*|ℓ| ≤ |real K.hi + real b.hi| := by
      have e : ℓ = (real K.hi + real b.hi) + ((real K.lo + real b.lo) - ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w))) := by
        rw [total]; unfold dv; ring
      have a1 := abs_add_le (real K.hi + real b.hi) ((real K.lo + real b.lo) - ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w)))
      rw [← e] at a1
      have a2 := abs_sub (real K.lo + real b.lo) ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2)) + (dv b - w))
      have a3 := abs_add_le ((dv K - T) + (T - (-log ((I:ℝ)/256) - n*log 2))) (dv b - w)
      have a4 := abs_add_le (dv K - T) (T - (-log ((I:ℝ)/256) - n*log 2))
      have a5 := abs_add_le (real K.lo) (real b.lo)
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨o, e3⟩ := Asin.df_add_real Kh Kl b1 b2 lows (by norm_num [-abs_nonneg] at *; linarith) (by linarith)
    have := assemble e3
    have t := (LambertW.top_of o).1
    have s := o.small
    have n := abs_near this
    constructor
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith

end AsIfReal.E1
