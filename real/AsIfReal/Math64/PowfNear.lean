import AsIf.Math64.PowfNear
import AsIfReal.Math64.Fmaf
import AsIfReal.Math64.LnSide

/-!
The exact slow path of `powf`, `kernels/math64/powf_near.h`, over the real numbers: it gives the
nearest binary32 number to `x^y`, ties to even, when `x^y` lies between two neighbors.
-/

namespace AsIfReal.Math64.PowfNear
open AsIf AsIf.Grid AsIf.Math64 AsIf.Math64.PowfNear AsIf.EFT.Lane Real

/-- The number `m * 2^e`. -/
noncomputable def num (v : Sbinary) : ℝ := v.m.toNat * 2^v.e.toInt

theorem two_split (e : ℤ) (h : -149 ≤ e) : (2:ℝ)^(e+149).toNat / 2^149 = 2^e := by
  rw [← zpow_natCast, ← zpow_natCast (2:ℝ) 149, ← zpow_sub₀ (by norm_num)]
  congr 1
  push_cast
  omega

theorem split32_real {u : W} (h : u.toNat < 0x7f800000) :
    num (asif_m64_split32 u) = point .binary32 u.toNat := by
  obtain ⟨-, lo, -, -, v, -⟩ := split32_spec h
  have v : value Format.binary32.n u.toNat = _ := v
  unfold num point
  rw [v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
  exact congrArg _ (two_split _ lo).symm

/-- The midpoint above a code. -/
theorem mid_split {c : W} (h : c.toNat < 0x7f800000) :
    let p := asif_m64_split32 c
    let z := Sbinary.mk (2#64 * p.m + 1#64) (p.e - 1#32)
    z.m.toNat = 2*p.m.toNat + 1 ∧ z.e.toInt = p.e.toInt - 1 ∧
      num z = cut .binary32 c.toNat := by
  obtain ⟨m, lo, hi, -, v, s⟩ := split32_spec h
  have v : value Format.binary32.n c.toNat = _ := v
  have s : spacing Format.binary32.n c.toNat = _ := s
  dsimp only
  have c1 : (1#32).toInt = 1 := by decide
  have m1 : (2#64 * (asif_m64_split32 c).m + 1#64).toNat = 2*(asif_m64_split32 c).m.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64).toNat = 2 by rfl,
      show (1#64).toNat = 1 by rfl]
    omega
  have e1 : ((asif_m64_split32 c).e - 1#32).toInt = (asif_m64_split32 c).e.toInt - 1 := by
    rw [sub_int (by omega) (by omega), c1]
  refine ⟨m1, e1, ?_⟩
  unfold num cut
  rw [m1, e1, step Format.binary32.nt, v, s, zpow_sub₀ (by norm_num), ← two_split _ lo]
  push_cast
  rw [show (2:ℝ)^(Format.binary32.q+1) = 2^149 * 2 from pow_succ _ _]
  generalize (2:ℝ)^149 = d
  ring

theorem lead_real {v : Sbinary} (h0 : v.m ≠ 0#64) (h : v.m.toNat < 2^25)
    (lo : -2^20 ≤ v.e.toInt) (hi : v.e.toInt ≤ 2^20) :
    Mantissa (asif_m64_lead v).m ∧ scaled (asif_m64_lead v).m (asif_m64_lead v).e = num v := by
  obtain ⟨s, -, m, m1, m2, -, e⟩ := lead_spec h0 h lo hi
  refine ⟨⟨m1, m2⟩, ?_⟩
  unfold scaled num
  rw [m, e, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast,
    show (2:ℝ)^(57:ℤ) = 2^57 by norm_cast]
  push_cast
  field_simp

/-- A word with its sign. -/
theorem real_sign (w : W) :
    AsIfReal.real w = sgn (w >>> 31) * point .binary32 (w &&& 0x7fffffff#32).toNat := by
  have a : (w &&& 0x7fffffff#32).toNat = w.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have b : (w >>> 31).toNat = w.toNat / 2^31 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have l := w.isLt
  obtain ⟨v, p, n⟩ := val_code w
  have v : (val w).natAbs = value Format.binary32.n (w.toNat % 2^31) := v
  unfold AsIfReal.real point
  rw [a, ← v]
  by_cases c : w.toNat < 2^31
  · have z : w >>> 31 = 0#32 := BitVec.eq_of_toNat_eq (by rw [b, Nat.div_eq_of_lt c]; rfl)
    have e : val w = (val w).natAbs := by have := p c; omega
    rw [sgn, ite_eq_left z, Int.cast_one, one_mul]
    conv_lhs => rw [e, Int.cast_natCast]
    rfl
  · have z : w >>> 31 ≠ 0#32 := fun z => by
      have := congrArg BitVec.toNat z
      rw [b, show (0#32).toNat = 0 by rfl] at this
      omega
    have e : val w = -(val w).natAbs := by have := n (by omega); omega
    rw [sgn, ite_eq_right z, Int.cast_neg, Int.cast_one, neg_one_mul, ← neg_div]
    conv_lhs => rw [e, Int.cast_neg, Int.cast_natCast]
    rfl

/-! The test for a tie. -/

/-- **The test for a tie is exact.** -/
theorem tie_iff {x y z : Sbinary} {minus : W} (x0 : x.m ≠ 0#64) (x1 : x.m.toNat < 2^24)
    (x2 : -149 ≤ x.e.toInt) (x3 : x.e.toInt ≤ 104) (y0 : y.m ≠ 0#64) (y1 : y.m.toNat < 2^24)
    (y2 : -149 ≤ y.e.toInt) (y3 : y.e.toInt ≤ 104) (z0 : z.m.toNat % 2 = 1)
    (z1 : z.m.toNat < 2^25) (z2 : -150 ≤ z.e.toInt) (z3 : z.e.toInt ≤ 103) (ne : num x ≠ 1) :
    asif_m64_powf_tie x minus y z ≠ 0#32 ↔ num x ^ (sgn minus * num y) = num z := by
  obtain ⟨a, i, o, j, ea, oa, eo, oo, i24, j24, t⟩ :=
    tie_spec (minus := minus) x0 x1 x2 x3 y0 y1 y2 y3 z1 z2 z3
  refine t.trans ?_
  clear t
  have p2 (t : ℕ) : 0 < 2^t := by positivity
  have a24 : a < 2^24 := lt_of_le_of_lt (by rw [ea]; exact Nat.le_mul_of_pos_right _ (p2 i)) x1
  have hx : num x = a * 2^(x.e.toInt + i) := by
    unfold num
    rw [ea, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  have b1 : -149 ≤ x.e.toInt + i := by omega
  have b2 : x.e.toInt + i ≤ 127 := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = y.e.toInt + j := ⟨_, rfl⟩
  have hy : num y * 2^(-K).toNat = (o * 2^K.toNat : ℕ) := by
    unfold num
    rw [eo]
    push_cast
    have : (2:ℝ)^j * 2^y.e.toInt * 2^(-K).toNat = 2^K.toNat := by
      rw [← zpow_natCast, ← zpow_natCast (2:ℝ) (-K).toNat, ← zpow_natCast (2:ℝ) K.toNat,
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    rw [mul_assoc, mul_assoc, ← mul_assoc ((2:ℝ)^j), this]
  have hn : (-K).toNat = 0 ∨ (o * 2^K.toNat) % 2 = 1 := by
    rcases le_total 0 K with h | h
    · left; omega
    · right; rw [show K.toNat = 0 by omega]; omega
  have n0 : 0 < o * 2^K.toNat := Nat.mul_pos (by omega) (p2 _)
  rw [← hK]
  generalize x.e.toInt + i = b at *
  have big : 8 < K → 2^9 ≤ o * 2^K.toNat := fun h =>
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have low : K < -7 → 8 ≤ (-K).toNat := fun h => by omega
  have mid : o * 2^K.toNat ≤ 16 → K ≤ 8 := fun h => by
    by_contra c
    have := big (by omega)
    omega
  have rl : (-K).toNat ≤ 3 → -7 ≤ K := fun h => by omega
  have rz : 0 ≤ K → (-K).toNat = 0 := fun h => by omega
  generalize o * 2^K.toNat = n at *
  generalize (-K).toNat = r at *
  have hs : (sgn minus = 1 ∧ (minus != 0#32) = false) ∨
      (sgn minus = -1 ∧ (minus != 0#32) = true) := by
    unfold sgn
    by_cases c : minus = 0#32
    · exact .inl ⟨ite_eq_left c, by simpa using c⟩
    · exact .inr ⟨ite_eq_right c, by simpa using c⟩
  have hY : (sgn minus * num y) * 2^r = ((sgn minus * n : ℤ) : ℝ) := by
    rw [mul_assoc, hy]; push_cast; rfl
  have hN : r = 0 ∨ (sgn minus * n) % 2 = 1 := by
    rcases hs with h | h <;> rw [h.1] <;> omega
  have c0 : (0:ℝ) < z.m.toNat := by exact_mod_cast (show 0 < z.m.toNat by omega)
  have a0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have eq : (if (minus != 0#32) = true then -(b*n) else b*n) = b * (sgn minus * n) := by
    rcases hs with h | h <;> rw [h.1, h.2] <;> simp
  unfold Tie
  rw [eq]
  constructor
  · rintro ⟨-, -, e, c⟩
    refine (rpow_eq_iff (by rw [hx]; positivity) (by unfold num; positivity) hY).mpr ?_
    have r2 : (num z)^(2^r) = (z.m.toNat:ℝ)^(2^r) * 2^(z.e.toInt * 2^r) := by
      unfold num
      rw [mul_pow, ← zpow_natCast ((2:ℝ)^z.e.toInt), ← zpow_mul]; push_cast; rfl
    rw [hx, mul_zpow, ← zpow_mul, e, r2]
    congr 1
    rcases c with ⟨a1, c1⟩ | ⟨-, m, -, -, h⟩
    · rw [a1, c1]; simp
    · have s1 : sgn minus = 1 := by
        rcases hs with h | h
        · exact h.1
        · rw [h.2] at m; exact absurd m (by decide)
      rw [s1, one_mul, zpow_natCast]
      exact_mod_cast h
  · intro h
    obtain ⟨e, c⟩ := rpow_dyadic oa z0 hx hY hN h
    obtain ⟨dv, short⟩ := rpow_short (c := (z.m.toNat : ℤ)) oa a24 hx hY hN (by omega)
      (by rw [h]; unfold num; push_cast; rfl)
    by_cases a1 : a = 1
    · have c1 : z.m.toNat = 1 := by
        rcases c with c | ⟨-, g, h1, h2⟩
        · exact c.2
        · rw [a1] at h1
          have := (Nat.pow_eq_one.mp h1.symm).resolve_right (by positivity)
          rw [h2, this, one_pow]
      have b0 : b ≠ 0 := by
        rintro rfl
        exact ne (by rw [hx, a1]; simp)
      refine ⟨?_, ?_, e, .inl ⟨a1, c1⟩⟩
      · by_contra k
        have r8 := low (by omega)
        have d8 : (2:ℤ)^8 ∣ b := (pow_dvd_pow _ r8).trans dv
        obtain ⟨q, hq⟩ := d8
        omega
      · by_contra k
        have n9 := big (by omega)
        have r0 := rz (by omega)
        rw [r0, pow_zero, mul_one] at e
        have q : |b * (sgn minus * n)| = |b| * n := by
          rcases hs with h | h <;> rw [h.1] <;> simp [abs_mul]
        have b3 : 1 ≤ |b| := Int.one_le_abs b0
        have : (1:ℤ) * 2^9 ≤ |b| * n :=
          mul_le_mul b3 (by exact_mod_cast n9) (by positivity) (by positivity)
        rw [← q, e] at this
        have := abs_le.mpr (show -150 ≤ z.e.toInt ∧ z.e.toInt ≤ 150 by omega)
        omega
    · obtain ⟨n1, n2, r3, -⟩ := short.resolve_left a1
      obtain ⟨-, g, h1, h2⟩ := c.resolve_left fun h => a1 h.1
      have s1 : sgn minus = 1 ∧ (minus != 0#32) = false := by
        rcases hs with h | h
        · exact h
        · rw [h.1] at n1; omega
      rw [s1.1, one_mul] at n1 n2 h2
      rw [Int.toNat_natCast] at h2
      refine ⟨rl r3, mid (by omega), e, .inr ⟨a1, s1.2, by omega, r3, ?_⟩⟩
      rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm]

/-! The result. -/

/-- The exponent as `asif_m64_ln_side` takes it. -/
theorem dyadic_split {y : Sbinary} {minus : W} (y1 : y.m.toNat < 2^24) (y2 : -149 ≤ y.e.toInt)
    (y3 : y.e.toInt ≤ 40) :
    dyadic minus (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
      (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e)) = sgn minus * num y := by
  have l := y.e.isLt
  have t := BitVec.toInt_eq_toNat_cond y.e
  unfold dyadic num
  rw [BitVec.slt_eq_decide, show (0#32).toInt = 0 by decide]
  congr 1
  by_cases c : 0 < y.e.toInt
  · have e : y.e.toNat = y.e.toInt.toNat := by split at t <;> omega
    have p : y.m.toNat * 2^y.e.toInt.toNat < 2^24 * 2^40 :=
      Nat.mul_lt_mul_of_lt_of_le y1 (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, e, Nat.mod_eq_of_lt (by omega), show (0#32).toNat = 0 by rfl,
      pow_zero, div_one]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg c.le]
  · have e : (-y.e).toNat = (-y.e.toInt).toNat := by
      rw [BitVec.toNat_neg]
      split at t <;> omega
    rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, e, div_eq_mul_inv, ← zpow_natCast,
      ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

/-- **The slow path of `powf`.** If `x^y` lies between the numbers with the codes `c` and `c+1`, the
program ends with the nearest of the two, ties to even. The number after the largest one is
`2^128`, with the code of infinity. -/
theorem near_spec {c ux uy : W} (hc : c.toNat < 0x7f800000) (x0 : 0 < ux.toNat)
    (x1 : ux.toNat < 0x7f800000) (ne : AsIfReal.real ux ≠ 1) (y0 : uy.toNat % 2^31 ≠ 0)
    (y1 : uy.toNat % 2^31 < 0x5f800000)
    (lo : point .binary32 c.toNat ≤ AsIfReal.real ux ^ AsIfReal.real uy)
    (hi : AsIfReal.real ux ^ AsIfReal.real uy ≤ point .binary32 (c.toNat+1)) :
    ∃ r, Nearest32 (AsIfReal.real ux ^ AsIfReal.real uy) r ∧
      ∃ N, ∀ fuel ≥ N, asif_m64_powf_near fuel c ux uy = some r := by
  have ay : (uy &&& 0x7fffffff#32).toNat = uy.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have rx : AsIfReal.real ux = num (asif_m64_split32 ux) := by
    have w := AsIfReal.real_word (i := ux.toNat) (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
    rw [split32_real x1, w]
    rfl
  have ry := real_sign uy
  rw [← split32_real (by omega)] at ry
  obtain ⟨xm, xl, xh, -, xv, -⟩ := split32_spec x1
  obtain ⟨ym, yl, yh, yn, yv, -⟩ := split32_spec (u := uy &&& 0x7fffffff#32) (by omega)
  obtain ⟨pm, pl, ph, -, -, -⟩ := split32_spec hc
  obtain ⟨zm, ze, zc⟩ := mid_split hc
  have nz {u : W} (h : 0 < u.toNat) (v : value F.n u.toNat = (asif_m64_split32 u).m.toNat *
      2^((asif_m64_split32 u).e.toInt + 149).toNat) : (asif_m64_split32 u).m ≠ 0#64 := by
    intro z
    rw [z, show (0#64).toNat = 0 by rfl, Nat.zero_mul] at v
    have := value_strict h
    omega
  have xz := nz x0 xv
  have yz := nz (by omega) yv
  have y40 : (asif_m64_split32 (uy &&& 0x7fffffff#32)).e.toInt ≤ 40 := by
    by_contra c
    have m : 2^23 ≤ (asif_m64_split32 (uy &&& 0x7fffffff#32)).m.toNat := yn.resolve_left (by omega)
    have h : value F.n (uy &&& 0x7fffffff#32).toNat < value F.n 0x5f800000 :=
      value_strict (by omega)
    have v : value F.n 0x5f800000 = 2^23 * 2^190 := by decide +kernel
    rw [yv, v] at h
    have : 2^23 * 2^190 ≤ (asif_m64_split32 (uy &&& 0x7fffffff#32)).m.toNat *
        2^((asif_m64_split32 (uy &&& 0x7fffffff#32)).e.toInt + 149).toNat :=
      Nat.mul_le_mul m (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact absurd h (Nat.not_lt.mpr this)
  have side := nearest_of_side (f := .binary32) hc lo hi
  rw [← zc] at side
  unfold asif_m64_powf_near
  dsimp only
  simp only [show BitVec.slt 40#32 (asif_m64_split32 (uy &&& 0x7fffffff#32)).e = false from
    decide_eq_false (by rw [show (40#32).toInt = 40 from rfl]; omega), Bool.cond_false]
  have tie := tie_iff (minus := uy >>> 31) xz xm xl xh yz ym yl yh
    (z := ⟨2#64 * (asif_m64_split32 c).m + 1#64, (asif_m64_split32 c).e - 1#32⟩)
    (by rw [zm]; omega) (by rw [zm]; omega) (by rw [ze]; omega) (by rw [ze]; omega)
    (by rw [← rx]; exact ne)
  rw [← rx, ← ry] at tie
  have zz : 2#64 * (asif_m64_split32 c).m + 1#64 ≠ 0#64 := fun h => by
    dsimp only at zm
    rw [h] at zm
    exact absurd zm (by simp)
  obtain ⟨mx, sx⟩ := lead_real xz (by omega) (by omega) (by omega)
  obtain ⟨mz, sz⟩ := lead_real
    (v := ⟨2#64 * (asif_m64_split32 c).m + 1#64, (asif_m64_split32 c).e - 1#32⟩)
    zz (by rw [zm]; omega) (by rw [ze]; omega) (by rw [ze]; omega)
  have dy := dyadic_split (minus := uy >>> 31) ym yl y40
  rw [← ry] at dy
  rw [← rx] at sx
  clear xv yv xm xl xh ym yl yh yn y40 nz ry rx zm ze zz
  by_cases t : asif_m64_powf_tie (asif_m64_split32 ux) (uy >>> 31)
      (asif_m64_split32 (uy &&& 0x7fffffff#32))
      ⟨2#64 * (asif_m64_split32 c).m + 1#64, (asif_m64_split32 c).e - 1#32⟩ = 0#32
  · simp only [t, bne_self_eq_false, Bool.cond_false]
    have no := mt tie.mpr (not_not.mpr t)
    rw [← sx, ← sz, ← dy] at no
    obtain ⟨N, hN⟩ := ln_side_rpow_ends mz mx no
    rw [sx, sz, dy] at hN
    refine ⟨c + (if num ⟨2#64 * (asif_m64_split32 c).m + 1#64, (asif_m64_split32 c).e - 1#32⟩ <
      AsIfReal.real ux ^ AsIfReal.real uy then 1#32 else 0#32), ?_, N,
      fun fuel hf => by rw [hN fuel hf]⟩
    rw [sx, sz, dy] at no
    unfold Nearest32
    split
    · rename_i h
      rw [BitVec.toNat_add, show (1#32).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
      exact side.1 h
    · rename_i h
      rw [BitVec.add_zero]
      exact side.2.1 (lt_of_le_of_ne (not_lt.mp h) no)
  · simp only [bne_iff_ne.mpr t, Bool.cond_true]
    refine ⟨_, ?_, 0, fun fuel _ => rfl⟩
    unfold Nearest32
    have o : (c &&& 1#32).toNat = c.toNat % 2 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [BitVec.toNat_add, o, Nat.mod_eq_of_lt (by omega)]
    exact side.2.2 (tie.mp t).symm

end AsIfReal.Math64.PowfNear
