import AsIf.Math64.PowNear
import AsIfReal.Math64.Normal
import AsIfReal.Math64.PowfNear

/-!
The exact slow path of `pow`, `kernels/math64/pow_near.h`, over the real numbers: it gives the
nearest binary64 number to `x^y`, ties to even, when `x^y` lies between two neighbors.
-/

namespace AsIfReal.Math64.PowNear
open AsIf AsIf.Grid AsIf.Math64 AsIf.Math64.PowNear Real
open AsIf.Math64.PowfNear (sub_int)
open PowfNear (num lead_real)

/-! The parts of a word. -/

/-- The parts of a finite number. The significand has 53 bits above the least exponent. -/
theorem split64_range {u : W64} (h : u.toNat < 0x7ff0000000000000) :
    (asif_m64_split64 u).m.toNat < 2^53 ∧ -1074 ≤ (asif_m64_split64 u).e.toInt ∧
    (asif_m64_split64 u).e.toInt ≤ 971 ∧
    ((asif_m64_split64 u).e.toInt = -1074 ∨ 2^52 ≤ (asif_m64_split64 u).m.toNat) := by
  obtain ⟨m, e⟩ := split64_spec u
  obtain ⟨m1, m2⟩ := mant_range u.toNat
  rw [m, e]
  refine ⟨m1, by omega, ?_, m2.imp_left fun h => by rw [h]; rfl⟩
  unfold Dyadic.shift
  omega

theorem split64_real (u : W64) : num (asif_m64_split64 u) = point .binary64 u.toNat := by
  obtain ⟨m, e⟩ := split64_spec u
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q := ⟨_, rfl⟩
  have q' : q = 1074 := hq
  unfold num point
  rw [m, e, ← hq, show Format.binary64.n = 2^52 from rfl, Dyadic.fields,
    show (1074:ℤ) = (q:ℤ) by omega, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]

/-- The midpoint above a code. -/
theorem mid_split {c : W64} (h : c.toNat < 0x7ff0000000000000) :
    let p := asif_m64_split64 c
    let z := Sbinary.mk (2#64 * p.m + 1#64) (p.e - 1#32)
    z.m.toNat = 2*p.m.toNat + 1 ∧ z.e.toInt = p.e.toInt - 1 ∧
      num z = cut .binary64 c.toNat := by
  obtain ⟨m, lo, hi, -⟩ := split64_range h
  obtain ⟨sm, se⟩ := split64_spec c
  dsimp only
  have c1 : (1#32).toInt = 1 := by decide
  have m1 : (2#64 * (asif_m64_split64 c).m + 1#64).toNat = 2*(asif_m64_split64 c).m.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64).toNat = 2 by rfl,
      show (1#64).toNat = 1 by rfl]
    omega
  have e1 : ((asif_m64_split64 c).e - 1#32).toInt = (asif_m64_split64 c).e.toInt - 1 := by
    rw [sub_int (by omega) (by omega), c1]
  refine ⟨m1, e1, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q + 1 := ⟨_, rfl⟩
  have q' : q = 1075 := hq
  have v : value (2^52) c.toNat + value (2^52) (c.toNat+1) =
      (2 * Dyadic.mant (2^52) c.toNat + 1) * 2^Dyadic.shift (2^52) c.toNat := by
    rw [step (by decide), Dyadic.fields]
    unfold spacing Dyadic.shift
    ring
  unfold num cut
  rw [m1, e1, sm, se, ← hq, show Format.binary64.n = 2^52 from rfl, v, sub_sub,
    show (1074:ℤ) + 1 = (q:ℤ) by omega, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]

/-- A word with its sign. -/
theorem real_sign (w : W64) : real64 w =
    sgn (BitVec.setWidth 32 (w >>> 63)) * point .binary64 (w &&& 0x7fffffffffffffff#64).toNat := by
  have a : (w &&& 0x7fffffffffffffff#64).toNat = w.toNat % 2^63 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have l := w.isLt
  have b : (BitVec.setWidth 32 (w >>> 63)).toNat = w.toNat / 2^63 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨p, n⟩ := real64_split w
  have e : point .binary64 (w.toNat % 2^63) = (value (2^52) (w.toNat % 2^63) : ℝ) / 2^1074 := rfl
  rw [a, e]
  by_cases c : w.toNat < 2^63
  · have z : BitVec.setWidth 32 (w >>> 63) = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [b, Nat.div_eq_of_lt c]; rfl)
    rw [p c, sgn, ite_eq_left z, Int.cast_one, one_mul]
  · have z : BitVec.setWidth 32 (w >>> 63) ≠ 0#32 := fun z => by
      have := congrArg BitVec.toNat z
      rw [b, show (0#32).toNat = 0 by rfl] at this
      omega
    rw [n (by omega), sgn, ite_eq_right z, Int.cast_neg, Int.cast_one, neg_one_mul]

/-! The test for a tie. -/

/-- **The test for a tie is exact.** The only midpoint with the significand 1 is `2^-1075`. -/
theorem tie_iff {x y z : Sbinary} {minus : W} (x0 : x.m ≠ 0#64) (x1 : x.m.toNat < 2^53)
    (x2 : -1074 ≤ x.e.toInt) (x3 : x.e.toInt ≤ 971) (y0 : y.m ≠ 0#64) (y1 : y.m.toNat < 2^53)
    (y2 : -1074 ≤ y.e.toInt) (y3 : y.e.toInt ≤ 971) (z0 : z.m.toNat % 2 = 1)
    (z1 : z.m.toNat < 2^54) (z2 : -1075 ≤ z.e.toInt) (z3 : z.e.toInt ≤ 970)
    (low : z.m.toNat = 1 → z.e.toInt = -1075) (ne : num x ≠ 1) :
    asif_m64_pow_tie x minus y z ≠ 0#32 ↔ num x ^ (sgn minus * num y) = num z := by
  obtain ⟨a, i, o, j, ea, oa, eo, oo, i53, j53, t⟩ :=
    tie_spec (minus := minus) x0 x1 x2 x3 y0 y1 y2 y3 z1 z2 z3
  refine t.trans ?_
  clear t
  have p2 (t : ℕ) : 0 < 2^t := by positivity
  have a53 : a < 2^53 := lt_of_le_of_lt (by rw [ea]; exact Nat.le_mul_of_pos_right _ (p2 i)) x1
  have hx : num x = a * 2^(x.e.toInt + i) := by
    unfold num
    rw [ea, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  have b1 : -1074 ≤ x.e.toInt + i := by omega
  have b2 : x.e.toInt + i ≤ 1023 := by omega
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
  have mid : o * 2^K.toNat ≤ 1075 → K ≤ 10 := fun h => by
    by_contra c
    have : 2^11 ≤ o * 2^K.toNat :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have rl : (-K).toNat ≤ 10 → -10 ≤ K := fun h => by omega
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
  · rintro ⟨-, -, -, e, c⟩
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
    obtain ⟨dv, short⟩ := rpow_few_bits (c := (z.m.toNat : ℤ)) (C := 2^54) (N := 34) (K := 5) oa a53
      hx hY hN (by exact_mod_cast z1) (by norm_num) (by norm_num)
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
      -- `2^r` divides `b`, and the rest of `b` times `n` is 1075.
      have r10 : r ≤ 10 := by
        by_contra k
        obtain ⟨q, hq⟩ : (2:ℤ)^11 ∣ b := (pow_dvd_pow _ (by omega)).trans dv
        omega
      have n1075 : n ≤ 1075 := by
        obtain ⟨q, hq⟩ := dv
        have p : (0:ℤ) < 2^r := by positivity
        have f : q * (sgn minus * n) = -1075 := by
          rw [low c1, hq] at e
          refine mul_left_cancel₀ p.ne' ?_
          rw [← mul_assoc, e, mul_comm]
        have : (n:ℤ) ∣ 1075 := by
          rcases hs with h | h <;> rw [h.1] at f
          · exact ⟨-q, by linarith⟩
          · exact ⟨q, by linarith⟩
        exact_mod_cast Int.le_of_dvd (by norm_num) this
      exact ⟨rl r10, mid n1075, n1075, e, .inl ⟨a1, c1⟩⟩
    · obtain ⟨n1, n2, r5, -⟩ := short.resolve_left a1
      obtain ⟨-, g, h1, h2⟩ := c.resolve_left fun h => a1 h.1
      have s1 : sgn minus = 1 ∧ (minus != 0#32) = false := by
        rcases hs with h | h
        · exact h
        · rw [h.1] at n1; omega
      rw [s1.1, one_mul] at n1 n2 h2
      rw [Int.toNat_natCast] at h2
      refine ⟨rl (by omega), mid (by omega), by omega, e, .inr ⟨a1, s1.2, by omega, r5, ?_⟩⟩
      rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm]

/-! The result. -/

/-- The exponent as `asif_m64_ln_side` takes it. -/
theorem dyadic_split {y : Sbinary} {minus : W} (y1 : y.m.toNat < 2^53) (y2 : -1074 ≤ y.e.toInt)
    (y3 : y.e.toInt ≤ 11) :
    dyadic minus (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
      (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e)) = sgn minus * num y := by
  have l := y.e.isLt
  have t := BitVec.toInt_eq_toNat_cond y.e
  unfold dyadic num
  rw [BitVec.slt_eq_decide, show (0#32).toInt = 0 by decide]
  congr 1
  by_cases c : 0 < y.e.toInt
  · have e : y.e.toNat = y.e.toInt.toNat := by split at t <;> omega
    have p : y.m.toNat * 2^y.e.toInt.toNat < 2^53 * 2^11 :=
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

/-- **The slow path of `pow`.** If `x^y` lies between the numbers with the codes `c` and `c+1`, the
program ends with the nearest of the two, ties to even. The number after the largest one is
`2^1024`, with the code of infinity. -/
theorem near_spec {c ux uy : W64} (hc : c.toNat < 0x7ff0000000000000) (x0 : 0 < ux.toNat)
    (x1 : ux.toNat < 0x7ff0000000000000) (ne : real64 ux ≠ 1) (y0 : uy.toNat % 2^63 ≠ 0)
    (y1 : uy.toNat % 2^63 < 0x43f0000000000000)
    (lo : point .binary64 c.toNat ≤ real64 ux ^ real64 uy)
    (hi : real64 ux ^ real64 uy ≤ point .binary64 (c.toNat+1)) :
    ∃ r, Nearest64 (real64 ux ^ real64 uy) r ∧
      ∃ N, ∀ fuel ≥ N, asif_m64_pow_near fuel c ux uy = some r := by
  have ay : (uy &&& 0x7fffffffffffffff#64).toNat = uy.toNat % 2^63 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have rx : real64 ux = num (asif_m64_split64 ux) := by
    rw [split64_real, real64_pos (by omega)]
  have ry := real_sign uy
  rw [← split64_real] at ry
  obtain ⟨xm, xl, xh, -⟩ := split64_range x1
  obtain ⟨ym, yl, yh, -⟩ := split64_range (u := uy &&& 0x7fffffffffffffff#64) (by omega)
  obtain ⟨pm, pl, ph, pn⟩ := split64_range hc
  obtain ⟨zm, ze, zc⟩ := mid_split hc
  have xz := split64_nonzero (u := ux) (by rintro rfl; exact absurd x0 (by decide))
  have yz := split64_nonzero (u := uy &&& 0x7fffffffffffffff#64)
    (fun h => y0 (by rw [← ay, h]; rfl))
  have y11 : (asif_m64_split64 (uy &&& 0x7fffffffffffffff#64)).e.toInt ≤ 11 := by
    rw [(split64_spec _).2, ay]
    unfold Dyadic.shift
    omega
  have side := nearest_of_side (f := .binary64) hc lo hi
  rw [← zc] at side
  unfold asif_m64_pow_near
  dsimp only
  have tie := tie_iff (minus := BitVec.setWidth 32 (uy >>> 63)) xz xm xl xh yz ym yl yh
    (z := ⟨2#64 * (asif_m64_split64 c).m + 1#64, (asif_m64_split64 c).e - 1#32⟩)
    (by rw [zm]; omega) (by rw [zm]; omega) (by rw [ze]; omega) (by rw [ze]; omega)
    (by rw [zm, ze]; omega) (by rw [← rx]; exact ne)
  rw [← rx, ← ry] at tie
  have zz : 2#64 * (asif_m64_split64 c).m + 1#64 ≠ 0#64 := fun h => by
    dsimp only at zm
    rw [h] at zm
    exact absurd zm (by simp)
  obtain ⟨mx, sx⟩ := lead_real xz (by omega) (by omega) (by omega)
  obtain ⟨mz, sz⟩ := lead_real
    (v := ⟨2#64 * (asif_m64_split64 c).m + 1#64, (asif_m64_split64 c).e - 1#32⟩)
    zz (by rw [zm]; omega) (by rw [ze]; omega) (by rw [ze]; omega)
  have dy := dyadic_split (minus := BitVec.setWidth 32 (uy >>> 63)) ym yl y11
  rw [← ry] at dy
  rw [← rx] at sx
  clear xm xl xh ym yl yh y11 ry rx zm ze zz pm pl ph pn
  by_cases t : asif_m64_pow_tie (asif_m64_split64 ux) (BitVec.setWidth 32 (uy >>> 63))
      (asif_m64_split64 (uy &&& 0x7fffffffffffffff#64))
      ⟨2#64 * (asif_m64_split64 c).m + 1#64, (asif_m64_split64 c).e - 1#32⟩ = 0#32
  · simp only [t, bne_self_eq_false, Bool.cond_false]
    have no := mt tie.mpr (not_not.mpr t)
    rw [← sx, ← sz, ← dy] at no
    obtain ⟨N, hN⟩ := ln_side_rpow_ends mz mx no
    rw [sx, sz, dy] at hN
    refine ⟨c + BitVec.setWidth 64 (if num ⟨2#64 * (asif_m64_split64 c).m + 1#64,
      (asif_m64_split64 c).e - 1#32⟩ < real64 ux ^ real64 uy then 1#32 else 0#32), ?_, N,
      fun fuel hf => by rw [hN fuel hf]⟩
    rw [sx, sz, dy] at no
    unfold Nearest64
    split
    · rename_i h
      rw [BitVec.toNat_add, show (BitVec.setWidth 64 1#32).toNat = 1 by rfl,
        Nat.mod_eq_of_lt (by omega)]
      exact side.1 h
    · rename_i h
      rw [BitVec.toNat_add, show (BitVec.setWidth 64 0#32).toNat = 0 by rfl, Nat.add_zero,
        Nat.mod_eq_of_lt c.isLt]
      exact side.2.1 (lt_of_le_of_ne (not_lt.mp h) no)
  · simp only [bne_iff_ne.mpr t, Bool.cond_true]
    refine ⟨_, ?_, 0, fun fuel _ => rfl⟩
    unfold Nearest64
    have o : (c &&& 1#64).toNat = c.toNat % 2 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [BitVec.toNat_add, o, Nat.mod_eq_of_lt (by omega)]
    exact side.2.2 (tie.mp t).symm

end AsIfReal.Math64.PowNear
