import AsIf.Float.Dyadic
import AsIf.Math64.PowfNear
import AsIf.Math64.Source.PowNear

/-!
The integers in the exact slow path of `pow`, `kernels/math64/pow_near.h`: the parts of a binary64
number, and the test for `x^y = z` as an equation of natural numbers.
-/

namespace AsIf.Math64.PowNear
open AsIf.Grid AsIf.Math64.PowfNear

/-- The parts of a number without a sign, for every word. `value` counts units of `2^-1074`. -/
theorem split64_spec (u : W64) :
    (asif_m64_split64 u).m.toNat = Dyadic.mant (2^52) u.toNat ∧
    (asif_m64_split64 u).e.toInt = (Dyadic.shift (2^52) u.toNat : Int) - 1074 := by
  have lt := u.isLt
  have hb : (u >>> 52).toNat = u.toNat / 2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hf : (u &&& 0xfffffffffffff#64).toNat = u.toNat % 2^52 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 52
  unfold asif_m64_split64 Dyadic.mant Dyadic.shift
  dsimp only
  by_cases c : u >>> 52 = 0#64
  · have z : u.toNat / 2^52 = 0 := by rw [← hb, c]; rfl
    rw [c, beq_self_eq_true, Bool.cond_true, z, ite_eq_left rfl]
    exact ⟨by rw [hf, Nat.zero_add], (by decide : (-1074#32).toInt = ((0:Nat):Int) - 1074)⟩
  · have z : u.toNat / 2^52 ≠ 0 := fun e => c (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))
    rw [beq_false_of_ne c, Bool.cond_false, ite_eq_right z]
    dsimp only
    constructor
    · rw [BitVec.toNat_or, hf, Nat.or_comm, show (0x10000000000000#64).toNat = 2^52 * 1 by rfl]
      exact (Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 52)) 1).symm
    · have c1075 : (1075#32).toInt = 1075 := by decide
      have s : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat / 2^52 := by
        rw [BitVec.toNat_setWidth, hb]; omega
      have i := nat_int (a := BitVec.setWidth 32 (u >>> 52)) (by omega)
      rw [sub_int (by omega) (by omega), i, c1075, s]
      omega

/-- The size of the significand, which has all its bits above the least exponent. -/
theorem mant_range (i : Nat) : Dyadic.mant (2^52) i < 2^53 ∧
    (Dyadic.shift (2^52) i = 0 ∨ 2^52 ≤ Dyadic.mant (2^52) i) := by
  unfold Dyadic.mant Dyadic.shift
  split <;> omega

theorem split64_nonzero {u : W64} (h : u ≠ 0#64) : (asif_m64_split64 u).m ≠ 0#64 := by
  intro z
  have m := (split64_spec u).1
  rw [z, show (0#64).toNat = 0 by rfl] at m
  refine h (BitVec.eq_of_toNat_eq ?_)
  show u.toNat = 0
  unfold Dyadic.mant at m
  split at m <;> omega

/-! The test for a tie. -/

/-- The equation that the test decides, for `x = a * 2^b`, `|y| = n / 2^r` and `z = m * 2^e`. -/
def Tie (a : Nat) (b : Int) (minus : Bool) (n r m : Nat) (e : Int) : Prop :=
  (if minus then -(b*n) else b*n) = e * 2^r ∧
    (a = 1 ∧ m = 1 ∨ a ≠ 1 ∧ minus = false ∧ n ≤ 34 ∧ r ≤ 5 ∧ a^n = m^(2^r))

theorem tie_spec {x y z : Sbinary} {minus : W} (x0 : x.m ≠ 0#64) (x1 : x.m.toNat < 2^53)
    (x2 : -1074 ≤ x.e.toInt) (x3 : x.e.toInt ≤ 971) (y0 : y.m ≠ 0#64) (y1 : y.m.toNat < 2^53)
    (y2 : -1074 ≤ y.e.toInt) (y3 : y.e.toInt ≤ 971) (z1 : z.m.toNat < 2^54)
    (z2 : -1075 ≤ z.e.toInt) (z3 : z.e.toInt ≤ 970) :
    ∃ (a i o j : Nat), x.m.toNat = a * 2^i ∧ a % 2 = 1 ∧ y.m.toNat = o * 2^j ∧ o % 2 = 1 ∧
      i < 53 ∧ j < 53 ∧
      (asif_m64_pow_tie x minus y z ≠ 0#32 ↔ -10 ≤ y.e.toInt + j ∧ y.e.toInt + j ≤ 10 ∧
        o * 2^(y.e.toInt + j).toNat ≤ 1075 ∧
        Tie a (x.e.toInt + i) (minus != 0#32) (o * 2^(y.e.toInt + j).toNat)
          (-(y.e.toInt + j)).toNat z.m.toNat z.e.toInt) := by
  obtain ⟨tx, ex, ox⟩ := ctzll_spec x0
  obtain ⟨ty, ey, oy⟩ := ctzll_spec y0
  have small {m a t : Nat} (h : m = a * 2^t) (l : m < 2^53) (o : a % 2 = 1) :
      t < 53 ∧ a < 2^53 := by
    have p := Nat.two_pow_pos t
    refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt ?_ l), ?_⟩
    · rw [h]; exact Nat.le_mul_of_pos_left _ (by omega)
    · exact Nat.lt_of_le_of_lt (by rw [h]; exact Nat.le_mul_of_pos_right _ p) l
  obtain ⟨tx, ax⟩ := small ex x1 ox
  obtain ⟨ty, ay⟩ := small ey y1 oy
  refine ⟨_, _, _, _, ex, ox, ey, oy, tx, ty, ?_⟩
  unfold asif_m64_pow_tie
  dsimp only
  have eb : (x.e + ctzll x.m).toInt = x.e.toInt + (ctzll x.m).toNat := by
    have i := nat_int (a := ctzll x.m) (by omega)
    rw [add_int (by omega) (by omega), i]
  have ek : (y.e + ctzll y.m).toInt = y.e.toInt + (ctzll y.m).toNat := by
    have i := nat_int (a := ctzll y.m) (by omega)
    rw [add_int (by omega) (by omega), i]
  rw [← ek, ← eb]
  have b1 : -1074 ≤ (x.e + ctzll x.m).toInt := by omega
  have b2 : (x.e + ctzll x.m).toInt ≤ 1023 := by omega
  clear eb ek ex ey
  generalize x.e + ctzll x.m = b at *
  generalize y.e + ctzll y.m = k at *
  generalize x.m >>> (ctzll x.m).toNat = a at *
  generalize y.m >>> (ctzll y.m).toNat = o at *
  have s1 : BitVec.slt 10#32 k = decide (10 < k.toInt) := by
    rw [BitVec.slt_eq_decide, show (10#32).toInt = 10 by decide]
  have s2 : BitVec.slt k (-10#32) = decide (k.toInt < -10) := by
    rw [BitVec.slt_eq_decide, show (-10#32).toInt = -10 by decide]
  have s3 : BitVec.slt 0#32 k = decide (0 < k.toInt) := by
    rw [BitVec.slt_eq_decide, show (0#32).toInt = 0 by decide]
  rw [s1, s2, s3]
  by_cases c1 : 10 < k.toInt ∨ k.toInt < -10
  · rw [show (decide (10 < k.toInt) || decide (k.toInt < -10)) = true by simpa using c1,
      Bool.cond_true]
    constructor
    · exact fun h => absurd rfl h
    · omega
  rw [show (decide (10 < k.toInt) || decide (k.toInt < -10)) = false by simpa using c1,
    Bool.cond_false]
  have hk : 0 ≤ k.toInt → k.toNat = k.toInt.toNat := by
    intro h; have l := k.isLt; have := BitVec.toInt_eq_toNat_cond k; split at this <;> omega
  have hr : (cond (decide (0 < k.toInt)) 0#32 (-k)).toNat = (-k.toInt).toNat := by
    by_cases c : 0 < k.toInt
    · rw [decide_eq_true c, Bool.cond_true]; show 0 = _; omega
    · rw [decide_eq_false c, Bool.cond_false, BitVec.toNat_neg]
      have l := k.isLt; have := BitVec.toInt_eq_toNat_cond k; split at this <;> omega
  have hn : (cond (decide (0 < k.toInt)) (o <<< k.toNat) o).toNat = o.toNat * 2^k.toInt.toNat ∧
      o.toNat * 2^k.toInt.toNat < 2^63 := by
    have p : 2^k.toInt.toNat ≤ 2^10 := Nat.pow_le_pow_right (by decide) (by omega)
    have q : o.toNat * 2^k.toInt.toNat ≤ (2^53-1) * 2^10 := Nat.mul_le_mul (by omega) p
    refine ⟨?_, by omega⟩
    by_cases c : 0 < k.toInt
    · rw [decide_eq_true c, Bool.cond_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hk (by omega)]
      omega
    · rw [decide_eq_false c, Bool.cond_false, show k.toInt.toNat = 0 by omega, Nat.pow_zero,
        Nat.mul_one]
  obtain ⟨hn, n1⟩ := hn
  have hs : BitVec.slt 5#32 (cond (decide (0 < k.toInt)) 0#32 (-k)) =
      decide (5 < (-k.toInt).toNat) := by
    rw [BitVec.slt_eq_decide, show (5#32).toInt = 5 by decide,
      BitVec.toInt_eq_toNat_of_lt (by omega), hr]
    congr 1
    exact propext (by omega)
  rw [hs, hr]
  have r10 : (-k.toInt).toNat ≤ 10 := by omega
  have n0 : 0 < o.toNat * 2^k.toInt.toNat := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  rw [← hn] at n1 n0 ⊢
  clear hn hs hr hk s1 s2 s3
  generalize cond (decide (0 < k.toInt)) (o <<< k.toNat) o = n at *
  generalize (-k.toInt).toNat = r at *
  unfold Tie
  have kk : -10 ≤ k.toInt ∧ k.toInt ≤ 10 := by omega
  have s5 : BitVec.ult 1075#64 n = decide (1075 < n.toNat) := by
    rw [BitVec.ult_eq_decide]; rfl
  rw [s5]
  by_cases c5 : 1075 < n.toNat
  · rw [decide_eq_true c5, Bool.cond_true]
    exact ⟨fun h => absurd rfl h, fun h => absurd h.2.2.1 (Nat.not_le.mpr c5)⟩
  rw [decide_eq_false c5, Bool.cond_false]
  have n2 : n.toNat ≤ 1075 := Nat.not_lt.mp c5
  have hp : (1#64 <<< r).toNat = 2^r := by
    have : 2^r ≤ 2^10 := Nat.pow_le_pow_right (by decide) r10
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 by rfl]
    omega
  have p10 : 2^r ≤ 2^10 := Nat.pow_le_pow_right (by decide) r10
  have hi : (1#64 <<< r).toInt = 2^r := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), hp]; push_cast; rfl
  have left : (BitVec.signExtend 64 b * n).toInt = b.toInt * n.toNat := by
    have e : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
    have f : (BitVec.signExtend 64 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by decide)
    rw [mul_int, e, f] <;> omega
  have right : (BitVec.signExtend 64 z.e * 1#64 <<< r).toInt = z.e.toInt * 2^r := by
    have f : (BitVec.signExtend 64 z.e).toInt = z.e.toInt :=
      BitVec.toInt_signExtend_of_le (by decide)
    have g : (1#64 <<< r).toInt = (2^r : Nat) := by rw [hi]; push_cast; rfl
    rw [mul_int, hi, f] <;> omega
  have nl : (-(BitVec.signExtend 64 b * n)).toInt = -(b.toInt * n.toNat) := by
    have a : b.toInt * n.toNat ≤ 1023 * n.toNat := Int.mul_le_mul_of_nonneg_right b2 (by omega)
    have c : -1074 * n.toNat ≤ b.toInt * n.toNat := Int.mul_le_mul_of_nonneg_right b1 (by omega)
    rw [BitVec.toInt_neg, left, bmod_small] <;> omega
  have eq : cond (minus != 0#32) (-(BitVec.signExtend 64 b * n)) (BitVec.signExtend 64 b * n) =
      BitVec.signExtend 64 z.e * 1#64 <<< r ↔ (if (minus != 0#32) = true then
        -(b.toInt * n.toNat) else b.toInt * n.toNat) = z.e.toInt * 2^r := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg BitVec.toInt h
      rw [right] at this
      rw [← this]
      cases (minus != 0#32)
      · exact left.symm
      · exact nl.symm
    · apply BitVec.eq_of_toInt_eq
      rw [right, ← h]
      cases (minus != 0#32)
      · exact left
      · exact nl
  by_cases c2 : (if (minus != 0#32) = true then -(b.toInt * n.toNat) else b.toInt * n.toNat) =
      z.e.toInt * 2^r
  case neg =>
    rw [bne_iff_ne.mpr (fun h => c2 (eq.mp h)), Bool.cond_true]
    exact ⟨fun h => absurd rfl h, fun h => absurd h.2.2.2.1 c2⟩
  rw [bne_eq_false_iff_eq.mpr (eq.mpr c2), Bool.cond_false]
  have bits (p : Bool) : bit p ≠ 0#32 ↔ p = true := by cases p <;> decide
  by_cases c3 : a = 1#64
  · rw [c3, beq_self_eq_true, Bool.cond_true, bits, beq_iff_eq]
    have o1 : (1#64).toNat = 1 := rfl
    constructor
    · intro h; exact ⟨kk.1, kk.2, n2, c2, .inl ⟨rfl, by rw [h]; rfl⟩⟩
    · rintro ⟨-, -, -, -, h | h⟩
      · exact BitVec.eq_of_toNat_eq h.2
      · exact absurd rfl h.1
  have c3' : a.toNat ≠ 1 := fun e => c3 (BitVec.eq_of_toNat_eq e)
  rw [beq_false_of_ne c3, Bool.cond_false]
  have s4 : BitVec.ult 34#64 n = decide (34 < n.toNat) := by
    rw [BitVec.ult_eq_decide]; rfl
  rw [s4]
  by_cases c4 : minus ≠ 0#32 ∨ 34 < n.toNat ∨ 5 < r
  · rw [show (minus != 0#32 || decide (34 < n.toNat) || decide (5 < r)) = true by
      simpa [or_assoc] using c4, Bool.cond_true]
    refine ⟨fun h => absurd rfl h, ?_⟩
    rintro ⟨-, -, -, -, h | ⟨-, h1, h2, h3, -⟩⟩
    · exact absurd h.1 c3'
    · have m0 : minus = 0#32 := by simpa using h1
      rcases c4 with c | c | c
      · exact absurd m0 c
      · omega
      · omega
  rw [show (minus != 0#32 || decide (34 < n.toNat) || decide (5 < r)) = false by
    simpa [and_assoc] using c4, Bool.cond_false]
  have m0 : minus = 0#32 := Classical.byContradiction fun h => c4 (.inl h)
  have p5 : 2^r ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨l1, g1⟩ := pow_loop (c := a) (s := 53) (n := n.toNat) (size := 32) (by decide) ax
    (by omega)
  obtain ⟨l2, g2⟩ := pow_loop (c := z.m) (s := 54) (n := 2^r) (size := 32) (by decide) z1 (by omega)
  rw [bits, beq_iff_eq, hp]
  refine (rest_loop l1 l2).trans ?_
  rw [g1, g2]
  constructor
  · exact fun h => ⟨kk.1, kk.2, n2, c2, .inr ⟨c3', by rw [m0]; rfl, by omega, by omega, h⟩⟩
  · rintro ⟨-, -, -, -, h | h⟩
    · exact absurd h.1 c3'
    · exact h.2.2.2.2

end AsIf.Math64.PowNear
