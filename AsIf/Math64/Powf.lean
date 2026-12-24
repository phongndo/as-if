import AsIf.Math64.Fmodf
import AsIf.Math64.Hypotf
import AsIf.Math64.PowfNear
import AsIf.Math64.Source.Powf

/-!
The words in `powf`, `kernels/math64/powf.h`: the parity of `y`, the branches for special values,
and what is left for all other pairs.
-/

namespace AsIf.Math64.Powf
open AsIf.Grid AsIf.EFT.Lane AsIf.Math64.Fmodf

/-- The code of `|y|` has the parity of `y`: 0 if `y` is not an integer, 1 if it is odd, 2 if it is
even. `value` counts units of `2^-149`. -/
theorem parity_spec {u : W} (h0 : 0 < u.toNat) (h : u.toNat < 0x7f800000) :
    (asif_m64_parity32 u = 0#32 ∧ value F.n u.toNat % 2^149 ≠ 0) ∨
    (asif_m64_parity32 u = 1#32 ∧ value F.n u.toNat % 2^149 = 0 ∧
      value F.n u.toNat / 2^149 % 2 = 1) ∨
    (asif_m64_parity32 u = 2#32 ∧ value F.n u.toNat % 2^149 = 0 ∧
      value F.n u.toNat / 2^149 % 2 = 0) := by
  have hb : (u >>> 23).toNat = u.toNat / 2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold asif_m64_parity32
  dsimp only
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, hb, show (127#32).toNat = 127 by rfl,
    show (150#32).toNat = 150 by rfl]
  by_cases c1 : u.toNat / 2^23 < 127
  · rw [decide_eq_true c1, Bool.cond_true]
    have a := value_strict h0
    have b := value_strict (show u.toNat < 127 * 2^23 by omega)
    rw [show value F.n (127 * 2^23) = 2^149 by decide +kernel] at b
    rw [Nat.mod_eq_of_lt b]
    exact .inl ⟨rfl, by omega⟩
  rw [decide_eq_false c1, Bool.cond_false]
  have v := value_fields (c := u.toNat) (by omega)
  have mf := Nat.mod_lt u.toNat (show 0 < 2^23 by decide)
  by_cases c2 : 150 < u.toNat / 2^23
  · rw [decide_eq_true c2, Bool.cond_true]
    have e : value F.n u.toNat =
        2^149 * (2 * ((2^23 + u.toNat % 2^23) * 2^(u.toNat/2^23 - 151))) := by
      rw [v, show u.toNat/2^23 - 1 = 149 + (1 + (u.toNat/2^23 - 151)) by omega, Nat.pow_add 2 149,
        Nat.pow_add 2 1]
      simp only [Nat.mul_left_comm]
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 149), Nat.mul_mod_right]
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  rw [decide_eq_false c2, Bool.cond_false]
  have hs : (150#32 - (u >>> 23)).toNat = 150 - u.toNat / 2^23 := by
    rw [BitVec.toNat_sub, hb, show (150#32).toNat = 150 by rfl]; omega
  have hm : ((u &&& 0x7fffff#32) ||| 0x800000#32).toNat = 2^23 + u.toNat % 2^23 := by
    have := Nat.two_pow_add_eq_or_of_lt mf 1
    rw [Nat.mul_one] at this
    rw [BitVec.toNat_or, and_fraction, Nat.or_comm, show (0x800000#32).toNat = 2^23 by rfl, ← this]
  rw [hs]
  have split : (2:Nat)^149 = 2^(150 - u.toNat/2^23) * 2^(u.toNat/2^23 - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have s24 : 150 - u.toNat/2^23 < 24 := by omega
  rw [← hm] at v
  have p0 := Nat.two_pow_pos (u.toNat/2^23 - 1)
  rw [v, split, Nat.mul_mod_mul_right, Nat.mul_div_mul_right _ _ p0]
  generalize (u &&& 0x7fffff#32) ||| 0x800000#32 = m at *
  generalize 150 - u.toNat/2^23 = s at *
  have p1 := Nat.two_pow_pos s
  have p2 : 2^s ≤ 2^23 := Nat.pow_le_pow_right (by decide) (by omega)
  have low : (m &&& ((1#32 <<< s) - 1#32)).toNat = m.toNat % 2^s := by
    have : ((1#32 <<< s) - 1#32).toNat = 2^s - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#32).toNat = 1 by rfl]
      omega
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  by_cases c3 : m.toNat % 2^s = 0
  case neg =>
    have : m &&& ((1#32 <<< s) - 1#32) ≠ 0#32 := fun e => c3 (by rw [← low, e]; rfl)
    rw [bne_iff_ne.mpr this, Bool.cond_true]
    exact .inl ⟨rfl, fun e => c3 ((Nat.mul_eq_zero.mp e).resolve_right (by omega))⟩
  have z : m &&& ((1#32 <<< s) - 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [low, c3]; rfl)
  have bit : ((m >>> s) &&& 1#32).toNat = m.toNat / 2^s % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [z, bne_self_eq_false, Bool.cond_false, c3, Nat.zero_mul]
  rcases Nat.mod_two_eq_zero_or_one (m.toNat / 2^s) with o | o <;> rw [o] at bit ⊢
  · rw [BitVec.eq_of_toNat_eq (y := 0#32) bit]
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · rw [BitVec.eq_of_toNat_eq (y := 1#32) bit]
    exact .inr (.inl ⟨rfl, rfl, rfl⟩)

/-! The number `|x|` in binary64. -/

/-- A code of binary64 is `f2d` of a word if it has the same value. -/
theorem f2d_of_value {u : W} {w : W64} (h : u.toNat < 0x7f800000) (hw : w.toNat < Widen.D.inf)
    (v : value Widen.D.n w.toNat = value F.n u.toNat * 2^925) : f2d u = w := by
  have small : u.toNat % F.sign = u.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  have pos : ¬ F.sign ≤ u.toNat := Nat.not_le.mpr (Nat.lt_trans h (by decide))
  have fin : finite u := by
    unfold finite
    rw [small]
    exact h
  have e : val u = value F.n u.toNat := by
    unfold val EFT.signedVal
    dsimp only
    rw [ite_eq_right pos, small]
  have n : Fused.negative ((value F.n u.toNat : Int) * ((2^925 : Nat) : Int)) false = false := by
    rw [Widen.negative_scale _ (Nat.two_pow_pos 925)]
    unfold Fused.negative
    simp
  apply BitVec.eq_of_toNat_eq
  rw [Widen.f2d_store fin, decide_eq_false pos, e, Float64.stored, n, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast, ← v, ← Nat.one_mul (value Widen.D.n w.toNat),
    round_exact Widen.D (by decide) (Nat.le_of_lt hw)]
  rfl

set_option exponentiation.threshold 1000 in
/-- **`asif_m64_widen32` is the conversion to binary64** for every positive finite number. -/
theorem widen32_eq {u : W} (h0 : 0 < u.toNat) (h : u.toNat < 0x7f800000) :
    asif_m64_widen32 u = f2d u := by
  have hv : (BitVec.setWidth 64 u).toNat = u.toNat := by rw [BitVec.toNat_setWidth]; omega
  have inf : Widen.D.inf = 0x7ff0000000000000 := rfl
  have split (r a b : Nat) : r * 2^(a+b) = r * 2^a * 2^b := by rw [Nat.pow_add, Nat.mul_assoc]
  unfold asif_m64_widen32
  dsimp only
  rw [BitVec.ule, hv, show (0x800000#64).toNat = 2^23 from rfl]
  generalize BitVec.setWidth 64 u = v at *
  symm
  by_cases c : 2^23 ≤ u.toNat
  · rw [decide_eq_true c, Bool.cond_true]
    have w : (v <<< 29 + 0x3800000000000000#64).toNat =
        (u.toNat/2^23 + 896) * 2^52 + u.toNat % 2^23 * 2^29 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hv,
        show (0x3800000000000000#64).toNat = 896 * 2^52 from rfl]
      omega
    refine f2d_of_value h (by rw [w, inf]; omega) ?_
    unfold value spacing
    rw [w, show Widen.D.n = 2^52 from rfl, show F.n = 2^23 from rfl,
      show ((u.toNat/2^23 + 896) * 2^52 + u.toNat % 2^23 * 2^29) / 2^52 = u.toNat/2^23 + 896 by omega,
      show ((u.toNat/2^23 + 896) * 2^52 + u.toNat % 2^23 * 2^29) % 2^52 = u.toNat % 2^23 * 2^29 by
        omega,
      ite_eq_right (by omega), ite_eq_right (by omega),
      split _ 29 896,
      show u.toNat/2^23 + 896 - 1 = u.toNat/2^23 - 1 + 896 by omega, Nat.pow_add 2 _ 896,
      show 2^52 + u.toNat % 2^23 * 2^29 = (2^23 + u.toNat % 2^23) * 2^29 by omega]
    generalize 2^896 = k
    ac_rfl
  · rw [decide_eq_false c, Bool.cond_false]
    have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
    have l2 := Nat.lt_log2_self (n := u.toNat)
    have l3 : u.toNat.log2 < 23 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr (by omega)
    have z := clzll_eq v
    rw [hv] at z
    generalize u.toNat.log2 = l at l1 l2 l3 z
    have i : (BitVec.signExtend 64 (clzll v)).toNat = 63 - l := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
        rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega), BitVec.toNat_setWidth, z]
      omega
    have hs : (BitVec.signExtend 64 (clzll v) - 11#64).toNat = 52 - l := by
      rw [BitVec.toNat_sub, i]
      change (2^64 - 11 + (63 - l)) % 2^64 = _
      omega
    have he : (936#64 - BitVec.signExtend 64 (clzll v)).toNat = 873 + l := by
      rw [BitVec.toNat_sub, i]
      change (2^64 - (63 - l) + 936) % 2^64 = _
      omega
    have hi : u.toNat * 2^(52-l) < 2^53 := by
      calc u.toNat * 2^(52-l) < 2^(l+1) * 2^(52-l) :=
            Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
        _ = 2^53 := by rw [← Nat.pow_add, show l + 1 + (52 - l) = 53 by omega]
    have lo : 2^52 ≤ u.toNat * 2^(52-l) := by
      calc 2^52 = 2^l * 2^(52-l) := by rw [← Nat.pow_add, show l + (52 - l) = 52 by omega]
        _ ≤ _ := Nat.mul_le_mul_right _ l1
    have m : u.toNat * 2^925 = u.toNat * 2^(52-l) * 2^(873+l) := by
      rw [← split, show 52 - l + (873 + l) = 925 by omega]
    have w : ((936#64 - BitVec.signExtend 64 (clzll v)) <<< 52 +
        v <<< (BitVec.signExtend 64 (clzll v) - 11#64).toNat).toNat =
        (873 + l) * 2^52 + u.toNat * 2^(52-l) := by
      rw [hs, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq, he, hv]
      omega
    refine f2d_of_value h (by rw [w, inf]; omega) ?_
    have s : value F.n u.toNat = u.toNat := by
      unfold value spacing
      rw [show F.n = 2^23 from rfl, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp
    rw [s, m, w]
    generalize u.toNat * 2^(52-l) = k at lo hi
    unfold value spacing
    rw [show Widen.D.n = 2^52 from rfl, show ((873 + l) * 2^52 + k) / 2^52 = 874 + l by omega,
      show ((873 + l) * 2^52 + k) % 2^52 = k - 2^52 by omega, ite_eq_right (by omega),
      show 874 + l - 1 = 873 + l by omega, show 2^52 + (k - 2^52) = k by omega]

/-! The branches. -/

/-- The parity that the program computes. -/
def parity (y : W) : W := asif_m64_parity32 (y &&& 0x7fffffff#32)

/-- The sign of the result, as a word. -/
def signWord (x y : W) : W := cond (parity y == 1#32) (x &&& 0x80000000#32) 0#32

/-- What the program does for a finite `x ≠ 0` with `|x| ≠ 1` and a finite `y ≠ 0`. `a` is `|x|`. -/
def core (fuel : Nat) (sign a y : W) : Option W :=
  let t : W64 := dmul (f2d y) (asif_m64_ln (asif_m64_normalize (asif_m64_widen32 a))).hi
  cond (dlt 0x4056400000000000#64 t) (some (sign ||| 0x7f800000#32)) <|
  cond (dlt t (dneg 0x405a000000000000#64)) (some sign) <|
  let d : W64 := asif_m64_exp_near t
  let c : W := d2f (dmul d 0x3feffffffffff800#64)
  let h : W := d2f (dmul d 0x3ff0000000000400#64)
  cond (c == h) (some (sign ||| c)) <|
  match asif_m64_powf_near fuel c a y with
  | none => none
  | some w => some (sign ||| w)

variable {n : Nat} {x y : W}

theorem low_eq {x : W} {k : Nat} (hk : k < 2^31) :
    (x &&& 0x7fffffff#32) = BitVec.ofNat 32 k ↔ x.toNat % 2^31 = k := by
  rw [← Fmodf.and_low]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat]; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega

theorem low_ult {x : W} {k : Nat} (hk : k < 2^31) :
    BitVec.ult (BitVec.ofNat 32 k) (x &&& 0x7fffffff#32) = decide (k < x.toNat % 2^31) := by
  rw [BitVec.ult_eq_decide, Fmodf.and_low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `x^0 = 1`, also for a NaN. -/
theorem zero_right (h : y.toNat % 2^31 = 0) : as_if_powf_cr n x y = some 0x3f800000#32 := by
  unfold as_if_powf_cr
  dsimp only
  rw [(low_eq (k := 0) (by decide)).mpr h, beq_self_eq_true, Bool.true_or, Bool.cond_true]

/-- `1^y = 1`, also for a NaN. -/
theorem one_left : as_if_powf_cr n 0x3f800000#32 y = some 0x3f800000#32 := by
  unfold as_if_powf_cr
  dsimp only
  rw [beq_self_eq_true, Bool.or_true, Bool.cond_true]

/-- The program without its first line. -/
theorem past_one (y0 : y.toNat % 2^31 ≠ 0) (x1 : x ≠ 0x3f800000#32) :
    as_if_powf_cr n x y =
      (cond (decide (0x7f800000 < x.toNat % 2^31) || decide (0x7f800000 < y.toNat % 2^31))
        (some (fadd x y)) <|
      cond ((x &&& 0x7fffffff#32) == 0x3f800000#32 && parity y != 0#32)
        (some (signWord x y ||| 0x3f800000#32)) <|
      cond ((x &&& 0x7fffffff#32) == 0#32 || (x &&& 0x7fffffff#32) == 0x7f800000#32 ||
          (y &&& 0x7fffffff#32) == 0x7f800000#32)
        (some (signWord x y ||| cond ((cond (decide (0x3f800000 < x.toNat % 2^31)) 1#32 0#32 ^^^
          (y >>> 31)) != 0#32) 0x7f800000#32 0#32)) <|
      cond (x != (x &&& 0x7fffffff#32) && parity y == 0#32)
        (some (fdiv (fsub x x) (fsub x x))) <|
      core n (signWord x y) (x &&& 0x7fffffff#32) y) := by
  have a : ((y &&& 0x7fffffff#32) == 0#32) = false :=
    beq_false_of_ne (mt (low_eq (k := 0) (by decide)).mp y0)
  rw [← low_ult (k := 0x7f800000) (by decide), ← low_ult (k := 0x7f800000) (by decide),
    ← low_ult (k := 0x3f800000) (by decide)]
  unfold as_if_powf_cr
  dsimp only
  rw [a, beq_false_of_ne x1, Bool.or_false, Bool.cond_false]
  rfl

/-- A NaN. -/
theorem nan (y0 : y.toNat % 2^31 ≠ 0) (x1 : x ≠ 0x3f800000#32)
    (h : 0x7f800000 < x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31) :
    as_if_powf_cr n x y = some 0x7fc00000#32 := by
  rw [past_one y0 x1, show (decide (0x7f800000 < x.toNat % 2^31) ||
    decide (0x7f800000 < y.toNat % 2^31)) = true by simpa using h, Bool.cond_true,
    Hypotf.add_nan32 h]

/-- `(-1)^y` for an integer or an infinity `y`. -/
theorem minus_one (y0 : y.toNat % 2^31 ≠ 0) (y1 : y.toNat % 2^31 ≤ 0x7f800000)
    (x1 : x ≠ 0x3f800000#32) (hx : x.toNat % 2^31 = 0x3f800000) (hp : parity y ≠ 0#32) :
    as_if_powf_cr n x y = some (signWord x y ||| 0x3f800000#32) := by
  rw [past_one y0 x1, (low_eq (k := 0x3f800000) (by decide)).mpr hx, hx,
    decide_eq_false (Nat.not_lt.mpr y1), beq_self_eq_true, bne_iff_ne.mpr hp]
  rfl

/-- The top bit. -/
theorem top_bit (y : W) : y >>> 31 = cond (decide (2^31 ≤ y.toNat)) 1#32 0#32 := by
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases c : 2^31 ≤ y.toNat
  · rw [decide_eq_true c, Bool.cond_true, show (1#32).toNat = 1 by rfl]; omega
  · rw [decide_eq_false c, Bool.cond_false, show (0#32).toNat = 0 by rfl]; omega

/-- The sign bit of a word. -/
theorem and_high (x : W) :
    x &&& 0x80000000#32 = cond (decide (2^31 ≤ x.toNat)) 0x80000000#32 0#32 := by
  have h := or_sign x (w := 0) (by decide)
  rw [show BitVec.ofNat 32 0 = 0#32 by rfl, BitVec.zero_or] at h
  rw [h]
  change BitVec.ofNat 32 (Format.pack Format.binary32 (decide (2^31 ≤ x.toNat)) 0) = _
  cases decide (2^31 ≤ x.toNat) <;> rfl

/-- The sign bit in front of a magnitude. -/
theorem or_high {r : W} (h : r.toNat < 2^31) : (0x80000000#32 ||| r).toNat = 2^31 + r.toNat := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  rw [BitVec.toNat_or, show (0x80000000#32).toNat = 2^31 by rfl, ← this]

/-- A zero or an infinity as `x`, or an infinity as `y`. -/
theorem zero_or_inf (y0 : y.toNat % 2^31 ≠ 0) (x1 : x ≠ 0x3f800000#32)
    (hx : x.toNat % 2^31 ≤ 0x7f800000) (hy : y.toNat % 2^31 ≤ 0x7f800000)
    (no : x.toNat % 2^31 ≠ 0x3f800000 ∨ parity y = 0#32)
    (h : x.toNat % 2^31 = 0 ∨ x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000) :
    as_if_powf_cr n x y = some (signWord x y |||
      if 0x3f800000 < x.toNat % 2^31 ↔ y.toNat < 2^31 then 0x7f800000#32 else 0#32) := by
  have a : ((x &&& 0x7fffffff#32) == 0x3f800000#32 && parity y != 0#32) = false := by
    rcases no with no | no
    · rw [beq_false_of_ne (mt (low_eq (k := 0x3f800000) (by decide)).mp no), Bool.false_and]
    · rw [no, bne_self_eq_false, Bool.and_false]
  have b : ((x &&& 0x7fffffff#32) == 0#32 || (x &&& 0x7fffffff#32) == 0x7f800000#32 ||
      (y &&& 0x7fffffff#32) == 0x7f800000#32) = true := by
    rcases h with h | h | h
    · rw [(low_eq (k := 0) (by decide)).mpr h]; rfl
    · rw [(low_eq (k := 0x7f800000) (by decide)).mpr h]; simp
    · rw [(low_eq (k := 0x7f800000) (by decide)).mpr h]; simp
  rw [past_one y0 x1, decide_eq_false (Nat.not_lt.mpr hx), decide_eq_false (Nat.not_lt.mpr hy), a,
    b, top_bit]
  by_cases c : 0x3f800000 < x.toNat % 2^31 <;> by_cases d : y.toNat < 2^31
  · rw [ite_eq_left (iff_of_true c d), decide_eq_true c, decide_eq_false (Nat.not_le.mpr d)]; rfl
  · rw [ite_eq_right (fun e => d (e.mp c)), decide_eq_true c, decide_eq_true (Nat.not_lt.mp d)]; rfl
  · rw [ite_eq_right (fun e => c (e.mpr d)), decide_eq_false c, decide_eq_false (Nat.not_le.mpr d)]
    rfl
  · rw [ite_eq_left (iff_of_false c d), decide_eq_false c, decide_eq_true (Nat.not_lt.mp d)]; rfl

/-- A finite `x < 0`, and `y` not an integer. -/
theorem no_power (y0 : y.toNat % 2^31 ≠ 0) (x0 : x.toNat % 2^31 ≠ 0)
    (hx : x.toNat % 2^31 < 0x7f800000) (hy : y.toNat % 2^31 < 0x7f800000) (s : 2^31 ≤ x.toNat)
    (hp : parity y = 0#32) : as_if_powf_cr n x y = some 0x7fc00000#32 := by
  have x1 : x ≠ 0x3f800000#32 := by
    intro e; rw [e] at s; exact absurd s (by decide)
  have b : ((x &&& 0x7fffffff#32) == 0#32 || (x &&& 0x7fffffff#32) == 0x7f800000#32 ||
      (y &&& 0x7fffffff#32) == 0x7f800000#32) = false := by
    rw [beq_false_of_ne (mt (low_eq (k := 0) (by decide)).mp x0),
      beq_false_of_ne (mt (low_eq (k := 0x7f800000) (by decide)).mp (by omega)),
      beq_false_of_ne (mt (low_eq (k := 0x7f800000) (by decide)).mp (by omega))]
    rfl
  have ne : x ≠ x &&& 0x7fffffff#32 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [Fmodf.and_low] at this
    omega
  have z : fsub x x = 0#32 := sub_self hx
  rw [past_one y0 x1, decide_eq_false (by omega), decide_eq_false (by omega), hp, b,
    bne_self_eq_false, Bool.and_false, bne_iff_ne.mpr ne, z, div_self (.inl (by decide))]
  rfl

/-- All other pairs. -/
theorem main_path (y0 : y.toNat % 2^31 ≠ 0) (x0 : x.toNat % 2^31 ≠ 0)
    (hx : x.toNat % 2^31 < 0x7f800000) (hy : y.toNat % 2^31 < 0x7f800000)
    (ne : x.toNat % 2^31 ≠ 0x3f800000) (h : x.toNat < 2^31 ∨ parity y ≠ 0#32) :
    as_if_powf_cr n x y = core n (signWord x y) (x &&& 0x7fffffff#32) y := by
  have x1 : x ≠ 0x3f800000#32 := by
    intro e; rw [e] at ne; exact ne (by decide)
  have b : ((x &&& 0x7fffffff#32) == 0#32 || (x &&& 0x7fffffff#32) == 0x7f800000#32 ||
      (y &&& 0x7fffffff#32) == 0x7f800000#32) = false := by
    rw [beq_false_of_ne (mt (low_eq (k := 0) (by decide)).mp x0),
      beq_false_of_ne (mt (low_eq (k := 0x7f800000) (by decide)).mp (by omega)),
      beq_false_of_ne (mt (low_eq (k := 0x7f800000) (by decide)).mp (by omega))]
    rfl
  have c : (x != (x &&& 0x7fffffff#32) && parity y == 0#32) = false := by
    rcases h with h | h
    · have : x &&& 0x7fffffff#32 = x := by
        apply BitVec.eq_of_toNat_eq; rw [Fmodf.and_low]; omega
      rw [this, bne_self_eq_false, Bool.false_and]
    · rw [beq_false_of_ne h, Bool.and_false]
  rw [past_one y0 x1, decide_eq_false (by omega), decide_eq_false (by omega), b, c,
    beq_false_of_ne (mt (low_eq (k := 0x3f800000) (by decide)).mp ne)]
  rfl

end AsIf.Math64.Powf
