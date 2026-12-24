import AsIf.Math64.Wide
import AsIfReal.Math64.Atan2Tiny
import AsIfReal.Math64.TrigSide

/-!
**The slow path of `atan2f`**: `slow_spec`. The arguments of the exact comparison are the two
numbers of 24 bits over one power of two, and the midpoint after a code of binary32.
-/

namespace AsIfReal.Math64.Atan2
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real TrigSide

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The midpoint after a normal code. -/
theorem cut_normal {E m : ℕ} (h0 : 1 ≤ E) (h1 : E ≤ 151) (hm : m < 2^23) :
    cut .binary32 (E*2^23 + m) = ((2*(m + 2^23) + 1 : ℕ) : ℝ)/2^(151 - E) := by
  obtain ⟨j, rfl⟩ : ∃ j, E = j + 1 := ⟨E - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, t + j = 150 := ⟨150 - j, by omega⟩
  have n0 := Format.binary32.nt
  have s : value Format.binary32.n ((j+1)*2^23 + m) + value Format.binary32.n ((j+1)*2^23 + m + 1) =
      (2*(m + 2^23) + 1)*2^j := by
    have d : ((j+1)*2^23 + m)/2^23 = j+1 := by omega
    rw [step n0, show value Format.binary32.n ((j+1)*2^23 + m) = _ from value_normal n0 h0 hm,
      spacing, show Format.binary32.n = 2^23 from rfl, d, Nat.add_sub_cancel]
    ring
  unfold cut
  rw [s, show Format.binary32.q + 1 = t + j from ht.symm, show 151 - (j+1) = t by omega, pow_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ (by positivity)]

/-! The words of the C code. -/

theorem or_high {w k : ℕ} {a b : BitVec w} (hb : b.toNat = 2^k) (ha : a.toNat < 2^k) :
    (a ||| b).toNat = a.toNat + 2^k := by
  have := Nat.two_pow_add_eq_or_of_lt ha 1
  rw [Nat.mul_one] at this
  rw [BitVec.toNat_or, hb, Nat.or_comm, ← this, Nat.add_comm]

theorem bit_word (l : Bool) : (bit l != 0#32) = l := by cases l <;> rfl

def significand (w : W64) : W64 := ((w &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29
def exponent (w : W64) : W := BitVec.setWidth 32 (w >>> 52)
def top (b a : W64) : W := cond (BitVec.ult (exponent b) (exponent a)) (exponent a) (exponent b)
def middle (c : W) : W64 :=
  2#64 * BitVec.setWidth 64 ((c &&& 0x7fffff#32) ||| 0x800000#32) + 1#64
def places (c : W) : W := 151#32 - (c >>> 23)

theorem slow_eq (fuel : ℕ) (b a : W64) (left : W) {c : W} (hc : c.toNat ≤ 0x40490fda) :
    asif_m64_atan2_slow fuel b a left c =
    (asif_m64_atan2_above fuel (significand b) (top b a - exponent b) (significand a)
      (top b a - exponent a) left (middle c) (places c)).map (c + ·) := by
  have low : BitVec.ule 0x40490fdb#32 c = false :=
    decide_eq_false (by rw [show (0x40490fdb#32).toNat = 0x40490fdb from rfl]; omega)
  unfold asif_m64_atan2_slow
  rw [low, Bool.cond_false]
  change (match asif_m64_atan2_above fuel (significand b) (top b a - exponent b) (significand a)
    (top b a - exponent a) left (middle c) (places c) with
    | none => none
    | some above => some (c + above)) = _
  cases asif_m64_atan2_above fuel (significand b) (top b a - exponent b) (significand a)
    (top b a - exponent a) left (middle c) (places c) <;> rfl

theorem fields {w : W64} {N E : ℕ} (h : Float24 w N E) :
    (significand w).toNat = N ∧ (exponent w).toNat = E ∧ E ≤ 1150 := by
  have lo : 2^23 ≤ N := by exact_mod_cast h.bits.lo
  have hi : N < 2^24 := by exact_mod_cast h.bits.hi
  have c := h.code
  have e1 : E ≤ 1150 := by have := h.bits.high; omega
  have f : (w &&& 0xfffffffffffff#64).toNat = (N - 2^23)*2^29 := by rw [frac_eq, c]; omega
  refine ⟨?_, ?_, e1⟩
  · rw [significand, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      or_high (k := 52) rfl (by rw [f]; omega), f]
    omega
  · rw [exponent, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, c]
    omega

theorem middle_cut {c : W} (lo : 2^23 ≤ c.toNat) (hi : c.toNat < 151*2^23) :
    ((middle c).toNat : ℝ)/2^(places c).toNat = cut .binary32 c.toNat := by
  have f : (c &&& 0x7fffff#32).toNat = c.toNat % 2^23 := and_low c (k := 23) rfl
  have g := or_high (a := c &&& 0x7fffff#32) (b := 0x800000#32) (k := 23) rfl (by rw [f]; omega)
  rw [f] at g
  have m : (middle c).toNat = 2*(c.toNat % 2^23 + 2^23) + 1 := by
    rw [middle, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, g,
      show (2#64).toNat = 2 from rfl, show (1#64).toNat = 1 from rfl]
    omega
  have k : (places c).toNat = 151 - c.toNat/2^23 := by
    rw [places, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (151#32).toNat = 151 from rfl]
    omega
  have h := cut_normal (E := c.toNat/2^23) (m := c.toNat % 2^23) (by omega) (by omega) (by omega)
  rw [Nat.div_add_mod'] at h
  rw [m, k, h]

/-! The angle. -/

theorem angleOf_scale (l : Bool) {s b a : ℝ} (hs : s ≠ 0) :
    angleOf l (s*b) (s*a) = angleOf l b a := by
  unfold angleOf
  rw [mul_div_mul_left _ _ hs]

/-- The angle of a rational point is not a midpoint. -/
theorem angleOf_ne (l : Bool) {b a : ℚ} (hb : b ≠ 0) (ha : a ≠ 0) (n k : ℤ) :
    angleOf l (b:ℝ) (a:ℝ) ≠ n*2^k := by
  cases l
  · exact arctan_div_ne_dyadic n k hb ha
  · exact pi_sub_arctan_div_ne_dyadic n k

theorem over_common {N E T : ℕ} (h : E ≤ T) :
    (N:ℝ)/2^(T - E) = 2^((1046:ℤ) - T)*(N*2^((E:ℤ) - 1046)) := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  rw [mul_left_comm, ← zpow_add₀ two, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  congr 2
  omega

theorem cut_pi : cut .binary32 0x40490fda < π ∧ π < point .binary32 0x40490fdb := by
  have c := cut_normal (E := 128) (m := 0x490fda) (by norm_num) (by norm_num) (by norm_num)
  have v := value_normal (n := Format.binary32.n) (e := 128) (m := 0x490fdb) Format.binary32.nt
    (by norm_num) (by decide)
  rw [show 128*2^23 + 0x490fda = 0x40490fda from rfl] at c
  rw [show 128*Format.binary32.n + 0x490fdb = 0x40490fdb from rfl,
    show Format.binary32.n = 2^23 from rfl] at v
  unfold point
  rw [c, show Format.binary32.n = 2^23 from rfl, v, show Format.binary32.q = 22 + 127 from rfl]
  constructor
  · refine lt_of_le_of_lt ?_ pi_gt_d20
    norm_num
  · refine lt_of_lt_of_le pi_lt_d20 ?_
    norm_num

/-- **The slow path** gives the rounded angle for every fuel that suffices, and no other result. -/
theorem slow_spec {b a : W64} {N E M F : ℕ} (hb : Float24 b N E) (ha : Float24 a M F) (l : Bool)
    {c : W} (lo : 2^23 ≤ c.toNat) (hi : c.toNat ≤ 0x40490fda)
    (c0 : point .binary32 c.toNat ≤ angleOf l (real64 b) (real64 a))
    (c1 : angleOf l (real64 b) (real64 a) ≤ point .binary32 (c.toNat + 1)) :
    ∃ r : W, Nearest32 (angleOf l (real64 b) (real64 a)) r ∧
      (∀ fuel s, asif_m64_atan2_slow fuel b a (bit l) c = some s → s = r) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_atan2_slow fuel b a (bit l) c = some r := by
  obtain ⟨nb, xb, Eb⟩ := fields hb
  obtain ⟨na, xa, Ea⟩ := fields ha
  have N0 : 2^23 ≤ N := by exact_mod_cast hb.bits.lo
  have N1 : N < 2^24 := by exact_mod_cast hb.bits.hi
  have M0 : 2^23 ≤ M := by exact_mod_cast ha.bits.lo
  have M1 : M < 2^24 := by exact_mod_cast ha.bits.hi
  obtain ⟨T, hT⟩ : ∃ T, T = max E F := ⟨_, rfl⟩
  have t : (top b a).toNat = T := by
    rw [top, BitVec.ult, xb, xa]
    by_cases h : E < F
    · rw [decide_eq_true h, Bool.cond_true, xa]; omega
    · rw [decide_eq_false h, Bool.cond_false, xb]; omega
  have kb : (top b a - exponent b).toNat = T - E := by rw [BitVec.toNat_sub, t, xb]; omega
  have ka : (top b a - exponent a).toNat = T - F := by rw [BitVec.toNat_sub, t, xa]; omega
  have same : angleOf l ((significand b).toNat/2^(top b a - exponent b).toNat)
      ((significand a).toNat/2^(top b a - exponent a).toNat) =
        angleOf l (real64 b) (real64 a) := by
    rw [nb, na, kb, ka, over_common (by omega), over_common (by omega),
      angleOf_scale l (by positivity), hb.bits.val, ha.bits.val]
    push_cast
    rfl
  have mc := middle_cut lo (by omega)
  have hy : ((middle c).toNat:ℝ)/2^(places c).toNat < π := by
    rw [mc]; exact (cut_le hi).trans_lt cut_pi.1
  have ne : cut .binary32 c.toNat ≠ angleOf l (real64 b) (real64 a) := by
    have := angleOf_ne l (b := (N:ℚ)/2^(T - E)) (a := (M:ℚ)/2^(T - F))
      (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by positivity))
      (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by positivity))
      ((middle c).toNat:ℤ) (-((places c).toNat:ℤ))
    rw [Int.cast_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv, mc] at this
    rw [nb, na, kb, ka] at same
    push_cast at this
    rw [same] at this
    exact this.symm
  have correct {fuel s} := atan2_above_correct (fuel := fuel) (b := significand b)
    (kb := top b a - exponent b) (a := significand a) (ka := top b a - exponent a) (left := bit l)
    (ym := middle c) (yk := places c) (r := s) (by omega) (by omega) (by omega) (by omega) hy
  obtain ⟨enough, ends⟩ := atan2_above_ends (significand b) (top b a - exponent b) (significand a)
    (top b a - exponent a) (bit l) (middle c) (places c) (by omega) (by omega) (by omega) (by omega)
    hy
  rw [bit_word, same, mc] at ends
  simp only [bit_word, same, mc] at correct
  refine ⟨c + if cut .binary32 c.toNat < angleOf l (real64 b) (real64 a) then 1#32 else 0#32, ?_,
    fun fuel s h => ?_, enough, fun fuel h => ?_⟩
  · have sides := nearest_of_side (f := .binary32) (lt_of_le_of_lt hi (by decide)) c0 c1
    rcases lt_or_gt_of_ne ne with lt | gt
    · have e : (c + 1#32).toNat = c.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
      rw [ite_eq_left lt]
      unfold Nearest32
      rw [e]
      exact sides.1 lt
    · rw [ite_eq_right (not_lt.mpr gt.le), BitVec.add_zero]
      exact sides.2.1 gt
  · rw [slow_eq _ _ _ _ hi, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    rw [correct ht]
  · rw [slow_eq _ _ _ _ hi, ends fuel h]
    rfl

end AsIfReal.Math64.Atan2
