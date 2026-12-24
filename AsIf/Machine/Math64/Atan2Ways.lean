import AsIf.Machine.Math64.Atan2f
import AsIf.Machine.Math64.AsinWays

/-!
The arithmetic of `atan2`: the quotient of `atan2_tiny`, the scaled operands of `atan2_angle`, and
the ways through the public function.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64.Atan

/-! ### `atan2_tiny` -/

/-- The two halves of a 128-bit number. -/
theorem halves (q : W128) :
    BitVec.setWidth 64 (q >>> 64) ++ BitVec.setWidth 64 q = q := by
  have l := q.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
    Nat.shiftLeft_eq]
  omega

section
variable {m d : W64} (h : Significands m d)
include h

theorem tiny_top : (m <<< 2 - 1#64 ++ 0xffffffffffffffff#64 : W128) =
    (BitVec.setWidth 128 m) <<< 66 - 1#128 := by
  obtain ⟨h0, h1, -, -⟩ := h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
    BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

omit h in
theorem tiny_divisor : (0#64 ++ d : W128) = BitVec.setWidth 128 d := by
  apply BitVec.eq_of_toNat_eq
  have := d.isLt
  rw [BitVec.toNat_append, BitVec.toNat_setWidth, ← Nat.shiftLeft_add_eq_or_of_lt d.isLt]
  show 0 <<< 64 + d.toNat = _
  rw [Nat.zero_shiftLeft, Nat.mod_eq_of_lt (by omega), Nat.zero_add]

/-- The quotient has more than 64 bits. -/
theorem tiny_high : BitVec.setWidth 64
    (((BitVec.setWidth 128 m <<< 66 - 1#128) / BitVec.setWidth 128 d) >>> 64) ≠ 0#64 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have t : (BitVec.setWidth 128 m <<< 66 - 1#128).toNat = m.toNat * 2^66 - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
    omega
  have e : (BitVec.setWidth 128 d).toNat = d.toNat := by rw [BitVec.toNat_setWidth]; omega
  intro z
  have z := congrArg BitVec.toNat z
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv,
    t, e, Nat.div_div_eq_div_mul] at z
  have low : 1 ≤ (m.toNat * 2^66 - 1) / (d.toNat * 2^64) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by decide))).mpr (by omega)
  have high : (m.toNat * 2^66 - 1) / (d.toNat * 2^64) < 2^64 := by
    refine Nat.div_lt_of_lt_mul ?_
    have : 2^52 * 2^64 ≤ d.toNat * 2^64 := Nat.mul_le_mul_right _ h2
    omega
  rw [Nat.mod_eq_of_lt high] at z
  exact absurd (z.symm ▸ low) (by decide)
end

theorem tiny_scale {k : W} (h0 : -2^30 ≤ k.toInt) (h1 : k.toInt < 2^30) :
    (k - 66#32).toInt + 1149 < 2147483648 := by
  rw [BitVec.toInt_sub, show (66#32).toInt = 66 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- What is left of `atan2_tiny` on both machines. -/
theorem atan2_tiny_goal {m d : W64} {k : W} (h : Significands m d) (h0 : -2^30 ≤ k.toInt)
    (h1 : k.toInt < 2^30) (q : W128)
    (e : q = (m <<< 2 - 1#64 ++ 0xffffffffffffffff#64) / (0#64 ++ d)) :
    (BitVec.setWidth 64 (q >>> 64) ≠ 0#64 ∧ (k - 66#32).toInt + 1149 < 2147483648) ∧
      asif_m64_nearest (BitVec.setWidth 64 (q >>> 64) ++ BitVec.setWidth 64 q) (k - 66#32) =
        asif_m64_atan2_tiny m d k := by
  rw [tiny_top h, tiny_divisor] at e
  refine ⟨⟨by rw [e]; exact tiny_high h, tiny_scale h0 h1⟩, ?_⟩
  rw [halves, e]; rfl

/-! ### `atan2_angle` -/

theorem big_shift (k : W) : BitVec.slt k 61#32 = !BitVec.slt 60#32 k := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true']
  simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not]
  rw [show (61#32).toInt = 61 from rfl, show (60#32).toInt = 60 from rfl]
  omega

/-- The test `k > -62` of AArch64, `cmn k, #62` and the flags. -/
theorem small_shift (k : W) : (!k == 0xffffffc2#32 && BitVec.slt (k + 62#32) 0#32 ==
    BitVec.slt ((k ^^^ k + 62#32) &&& (k + 62#32 ^^^ 62#32)) 0#32) = !BitVec.slt k (-61#32) := by
  have s : BitVec.slt k (-61#32) = decide (2^31 ≤ k.toNat ∧ k.toNat < 0xffffffc3) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [BitVec.slt, decide_eq_true_eq]
    rw [show (-61#32).toInt = -61 from rfl, BitVec.toInt_eq_toNat_cond]
    have := k.isLt
    split <;> omega
  rw [s]
  simp only [BitVec.slt_zero_eq_msb, BitVec.msb_and, BitVec.msb_xor]
  rw [show (62#32).msb = false from rfl, Bool.xor_false, BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  have l := k.isLt
  have a : (k + 62#32).toNat = (k.toNat + 62) % 2^32 := BitVec.toNat_add ..
  have b : (k == 0xffffffc2#32) = decide (k.toNat = 0xffffffc2) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; exact Iff.rfl
  rw [a, b]
  by_cases p : 2^(32-1) ≤ k.toNat <;> by_cases q : 2^(32-1) ≤ (k.toNat + 62) % 2^32 <;>
    by_cases r : k.toNat = 0xffffffc2 <;> by_cases t : k.toNat < 0xffffffc3 <;>
    first
    | (exfalso; omega)
    | simp only [p, q, r, t, decide_true, decide_false, and_true, and_false] <;> rfl

/-- The scaled numerator. -/
def scaled (m : W64) (k : W) : W64 := m + (BitVec.signExtend 64 (k + 1022#32)) <<< 52

section
variable {m d : W64} {k : W} (h : Significands m d) (h0 : BitVec.slt k (-61#32) = false)
  (h1 : BitVec.slt 60#32 k = false)
include h0 h1

theorem shift_range : 961 ≤ (k + 1022#32).toNat ∧ (k + 1022#32).toNat ≤ 1082 := by
  simp only [BitVec.slt, decide_eq_false_iff_not] at h0 h1
  rw [show (-61#32).toInt = -61 from rfl, BitVec.toInt_eq_toNat_cond] at h0
  rw [show (60#32).toInt = 60 from rfl, BitVec.toInt_eq_toNat_cond] at h1
  have := k.isLt
  rw [BitVec.toNat_add, show (1022#32).toNat = 1022 from rfl]
  split at h0 <;> omega

theorem scaled_eq : scaled m k = m + up (k + 1022#32) <<< 52 := by
  have r := shift_range h0 h1
  unfold scaled
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · rfl
  · rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega

include h

theorem scaled_range : 0x3c10000000000000 ≤ (scaled m k).toNat ∧
    (scaled m k).toNat < 0x43d0000000000000 := by
  have r := shift_range h0 h1
  obtain ⟨a, b, -, -⟩ := h
  rw [scaled_eq h0 h1]
  unfold up
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  constructor <;> omega
end

theorem divisor_range {m d : W64} (h : Significands m d) :
    0x3ff0000000000000 ≤ (d + 0x3fe0000000000000#64).toNat ∧
      (d + 0x3fe0000000000000#64).toNat < 0x4000000000000000 := by
  obtain ⟨-, -, a, b⟩ := h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  constructor <;> omega

theorem angle_quotient {v u : W64} (h0 : 0x3c10000000000000 ≤ v.toNat)
    (h1 : v.toNat < 0x43d0000000000000) (h2 : 0x3ff0000000000000 ≤ u.toNat)
    (h3 : u.toNat < 0x4000000000000000) :
    Places.FiniteDD (atanQuotient ⟨v, 0#64⟩ ⟨u, 0#64⟩) := by
  have := In.of_nat h0 (Nat.le_of_lt h1)
  have := In.of_nat h2 (Nat.le_of_lt h3)
  have x := Places.dd_div (p := ⟨v, 0#64⟩) (q := ⟨u, 0#64⟩) (by num64_range)
    (by num64_range) (by num64_range) (by num64_range)
  have y := Places.dd_div (p := ⟨u, 0#64⟩) (q := ⟨v, 0#64⟩) (by num64_range)
    (by num64_range) (by num64_range) (by num64_range)
  unfold atanQuotient
  cases dlt u v
  · exact x.finite rfl
  · exact y.finite rfl

def angleGuess (m d : W64) (k left : W) : Sguess := asif_m64_dd_near
  (asif_m64_atan_core ⟨scaled m k, 0#64⟩ ⟨d + 0x3fe0000000000000#64, 0#64⟩ left) 67#32

theorem angle_folded (m d : W64) (k left : W) (n : Nat) : asif_m64_atan2_angle n m d k left =
    cond (BitVec.slt 60#32 k) (some 0x3ff921fb54442d18#64)
      (cond (BitVec.slt k (-61#32))
        (some (cond (left != 0#32) 0x400921fb54442d18#64 (asif_m64_atan2_tiny m d k)))
        (cond ((angleGuess m d k left).sure != 0#32) (some (angleGuess m d k left).c)
          (asif_m64_atan2_near n m d k left (angleGuess m d k left).c))) := by
  unfold asif_m64_atan2_angle
  rfl

theorem angle_finish (a b : Bool) (t v w : W64) (left : W) (r : Sguess)
    (f : W64 → Nat → Option W64) (n : Nat) :
    cond a (some v) (cond b (some (cond (left != 0#32) w t))
      (cond (r.sure != 0#32) (some r.c) (f r.c n))) =
    cond a (some v) (cond b (some (cond (left == 0#32) t w)) (finish r f id n)) := by
  unfold finish
  rw [bne, bne, Bool.cond_not, Bool.cond_not]
  cases f r.c n <;> rfl

theorem atan2_angle_eq (m d : W64) (k left : W) (n : Nat) : asif_m64_atan2_angle n m d k left =
    cond (BitVec.slt 60#32 k) (some 0x3ff921fb54442d18#64)
      (cond (BitVec.slt k (-61#32))
        (some (cond (left == 0#32) (asif_m64_atan2_tiny m d k) 0x400921fb54442d18#64))
        (finish (angleGuess m d k left) (fun c n => asif_m64_atan2_near n m d k left c) id n)) :=
  (angle_folded ..).trans (angle_finish _ _ _ _ _ _ _
    (fun c n => asif_m64_atan2_near n m d k left c) n)

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atan2_angle_mono (m d : W64) (k left : W) :
    Mono fun n => asif_m64_atan2_angle n m d k left := by
  simp only [Atan.atan2_angle_eq]
  exact .cond (.some _) (.cond (.some _) (Atan.finish_mono (atan2_near_mono m d k left)))

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Atan

section
variable {m d : W64} {k left : W}

theorem angle_big (h : BitVec.slt 60#32 k = true) :
    (limit fun n => asif_m64_atan2_angle n m d k left) = 0x3ff921fb54442d18#64 :=
  limit_some fun n => by rw [atan2_angle_eq, h]; rfl

theorem angle_tiny (h1 : BitVec.slt 60#32 k = false) (h0 : BitVec.slt k (-61#32) = true) :
    (limit fun n => asif_m64_atan2_angle n m d k left) =
      cond (left == 0#32) (asif_m64_atan2_tiny m d k) 0x400921fb54442d18#64 :=
  limit_some fun n => by rw [atan2_angle_eq, h1, h0]; rfl

theorem angle_main (h1 : BitVec.slt 60#32 k = false) (h0 : BitVec.slt k (-61#32) = false)
    (n : Nat) :
    asif_m64_atan2_angle n m d k left =
      finish (angleGuess m d k left) (fun c n => asif_m64_atan2_near n m d k left c) id n := by
  rw [atan2_angle_eq, h1, h0, Bool.cond_false, Bool.cond_false]

theorem angle_last (h1 : BitVec.slt 60#32 k = false) (h0 : BitVec.slt k (-61#32) = false)
    (hp : Ends fun n => asif_m64_atan2_angle n m d k left) :
    if* (angleGuess m d k left).sure == 0#32 then
      (Ends fun n => asif_m64_atan2_near n m d k left (angleGuess m d k left).c) ∧
        (limit fun n => asif_m64_atan2_near n m d k left (angleGuess m d k left).c) =
          limit fun n => asif_m64_atan2_angle n m d k left else
    (angleGuess m d k left).c = limit fun n => asif_m64_atan2_angle n m d k left :=
  finish_goal (g' := fun w => w) (angle_main h1 h0) (Math64.atan2_near_mono m d k left) hp
    fun _ => rfl

theorem angle_core (P : Places) (h : Significands m d) (hl : left.toNat ≤ 1)
    (h1 : BitVec.slt 60#32 k = false) (h0 : BitVec.slt k (-61#32) = false) :
    Places.FiniteDD (atanQuotient ⟨scaled m k, 0#64⟩ ⟨d + 0x3fe0000000000000#64, 0#64⟩) ∧
      Places.FiniteDD (asif_m64_atan_core ⟨scaled m k, 0#64⟩
        ⟨d + 0x3fe0000000000000#64, 0#64⟩ left) := by
  obtain ⟨a, b⟩ := scaled_range h h0 h1
  obtain ⟨c, e⟩ := divisor_range h
  exact ⟨angle_quotient a b c e, (P.atan2 _ _ left a b c e hl).finite rfl⟩

/-- The main way of `atan2_angle`, for both machines. -/
theorem angle_goal (P : Places) (h : Significands m d) (hl : left.toNat ≤ 1)
    (h1 : BitVec.slt 60#32 k = false) (h0 : BitVec.slt k (-61#32) = false)
    (hp : Ends fun n => asif_m64_atan2_angle n m d k left) :
    Places.FiniteDD (atanQuotient ⟨scaled m k, 0#64⟩ ⟨d + 0x3fe0000000000000#64, 0#64⟩) ∧
      (Float64.finite (asif_m64_atan_core ⟨scaled m k, 0#64⟩
          ⟨d + 0x3fe0000000000000#64, 0#64⟩ left).hi ∧
        Float64.finite (asif_m64_atan_core ⟨scaled m k, 0#64⟩
          ⟨d + 0x3fe0000000000000#64, 0#64⟩ left).lo) ∧
      if* (angleGuess m d k left).sure == 0#32 then
        (Ends fun n => asif_m64_atan2_near n m d k left (angleGuess m d k left).c) ∧
          (limit fun n => asif_m64_atan2_near n m d k left (angleGuess m d k left).c) =
            limit fun n => asif_m64_atan2_angle n m d k left else
      (angleGuess m d k left).c = limit fun n => asif_m64_atan2_angle n m d k left := by
  have fin := angle_core P h hl h1 h0
  exact ⟨fin.1, ⟨fin.2.hi, fin.2.lo⟩, angle_last h1 h0 hp⟩
end

/-! ### `as_if_atan2_cr` -/

/-- The test of the source for every word without a sign that is not a positive finite number. -/
def special64 (b : W64) : Bool := BitVec.ule 0x7fefffffffffffff#64 (b - 1#64)

theorem special64_false {b : W64} (h : special64 b = false) :
    0 < b.toNat ∧ b.toNat < 0x7ff0000000000000 := by
  have h := ule_false.mp h
  rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h
  have := b.isLt
  constructor <;> omega

theorem special64_not {b : W64} : BitVec.ult (b - 1#64) 0x7fefffffffffffff#64 = !special64 b := by
  unfold special64
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ult_true, ule_false]

theorem above_inf64 (a : W64) :
    (!BitVec.ult a 0x7ff0000000000001#64) = BitVec.ult 0x7ff0000000000000#64 a := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ult_false, ult_true]
  exact Iff.rfl

/-- The two flags of x86 for a NaN. -/
theorem nan64_x86 (v : W64) (p q : Bool) :
    ((v &&& 0xffffffffffffff00#64 ||| bit64 p) &&& 255#64 ||| bit64 q == 1#64) = (q || p) := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show 0xffffffffffffff00#64 &&& 255#64 = 0#64 from rfl, BitVec.and_zero, BitVec.zero_or]
  cases p <;> cases q <;> rfl

theorem nan64_arm (a b : W64) :
    ((!BitVec.ult a 0x7ff0000000000001#64 || !BitVec.ult b 0x7ff0000000000000#64) &&
      !(BitVec.ult a 0x7ff0000000000001#64 && b == 0x7ff0000000000000#64)) =
      (BitVec.ult 0x7ff0000000000000#64 b || BitVec.ult 0x7ff0000000000000#64 a) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, ult_true,
    ult_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  omega

/-- A positive constant with the sign of `y`, as x86 and AArch64 make it. -/
theorem sign64_x86 (y v : W64) (h : v &&& 0x7fffffffffffffff#64 = v) :
    (v &&& 0x7fffffffffffffff#64) + (y &&& 0x8000000000000000#64) =
      v ||| y &&& 0x8000000000000000#64 := by
  refine (or_eq_add ?_).symm.trans (by rw [h])
  rw [BitVec.and_assoc, ← BitVec.and_assoc 0x7fffffffffffffff#64,
    BitVec.and_comm 0x7fffffffffffffff#64 y, BitVec.and_assoc y,
    show 0x7fffffffffffffff#64 &&& 0x8000000000000000#64 = 0#64 from rfl, BitVec.and_zero,
    BitVec.and_zero]

theorem sign64_arm (y v : W64) (h : v &&& 0x7fffffffffffffff#64 = v) :
    v &&& dneg 0xffffffffffffffff#64 ||| y &&& ~~~dneg 0xffffffffffffffff#64 =
      v ||| y &&& 0x8000000000000000#64 := by
  rw [show dneg 0xffffffffffffffff#64 = 0x7fffffffffffffff#64 from by decide, h]; rfl

theorem limit_both {b a : W64} (s : Bool)
    (h : (a == 0x7ff0000000000000#64 && b == 0x7ff0000000000000#64) = true) :
    asif_m64_atan2_limit b a (bit s) = bif s then 0x4002d97c7f3321d2#64 else 0x3fe921fb54442d18#64
    := by
  rw [Bool.and_comm] at h
  unfold asif_m64_atan2_limit
  rw [h]; cases s <;> rfl

theorem limit_axis {b a : W64} (s : Bool)
    (h : (a == 0x7ff0000000000000#64 && b == 0x7ff0000000000000#64) = false)
    (g : (b == 0#64 || a == 0x7ff0000000000000#64) = true) :
    asif_m64_atan2_limit b a (bit s) = bif s then 0x400921fb54442d18#64 else 0#64 := by
  rw [Bool.and_comm] at h
  unfold asif_m64_atan2_limit
  rw [h, g]; cases s <;> rfl

theorem limit_half {b a : W64} (s : Bool)
    (h : (a == 0x7ff0000000000000#64 && b == 0x7ff0000000000000#64) = false)
    (g : (b == 0#64 || a == 0x7ff0000000000000#64) = false) :
    asif_m64_atan2_limit b a (bit s) = 0x3ff921fb54442d18#64 := by
  rw [Bool.and_comm] at h
  unfold asif_m64_atan2_limit
  rw [h, g]; rfl

section
variable {y x b a : W64} {s : Bool} (hb : y &&& 0x7fffffffffffffff#64 = b)
  (ha : x &&& 0x7fffffffffffffff#64 = a) (hs : BitVec.slt x 0#64 = s)
include hb ha hs

theorem atan2_cr_eq (n : Nat) : as_if_atan2_cr n y x =
    cond (special64 b || special64 a)
      (cond (BitVec.ult 0x7ff0000000000000#64 b || BitVec.ult 0x7ff0000000000000#64 a)
        (some (dadd x y)) (some (asif_m64_atan2_limit b a (bit s) ||| y &&& 0x8000000000000000#64)))
      ((asif_m64_atan2_angle n (asif_m64_normalize b).m (asif_m64_normalize a).m
        (lo (asif_m64_normalize b).e - lo (asif_m64_normalize a).e) (bit s)).bind
        fun c => some (c ||| y &&& 0x8000000000000000#64)) := by
  rw [← hb, ← ha, ← hs, ← left_bit]
  unfold as_if_atan2_cr special64 lo
  dsimp only
  cases asif_m64_atan2_angle n .. <;> rfl

theorem atan2_nan (h : (special64 b || special64 a) = true)
    (g : (BitVec.ult 0x7ff0000000000000#64 b || BitVec.ult 0x7ff0000000000000#64 a) = true) :
    limit (as_if_atan2_cr · y x) = dadd x y :=
  limit_some fun n => by rw [atan2_cr_eq hb ha hs, h, g]; rfl

theorem atan2_edge (h : (special64 b || special64 a) = true)
    (g : (BitVec.ult 0x7ff0000000000000#64 b || BitVec.ult 0x7ff0000000000000#64 a) = false) :
    limit (as_if_atan2_cr · y x) =
      asif_m64_atan2_limit b a (bit s) ||| y &&& 0x8000000000000000#64 :=
  limit_some fun n => by rw [atan2_cr_eq hb ha hs, h, g]; rfl

/-- The way of two positive finite numbers, for both machines. -/
theorem atan2_number (hy : special64 b = false) (hx : special64 a = false)
    (hp : Ends (as_if_atan2_cr · y x)) :
    (0 < b.toNat ∧ b.toNat < 9223372036854775808) ∧
      (0 < a.toNat ∧ a.toNat < 9223372036854775808) ∧
      (Significands (asif_m64_normalize b).m (asif_m64_normalize a).m ∧
        (-1073741824 ≤ (lo (asif_m64_normalize b).e - lo (asif_m64_normalize a).e).toInt ∧
          (lo (asif_m64_normalize b).e - lo (asif_m64_normalize a).e).toInt < 1073741824) ∧
        (bit s).toNat ≤ 1 ∧
        Ends fun n => asif_m64_atan2_angle n (asif_m64_normalize b).m (asif_m64_normalize a).m
          (lo (asif_m64_normalize b).e - lo (asif_m64_normalize a).e) (bit s)) ∧
      (limit fun n => asif_m64_atan2_angle n (asif_m64_normalize b).m (asif_m64_normalize a).m
          (lo (asif_m64_normalize b).e - lo (asif_m64_normalize a).e) (bit s)) |||
        y &&& 0x8000000000000000#64 = limit (as_if_atan2_cr · y x) := by
  have pb := special64_false hy
  have pa := special64_false hx
  obtain ⟨m0, m1, m2, -⟩ := normalize_eq pb.1 pb.2
  obtain ⟨d0, d1, d2, -⟩ := normalize_eq pa.1 pa.2
  obtain ⟨e, l⟩ := near_limit (fun n => by rw [atan2_cr_eq hb ha hs, hy, hx]; rfl)
    (Math64.atan2_angle_mono ..) hp
  have r := exponent_diff (a := lo (asif_m64_normalize b).e) (b := lo (asif_m64_normalize a).e)
    (by rw [lo_toNat m2]; exact m2) (by rw [lo_toNat d2]; exact d2)
  rw [lo_toNat m2, lo_toNat d2] at r
  exact ⟨⟨pb.1, by omega⟩, ⟨pa.1, by omega⟩, ⟨⟨m0, m1, d0, d1⟩, by omega, bit_le s, e⟩, l.symm⟩
end

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atan2_mono (y x : W64) : Mono (as_if_atan2_cr · y x) := by
  simp only [Atan.atan2_cr_eq rfl rfl rfl]
  exact .cond (.cond (.some _) (.some _)) (.bind (atan2_angle_mono ..) fun _ => .some _)

end AsIf.Machine.Math64
