import AsIf.Machine.Math64.ExpLimbs

/-!
The paths through `asif_m64_hyper_side`, for both machines. The code asks for the kind first: 0 is
`e^r - 1`, 2 and 3 are `sinh` and `cosh`, 1 is `1 - e^-r`, and from 4 on it is `tanh`.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

namespace HyperSide

variable {n : W64}

/-- The number of limbs of the array for a product, on both machines. -/
theorem two_add (h : n.toNat < 2^57) : (Bi.add.eval n n).toNat = 2*n.toNat := by
  show (n + n).toNat = _
  rw [BitVec.toNat_add]
  omega

theorem two_shl (h : n.toNat < 2^57) : (Bi.shl.eval n 1#64).toNat = 2*n.toNat := by
  show (n <<< ((1#64).toNat % 64)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show n.toNat * 2 % 2^64 = _
  omega

/-- The first limb that the product keeps, `n - 1`. -/
theorem less_one (h : 0 < n.toNat) : (n + 0xffffffffffffffff#64).toNat = n.toNat - 1 := by
  have := n.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section flags

theorem zext_eq (x : W64) : (Un.zext 32).eval x = up (lo x) := rfl

theorem sign_flag (z : W) : Bi.shr.eval (up z) 31#64 = bit64 (BitVec.slt z 0#32) := by
  show up z >>> 31 = _
  rw [up_shr, top32, up_bit]

theorem eq_flag (a b : W) : Bi.eq.eval (up a) (up b) = bit64 (a == b) :=
  congrArg bit64 (up_beq a b)

theorem ult_flag (a b : W) : Bi.ult.eval (up a) (up b) = bit64 (BitVec.ult a b) :=
  congrArg bit64 (up_ult a b)

theorem xor_flag (p q : Bool) : Bi.xor.eval (bit64 p) (bit64 q) = bit64 (p ^^ q) := by
  cases p <;> cases q <;> rfl

theorem or_flag (p q : Bool) : Bi.or.eval (bit64 p) (bit64 q) = bit64 (p || q) := by
  cases p <;> cases q <;> rfl

theorem and_flag (p q : Bool) : Bi.and.eval (bit64 p) (bit64 q) = bit64 (p && q) := by
  cases p <;> cases q <;> rfl

theorem same_flag (p q : Bool) : Bi.eq.eval (bit64 p) (bit64 q) = bit64 (p == q) := by
  cases p <;> cases q <;> rfl

theorem not_flag (p : Bool) : Bi.eq.eval (bit64 p) 0#64 = bit64 (!p) := by cases p <;> rfl

theorem flip_flag (p : Bool) : Bi.xor.eval (bit64 p) 1#64 = bit64 (!p) := by cases p <;> rfl

theorem zero_flag (p : Bool) : (bit64 p == 0#64) = !p := by cases p <;> rfl

theorem sel_flag (p : Bool) (a b : W64) : Tr.sel.eval (bit64 p) a b = cond p a b := by
  cases p <;> rfl

/-- The overflow of a 32-bit difference, in 64-bit registers. -/
theorem over_flag (x y r : W) :
    Bi.shr.eval (Bi.and.eval (Bi.xor.eval (up x) (up y)) (Bi.xor.eval (up x) (up r))) 31#64 =
      bit64 (subOver x y r) := by
  show ((up x ^^^ up y) &&& (up x ^^^ up r)) >>> 31 = _
  rw [up_xor, up_xor, up_and, up_shr, sub_over32, up_bit]

/-- The same for a sum. -/
theorem over_sum (x y r : W) :
    Bi.shr.eval (Bi.and.eval (Bi.xor.eval (up x) (up r)) (Bi.xor.eval (up y) (up r))) 31#64 =
      bit64 (addOver x y r) := by
  show ((up x ^^^ up r) &&& (up y ^^^ up r)) >>> 31 = _
  rw [up_xor, up_xor, up_and, up_shr, add_over32, up_bit]

end flags

section level

/-- The position of `z`: how far it is shifted. -/
def level (k ze : W) : W := cond (BitVec.slt (k - 2#32) ze) 2#32 (k - ze)

variable (k : W) (ze : W64)

theorem minus_two : (Un.zext 32).eval (up k + 0xfffffffffffffffe#64) = up (k - 2#32) := by
  rw [zext_eq, lo_add, lo_up, BitVec.sub_eq_add_neg]
  rfl

theorem diff (a b : W) : (Un.zext 32).eval (Bi.sub.eval (up a) (up b)) = up (a - b) := by
  rw [zext_eq]
  exact congrArg up ((lo_sub ..).trans (by rw [lo_up, lo_up]))

/-- `cmp ze, k - 2` and `cmovle`. -/
theorem x86_level : lo (Tr.sel.eval
    (Bi.or.eval
      (Bi.eq.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64)))
      (Bi.xor.eval
        (Bi.shr.eval ((Un.zext 32).eval (Bi.sub.eval ((Un.zext 32).eval ze)
          ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64)))) 31#64)
        (Bi.shr.eval (Bi.and.eval
          (Bi.xor.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64)))
          (Bi.xor.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval (Bi.sub.eval
            ((Un.zext 32).eval ze) ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64))))))
          31#64)))
    ((Un.zext 32).eval (Bi.sub.eval (up k) ((Un.zext 32).eval ze))) 2#64) = level k (lo ze) := by
  rw [minus_two, zext_eq ze, diff, diff, over_flag, sign_flag, eq_flag, xor_flag, or_flag,
    sel_flag, slt_x8632 _ _ _ rfl, eq_or_slt]
  unfold level
  cases BitVec.slt (k - 2#32) (lo ze)
  · exact lo_up _
  · rfl

/-- `cmp ze, k - 2` and `csel` with `gt`. -/
theorem arm_level : lo (Tr.sel.eval
    (Bi.and.eval
      (Bi.eq.eval (Bi.eq.eval ((Un.zext 32).eval ze)
        ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64))) 0#64)
      (Bi.eq.eval
        (Bi.shr.eval ((Un.zext 32).eval (Bi.sub.eval ((Un.zext 32).eval ze)
          ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64)))) 31#64)
        (Bi.shr.eval (Bi.and.eval
          (Bi.xor.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64)))
          (Bi.xor.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval (Bi.sub.eval
            ((Un.zext 32).eval ze) ((Un.zext 32).eval (up k + 0xfffffffffffffffe#64))))))
          31#64)))
    2#64 ((Un.zext 32).eval (Bi.sub.eval (up k) ((Un.zext 32).eval ze)))) = level k (lo ze) := by
  rw [minus_two, zext_eq ze, diff, diff, over_flag, sign_flag, eq_flag, same_flag, not_flag,
    and_flag, sel_flag, slt_arm32 _ _ _ rfl, not_eq_and_not_slt]
  unfold level
  cases BitVec.slt (k - 2#32) (lo ze)
  · exact lo_up _
  · rfl

/-- `cmp ze, -1` and `cmovl`, for `k = 0`. -/
theorem x86_level_zero : lo (Tr.sel.eval
    (Bi.xor.eval
      (Bi.shr.eval ((Un.zext 32).eval ((Un.zext 32).eval ze + 0xffffffff00000001#64)) 31#64)
      (Bi.shr.eval (Bi.and.eval (Bi.xor.eval ((Un.zext 32).eval ze) 0xffffffff#64)
        (Bi.xor.eval ((Un.zext 32).eval ze)
          ((Un.zext 32).eval ((Un.zext 32).eval ze + 0xffffffff00000001#64)))) 31#64))
    ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze))) 2#64) = level 0#32 (lo ze) := by
  have e : (Un.zext 32).eval (up (lo ze) + 0xffffffff00000001#64) = up (lo ze - 0xffffffff#32) := by
    rw [zext_eq, lo_add, lo_up, BitVec.sub_eq_add_neg]
    rfl
  rw [zext_eq ze, e, show (0#64 : W64) = up 0#32 from rfl, diff,
    show (0xffffffff#64 : W64) = up 0xffffffff#32 from rfl, over_flag, sign_flag, xor_flag,
    sel_flag, slt_x8632 _ _ _ rfl]
  unfold level
  have t : BitVec.slt (lo ze) 0xffffffff#32 = !BitVec.slt (0#32 - 2#32) (lo ze) := by
    unfold BitVec.slt
    rw [← decide_not, show (0xffffffff#32 : W).toInt = -1 from rfl,
      show (0#32 - 2#32 : W).toInt = -2 from rfl]
    exact decide_eq_decide.mpr (by omega)
  rw [t]
  cases BitVec.slt (0#32 - 2#32) (lo ze)
  · exact lo_up _
  · rfl

/-- `cmn ze, 2` and `csneg` with `gt`, for `k = 0`. -/
theorem arm_level_zero : lo (Tr.sel.eval
    (Bi.and.eval
      (Bi.eq.eval (Bi.eq.eval ((Un.zext 32).eval ((Un.zext 32).eval ze + 2#64)) 0#64) 0#64)
      (Bi.eq.eval (Bi.shr.eval ((Un.zext 32).eval ((Un.zext 32).eval ze + 2#64)) 31#64)
        (Bi.shr.eval (Bi.and.eval
          (Bi.xor.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval ((Un.zext 32).eval ze + 2#64)))
          (Bi.xor.eval 2#64 ((Un.zext 32).eval ((Un.zext 32).eval ze + 2#64)))) 31#64)))
    2#64 ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))) = level 0#32 (lo ze) := by
  have e : (Un.zext 32).eval (up (lo ze) + 2#64) = up (lo ze + 2#32) := by
    rw [zext_eq, lo_add, lo_up]
    rfl
  have z : ((lo ze + 2#32 : W) == 0#32) = (lo ze == 0#32 - 2#32) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => by rw [← h, BitVec.add_sub_cancel], fun h => by rw [h]; rfl⟩
  have o := over_sum (lo ze) 2#32 (lo ze + 2#32)
  rw [show up (2#32 : W) = 2#64 from rfl] at o
  have q := eq_flag (lo ze + 2#32) 0#32
  have d := diff 0#32 (lo ze)
  rw [show up (0#32 : W) = 0#64 from rfl] at q d
  rw [zext_eq ze, e, o, q, d, sign_flag, same_flag, not_flag, and_flag, sel_flag, z,
    slt_arm_cmn32 (lo ze) _ 2 (by decide) (by decide) rfl,
    show BitVec.ofNat 32 (4294967296 - 2) = 0#32 - 2#32 from rfl, not_eq_and_not_slt]
  unfold level
  cases BitVec.slt (0#32 - 2#32) (lo ze)
  · exact lo_up _
  · rfl

end level

section kind

variable (kind : W64)

theorem is_zero : Bi.eq.eval ((Un.zext 32).eval kind) 0#64 = bit64 (lo kind == 0#32) :=
  eq_flag (lo kind) 0#32

theorem is_cosh : Bi.eq.eval ((Un.zext 32).eval kind) 3#64 = bit64 (lo kind == 3#32) :=
  eq_flag (lo kind) 3#32

/-- `sinh` and `cosh` differ in the last bit. -/
theorem is_pair : Bi.eq.eval (Bi.and.eval ((Un.zext 32).eval kind) 0xfffffffe#64) 2#64 =
    bit64 (lo kind == 2#32 || lo kind == 3#32) := by
  rw [zext_eq, show Bi.and.eval (up (lo kind)) 0xfffffffe#64 = up (lo kind &&& 0xfffffffe#32) from
    up_and (lo kind) 0xfffffffe#32]
  refine (eq_flag _ 2#32).trans (congrArg bit64 (Bool.eq_iff_iff.mpr ?_))
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rcases h with h | h <;> rw [h] <;> rfl⟩
  generalize lo kind = k at h ⊢
  have e : k = k &&& 0xfffffffe#32 ||| k &&& 1#32 := by
    rw [← BitVec.and_or_distrib_left]
    exact (BitVec.and_allOnes (x := k)).symm
  have t : (k &&& 1#32).toNat = k.toNat % 2 := (BitVec.toNat_and ..).trans (Nat.and_one_is_mod _)
  rw [h] at e
  rcases Nat.mod_two_eq_zero_or_one k.toNat with b | b
  · rw [show k &&& 1#32 = 0#32 from BitVec.eq_of_toNat_eq (t.trans b)] at e
    exact .inl e
  · rw [show k &&& 1#32 = 1#32 from BitVec.eq_of_toNat_eq (t.trans b)] at e
    exact .inr e

theorem is_low : Bi.ult.eval ((Un.zext 32).eval kind) 4#64 =
    bit64 (!BitVec.ult 3#32 (lo kind)) := by
  refine (ult_flag (lo kind) 4#32).trans (congrArg bit64 ?_)
  unfold BitVec.ult
  rw [← decide_not]
  exact decide_eq_decide.mpr (by show (lo kind).toNat < 4 ↔ ¬ 3 < (lo kind).toNat; omega)

/-- `tanh` is not `sinh` or `cosh`. -/
theorem apart {k : W} (h4 : BitVec.ult 3#32 k = true)
    (h : (k == 2#32 || k == 3#32) = true) : False := by
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with h | h <;> rw [h] at h4 <;> cases h4

theorem zero_apart {k : W} (h4 : BitVec.ult 3#32 k = true) (h : (k == 0#32) = true) : False := by
  rw [beq_iff_eq] at h
  rw [h] at h4
  cases h4

theorem zero_three {k : W} (h : (k == 0#32) = true) : (k == 3#32) = false := by
  rw [beq_iff_eq] at h
  rw [h]
  rfl

end kind

section paths

variable (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat)

/-- The argument in parts of `ln 2`. -/
def split : W × List W64 := asif_m64_ln_split (asif_m64_dyadic (limbs n) m s n) n

theorem path_expm1 (h0 : (kind == 0#32) = true) (h4 : BitVec.ult 3#32 kind = false) :
    asif_m64_hyper_side kind m s zm ze n =
      asif_m64_order (asif_m64_exp_limbs (limbs n) (split m s n).2 0#32 n)
        (asif_m64_add (asif_m64_add (asif_m64_dyadic (limbs n) zm (level (split m s n).1 ze) n)
          (asif_m64_dyadic (limbs n) 1#64 (split m s n).1 n) n).2 (limbs n) n).2 n := by
  rw [beq_iff_eq] at h0
  subst h0
  rfl

theorem path_exp1m (h4 : BitVec.ult 3#32 kind = false) (h0 : (kind == 0#32) = false)
    (h : (kind == 2#32 || kind == 3#32) = false) :
    asif_m64_hyper_side kind m s zm ze n =
      asif_m64_order (asif_m64_whole (limbs n) 1#64 n)
        (asif_m64_add (asif_m64_add (asif_m64_dyadic (limbs n) zm (level 0#32 ze) n)
          (asif_m64_shr (asif_m64_exp_limbs (limbs n) (split m s n).2 1#32 n) n
            (split m s n).1) n).2 (limbs n) n).2 n := by
  obtain ⟨h2, h3⟩ := Bool.or_eq_false_iff.mp h
  unfold asif_m64_hyper_side
  simp only [h4, h0, h2, h3, Bool.or_self, Bool.cond_false]
  rfl

theorem path_sinh (h : (kind == 2#32 || kind == 3#32) = true) (h3 : (kind == 3#32) = false) :
    asif_m64_hyper_side kind m s zm ze n =
      asif_m64_order
        (asif_m64_shr (asif_m64_exp_limbs (limbs n) (split m s n).2 0#32 n) n 1#32)
        (asif_m64_add (asif_m64_add (asif_m64_dyadic (limbs n) zm (level (split m s n).1 ze) n)
          (asif_m64_shr (asif_m64_exp_limbs (limbs n) (split m s n).2 1#32 n) n
            (2#32 * (split m s n).1 + 1#32)) n).2 (limbs n) n).2 n := by
  rw [h3, Bool.or_false, beq_iff_eq] at h
  subst h
  rfl

theorem path_cosh (h3 : (kind == 3#32) = true) :
    asif_m64_hyper_side kind m s zm ze n =
      asif_m64_order
        (asif_m64_add (asif_m64_shr (asif_m64_exp_limbs (limbs n) (split m s n).2 0#32 n) n 1#32)
          (asif_m64_shr (asif_m64_exp_limbs (limbs n) (split m s n).2 1#32 n) n
            (2#32 * (split m s n).1 + 1#32)) n).2
        (asif_m64_add (asif_m64_dyadic (limbs n) zm (level (split m s n).1 ze) n)
          (limbs n) n).2 n := by
  rw [beq_iff_eq] at h3
  subst h3
  rfl

/-- The same for the double argument, which `tanh` needs. -/
def split2 : W × List W64 :=
  asif_m64_ln_split (asif_m64_mul_limb (asif_m64_dyadic (limbs n) m s n) n 2#64).2 n

theorem path_tanh (h4 : BitVec.ult 3#32 kind = true)
    (h : (kind == 2#32 || kind == 3#32) = false) :
    asif_m64_hyper_side kind m s zm ze n =
      let y := asif_m64_shr (asif_m64_exp_limbs (limbs n) (split2 m s n).2 1#32 n) n
        (split2 m s n).1
      let z := asif_m64_dyadic (limbs n) zm (level 0#32 ze) n
      asif_m64_order (asif_m64_whole (limbs n) 1#64 n)
        (asif_m64_add (asif_m64_add z y n).2
          (asif_m64_part (limbs n) (asif_m64_mul (limbs (2*n)) z y n) (n - 1) n) n).2 n := by
  obtain ⟨h2, h3⟩ := Bool.or_eq_false_iff.mp h
  have h0 : (kind == 0#32) = false :=
    beq_false_of_ne fun e => by rw [e] at h4; cases h4
  unfold asif_m64_hyper_side
  simp only [h4, h0, h2, h3, Bool.or_self, Bool.cond_false, Bool.cond_true]
  rfl

/-- `lea 1(2*k)` and `orr 1, k << 1`. -/
theorem x86_double (k : W) : lo (Bi.shl.eval (up k) 1#64 + 1#64) = 2#32 * k + 1#32 := by
  show lo (up k <<< 1 + 1#64) = _
  rw [lo_add, lo_shl, lo_up, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

theorem arm_double (k : W) :
    lo (Bi.or.eval 1#64 ((Un.zext 32).eval (Bi.shl.eval (up k) 1#64))) = 2#32 * k + 1#32 := by
  show lo (1#64 ||| up (lo (up k <<< 1))) = _
  rw [lo_or, lo_up, lo_shl, lo_up, BitVec.or_comm]
  rw [show lo 1#64 = 1#32 from rfl, ← BitVec.add_eq_or_of_and_eq_zero,
    BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    refine (Nat.and_one_is_mod _).trans ?_
    show _ = 0
    omega

end paths

end HyperSide

/-- The lengths of the arrays, all `n` limbs but one with `2n`. -/
macro "hyper_len" : tactic => `(tactic| simp only [Defined.whole_length, Defined.shr_length,
  Defined.mul_limb_length, Defined.add_length, Defined.mul_length, Defined.part_length,
  Defined.ln_split_length, Defined.exp_limbs_length, Blocks.limbs_len] <;> rfl)

/-- Read the tests of the kind. -/
macro "kind_tests" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only
  [HyperSide.is_zero, HyperSide.is_cosh, HyperSide.is_pair, HyperSide.is_low, HyperSide.flip_flag,
    HyperSide.not_flag, HyperSide.zero_flag, Bool.not_not, Bool.not_eq_true', Bool.not_eq_false']
    $l)

end AsIf.Machine
