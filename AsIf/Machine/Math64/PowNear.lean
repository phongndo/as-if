import AsIf.Machine.Math64.Pow
import AsIf.Math64.DefinedPowNear

/-!
What the proofs of `powf_near` and `pow_near` on both machines share: the parts of the numbers in
the words of the machines, and the value on each way through the function.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-! ### `lead`, and the shift of `y` -/

theorem clz64_range {a : W64} (h0 : a ≠ 0#64) (h : a.toNat < 2^58) :
    6 ≤ (clz64 a).toNat ∧ (clz64 a).toNat ≤ 63 := by
  have p : a.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
  have l := (Nat.log2_lt p).mpr h
  rw [clz64_eq h0, BitVec.toNat_ofNat]
  omega

theorem lead_eq {m : W64} {e : W} (h0 : m ≠ 0#64) (h : m.toNat < 2^58) :
    asif_m64_lead ⟨m, e⟩ =
      ⟨m <<< ((clz64 m - 6#64).toNat % 64), e - lo (clz64 m) + 63#32⟩ := by
  obtain ⟨a, b⟩ := clz64_range h0 h
  have z : clzll m = lo (clz64 m) := by rw [← signExtend_clzll h0, Machine.lo_signExtend]
  unfold asif_m64_lead
  dsimp only
  rw [z]
  have s : (lo (clz64 m) - 6#32).toNat = (clz64 m - 6#64).toNat % 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, lo_toNat, show (6#32).toNat = 6 from rfl,
      show (6#64).toNat = 6 from rfl]
    omega
  have t : e + 63#32 - lo (clz64 m) = e - lo (clz64 m) + 63#32 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm 63#32,
      ← BitVec.add_assoc]
  rw [s, t]

theorem slt_zero (e : W) : BitVec.slt e 0#32 = decide (e.toInt < 0) := by
  rw [BitVec.slt_eq_decide]; rfl
theorem zero_slt (e : W) : BitVec.slt 0#32 e = decide (0 < e.toInt) := by
  rw [BitVec.slt_eq_decide]; rfl

/-- `y.m` with a positive exponent moved in, as a shift by `max e 0`. -/
theorem shift_eq {m : W64} {e : W} (h : e.toInt < 64) :
    cond (BitVec.slt 0#32 e) (m <<< e.toNat) m =
      m <<< ((cond (BitVec.slt e 0#32) 0#32 e).toNat % 64) := by
  have t := BitVec.toInt_eq_toNat_cond e
  rw [slt_zero, zero_slt]
  by_cases p : 0 < e.toInt
  · rw [decide_eq_true p, decide_eq_false (by omega), Bool.cond_true, Bool.cond_false,
      Nat.mod_eq_of_lt (by split at t <;> omega)]
  · rw [decide_eq_false p, Bool.cond_false]
    by_cases n : e.toInt < 0
    · rw [decide_eq_true n, Bool.cond_true]
      exact (BitVec.shiftLeft_zero _).symm
    · rw [decide_eq_false n, Bool.cond_false, show e.toNat = 0 by split at t <;> omega]
      exact (BitVec.shiftLeft_zero _).symm

theorem rest_eq (e : W) : cond (BitVec.slt 0#32 e) 0#32 (-e) =
    cond (BitVec.slt e 0#32) (0#32 - e) 0#32 := by
  rw [slt_zero, zero_slt, BitVec.zero_sub]
  by_cases p : 0 < e.toInt
  · rw [decide_eq_true p, decide_eq_false (by omega)]; rfl
  · by_cases n : e.toInt < 0
    · rw [decide_eq_false p, decide_eq_true n]; rfl
    · rw [decide_eq_false p, decide_eq_false n]
      have : e = 0#32 := BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_zero]; omega)
      rw [this]; rfl

theorem zero_sub_cond (t : Bool) (e : W) :
    0#32 - cond t e 0#32 = cond t (0#32 - e) 0#32 := by
  cases t
  · exact BitVec.sub_self _
  · rfl

/-- `max e 0` by a comparison with 1. -/
theorem max_zero (e : W) : cond (BitVec.slt e 1#32) 0#32 e = cond (BitVec.slt e 0#32) 0#32 e := by
  have o : BitVec.slt e 1#32 = decide (e.toInt < 1) := by rw [BitVec.slt_eq_decide]; rfl
  rw [slt_zero, o]
  by_cases p : e.toInt < 0
  · rw [decide_eq_true p, decide_eq_true (by omega)]
  · rw [decide_eq_false p, Bool.cond_false]
    by_cases q : e.toInt < 1
    · rw [decide_eq_true q, Bool.cond_true]
      exact (BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_zero]; omega))
    · rw [decide_eq_false q, Bool.cond_false]

/-- An exponent that was computed with 64 bits. -/
theorem lo_exponent (t : Bool) (a k : W64) (b n : W) (h : lo a = b) (g : lo k = -n) (e : W64) :
    lo (cond t a (e + k)) = cond t b (lo e - n) := by
  cases t
  · rw [Bool.cond_false, Bool.cond_false, Machine.lo_add, g, BitVec.sub_eq_add_neg]
  · exact h

/-! ### The arguments of the callees -/

/-- The precondition of `powf_tie` is one under which the C code is defined. -/
theorem powf_tie_args {x y z : Sbinary} (i : W) (h : TieArgs 24 (2^10) x y z) :
    asif_m64_powf_tie_defined x i y z = true :=
  Defined.powf_tie_defined h.x0 h.y0 h.y1 h.xe.1 h.xe.2 h.ye.1 h.ye.2 h.ze.1 h.ze.2

/-- The precondition of `pow_tie` is one under which the C code is defined. -/
theorem pow_tie_args {x y z : Sbinary} (i : W) (h : TieArgs 53 (2^12) x y z) :
    asif_m64_pow_tie_defined x i y z = true :=
  Defined.pow_tie_defined h.x0 h.y0 h.y1 h.xe.1 h.xe.2 h.ye.1 h.ye.2 h.ze.1 h.ze.2

/-- `lead` gives a mantissa that `ln_side` accepts. -/
theorem lead_mantissa {m : W64} (h0 : m ≠ 0#64) (h : m.toNat < 2^58) :
    Mantissa (m <<< ((clz64 m - 6#64).toNat % 64)) := by
  obtain ⟨-, -, -, a, b, -⟩ := PowfNear.lead_spec (v := ⟨m, 0#32⟩) h0 h
    (show -2^20 ≤ (0#32).toInt by decide) (show (0#32).toInt ≤ 2^20 by decide)
  rw [lead_eq h0 h] at a b
  exact ⟨a, b⟩

theorem sub_one {e : W} (h : -2^20 ≤ e.toInt ∧ e.toInt ≤ 2^20) :
    (e - 1#32).toInt = e.toInt - 1 := by
  rw [PowfNear.sub_int] <;> rw [show (1#32).toInt = 1 from rfl] <;> omega

/-! ### The value on each way -/

theorem double_toNat {m : W64} (h : m.toNat < 2^53) :
    (2#64 * m + 1#64).toNat = 2 * m.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64).toNat = 2 from rfl,
    show (1#64).toNat = 1 from rfl]
  omega

theorem odd_midpoint {m : W64} (h : m.toNat < 2^53) :
    2#64 * m + 1#64 ≠ 0#64 ∧ (2#64 * m + 1#64).toNat < 2^58 := by
  have e := double_toNat h
  refine ⟨fun z => ?_, by omega⟩
  rw [z, show (0#64).toNat = 0 from rfl] at e
  omega

/-- `ln_side` at the end of the slow paths, from the parts of `x`, `y` and the midpoint. -/
def sideOf (n : Nat) (i : W) (x y z : Sbinary) : Option W :=
  asif_m64_ln_side n i (y.m <<< ((cond (BitVec.slt y.e 0#32) 0#32 y.e).toNat % 64))
    (cond (BitVec.slt y.e 0#32) (0#32 - y.e) 0#32)
    (x.m <<< ((clz64 x.m - 6#64).toNat % 64)) (x.e - lo (clz64 x.m) + 63#32)
    (z.m <<< ((clz64 z.m - 6#64).toNat % 64)) (z.e - lo (clz64 z.m) + 63#32)

theorem sideOf_mono (i : W) (x y z : Sbinary) : Mono fun n => sideOf n i x y z := ln_side_mono ..

/-- The precondition of `ln_side` for `sideOf`. -/
def SideArgs (i : W) (x y z : Sbinary) : Prop :=
  let mb := x.m <<< ((clz64 x.m - 6#64).toNat % 64)
  (mb = 0#64 ∨ Mantissa mb) ∧ Mantissa (z.m <<< ((clz64 z.m - 6#64).toNat % 64)) ∧
    Ends fun n => sideOf n i x y z

theorem powf_near_way {c u y : W} (hu : u ≠ 0#32) (hy : y &&& 0x7fffffff#32 ≠ 0#32)
    (en : Ends fun n => asif_m64_powf_near n c u y) {X Y Z : Sbinary}
    (ex : asif_m64_split32 u = X) (ey : asif_m64_split32 (y &&& 0x7fffffff#32) = Y)
    (ez : Sbinary.mk (2#64 * (asif_m64_split32 c).m + 1#64) ((asif_m64_split32 c).e - 1#32) = Z) :
    let i := bit (BitVec.slt y 0#32)
    let r := limit fun n => asif_m64_powf_near n c u y
    (BitVec.slt Y.e 41#32 = false → c = r) ∧
    (BitVec.slt Y.e 41#32 = true → TieArgs 24 (2^10) X Y Z ∧
      ((asif_m64_powf_tie X i Y Z == 0#32) = false → c + (c &&& 1#32) = r) ∧
      ((asif_m64_powf_tie X i Y Z == 0#32) = true → SideArgs i X Y Z ∧
        c + limit (fun n => sideOf n i X Y Z) = r)) := by
  dsimp only
  obtain ⟨-, x1, x2, x3, x0⟩ := Defined.split32_facts u
  obtain ⟨-, y1, y2, y3, y0⟩ := Defined.split32_facts (y &&& 0x7fffffff#32)
  obtain ⟨-, c1, c2, c3, -⟩ := Defined.split32_facts c
  replace x0 := x0 hu
  replace y0 := y0 hy
  obtain ⟨z0, z1⟩ := odd_midpoint (Nat.lt_trans c1 (by decide))
  have ze := sub_one (e := (asif_m64_split32 c).e) (by omega)
  have args : TieArgs 24 (2^10) X Y Z := by
    subst ex ey ez
    exact ⟨x0, y0, y1, by omega, by omega, by dsimp only; omega⟩
  simp only [powf_near_eq, ex, ey, ez] at en ⊢
  rw [ex] at x0 x1
  have zm : Z.m = 2#64 * (asif_m64_split32 c).m + 1#64 := by rw [← ez]
  rw [← zm] at z0 z1
  rw [top32] at en ⊢
  have s : BitVec.slt 40#32 Y.e = !BitVec.slt Y.e 41#32 := by
    rw [BitVec.slt_eq_decide, BitVec.slt_eq_decide, ← decide_not]
    refine decide_eq_decide.mpr ?_
    change 40 < _ ↔ ¬ _ < 41
    omega
  rw [s] at en ⊢
  refine ⟨fun h => ?_, fun h => ⟨args, fun g => ?_, fun g => ?_⟩⟩
  · simp only [h, Bool.not_false, Bool.cond_true]
    exact (limit_some _).symm
  · simp only [h, bne, g, Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false]
    exact (limit_some _).symm
  · have e64 : Y.e.toInt < 64 := by
      have := BitVec.slt_iff_toInt_lt.mp h
      change _ < 41 at this
      omega
    simp only [h, bne, g, Bool.not_true, Bool.cond_false, shift_eq e64, rest_eq,
      lead_eq x0 (Nat.lt_trans x1 (by decide)), lead_eq z0 z1] at en ⊢
    have := limit_map (f := fun a => c + a) (sideOf_mono (bit (BitVec.slt y 0#32)) X Y Z) en
    exact ⟨⟨.inr (lead_mantissa x0 (Nat.lt_trans x1 (by decide))), lead_mantissa z0 z1, this.1⟩,
      this.2.symm⟩

theorem pow_near_way {c u y : W64} (hu : u ≠ 0#64) (hy : y &&& 0x7fffffffffffffff#64 ≠ 0#64)
    (hl : (y &&& 0x7fffffffffffffff#64).toNat < 0x43f0000000000000)
    (en : Ends fun n => asif_m64_pow_near n c u y) {X Y Z : Sbinary}
    (ex : asif_m64_split64 u = X) (ey : asif_m64_split64 (y &&& 0x7fffffffffffffff#64) = Y)
    (ez : Sbinary.mk (2#64 * (asif_m64_split64 c).m + 1#64) ((asif_m64_split64 c).e - 1#32) = Z) :
    let i := bit (BitVec.slt y 0#64)
    let r := limit fun n => asif_m64_pow_near n c u y
    TieArgs 53 (2^12) X Y Z ∧
      ((asif_m64_pow_tie X i Y Z == 0#32) = false → c + (c &&& 1#64) = r) ∧
      ((asif_m64_pow_tie X i Y Z == 0#32) = true → SideArgs i X Y Z ∧
        c + up (limit (fun n => sideOf n i X Y Z)) = r) := by
  dsimp only
  have x0 := PowNear.split64_nonzero hu
  have y0 := PowNear.split64_nonzero hy
  obtain ⟨-, x1, xe⟩ := Defined.split64_facts u
  obtain ⟨-, y1, ye⟩ := Defined.split64_facts (y &&& 0x7fffffffffffffff#64)
  obtain ⟨-, c1, ce⟩ := Defined.split64_facts c
  obtain ⟨z0, z1⟩ := odd_midpoint c1
  have lu := u.isLt
  have lc := c.isLt
  have ze := sub_one (e := (asif_m64_split64 c).e) (by omega)
  have args : TieArgs 53 (2^12) X Y Z := by
    subst ex ey ez
    exact ⟨x0, y0, y1, by omega, by omega, by dsimp only; omega⟩
  simp only [pow_near_eq, ex, ey, ez] at en ⊢
  rw [ex] at x0 x1
  rw [ey] at ye
  have zm : Z.m = 2#64 * (asif_m64_split64 c).m + 1#64 := by rw [← ez]
  rw [← zm] at z0 z1
  rw [top64, Machine.setWidth_eq_lo, Machine.lo_bit64] at en ⊢
  refine ⟨args, fun g => ?_, fun g => ?_⟩
  · simp only [bne, g, Bool.not_false, Bool.cond_true]
    exact (limit_some _).symm
  · have e64 : Y.e.toInt < 64 := by omega
    simp only [bne, g, Bool.not_true, Bool.cond_false, shift_eq e64, rest_eq,
      lead_eq x0 (Nat.lt_trans x1 (by decide)), lead_eq z0 z1] at en ⊢
    have := limit_map (f := fun a => c + BitVec.setWidth 64 a)
      (sideOf_mono (bit (BitVec.slt y 0#64)) X Y Z) en
    exact ⟨⟨.inr (lead_mantissa x0 (Nat.lt_trans x1 (by decide))), lead_mantissa z0 z1, this.1⟩,
      this.2.symm⟩

/-! ### The parts of binary32 numbers -/

/-- The significand in a register, with the leading bit as a sum. -/
theorem sig32 (u : W64) : up ((lo u &&& 0x7fffff#32) + 0x800000#32) =
    (u &&& 0x7fffff#64) + 0x800000#64 := by
  rw [parity32_word, or_lit_sum32 _ _ _ (by decide)]

theorem split32_x (u : W64) : asif_m64_split32 (lo u) =
    ⟨cond (BitVec.ult (lo u) 0x800000#32) (u &&& 0x7fffff#64) ((u &&& 0x7fffff#64) + 0x800000#64),
      cond (BitVec.ult (lo u) 0x800000#32) 0xffffff6b#32 (lo u >>> 23 - 150#32)⟩ := by
  have t : (lo u >>> 23 == 0#32) = BitVec.ult (lo u) 0x800000#32 := by
    rw [ult_lit (by decide), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      shr32_toNat, show (0#32).toNat = 0 from rfl]
    omega
  unfold asif_m64_split32
  dsimp only
  rw [t, parity32_word, ← up_lo_and_lit u _ (by decide)]
  cases BitVec.ult (lo u) 0x800000#32 <;> rfl

theorem split32_y (y : W64) : asif_m64_split32 (lo y &&& 0x7fffffff#32) =
    ⟨cond (lo y >>> 23 &&& 255#32 == 0#32) (y &&& 0x7fffff#64)
        ((y &&& 0x7fffff#64) + 0x800000#64),
      cond (lo y >>> 23 &&& 255#32 == 0#32) 0xffffff6b#32
        ((lo y >>> 23 &&& 255#32) - 150#32)⟩ := by
  have b : (lo y &&& 0x7fffffff#32) >>> 23 = lo y >>> 23 &&& 255#32 := by
    rw [BitVec.ushiftRight_and_distrib]
    exact congrArg (lo y >>> 23 &&& ·) (by decide)
  have f : lo y &&& 0x7fffffff#32 &&& 0x7fffff#32 = lo y &&& 0x7fffff#32 := by
    rw [BitVec.and_assoc]
    exact congrArg (lo y &&& ·) (by decide)
  unfold asif_m64_split32
  dsimp only
  rw [b, f, parity32_word, ← up_lo_and_lit y _ (by decide)]
  cases lo y >>> 23 &&& 255#32 == 0#32 <;> rfl

theorem shl_mask32 (c : W) : c <<< 1 &&& 0xfffffe#32 = (c &&& 0x7fffff#32) <<< 1 := by
  rw [BitVec.shiftLeft_and_distrib]
  exact congrArg (c <<< 1 &&& ·) (by decide)

/-- Twice the significand of `c`, and 1. -/
theorem double32 (c : W64) (t : Bool) :
    2#64 * cond t (c &&& 0x7fffff#64) ((c &&& 0x7fffff#64) + 0x800000#64) + 1#64 =
      up ((bit !t) <<< 24 + (lo c <<< 1 &&& 0xfffffe#32) + 1#32) := by
  rw [shl_mask32, ← up_lo_and_lit c _ (by decide)]
  have l : (lo c &&& 0x7fffff#32).toNat < 2^23 := by
    rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  generalize lo c &&& 0x7fffff#32 = f at *
  have a : (f <<< 1).toNat = 2 * f.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have g : (up f + 0x800000#64).toNat = f.toNat + 2^23 := by
    rw [BitVec.toNat_add, toNat_up, show (0x800000#64).toNat = 2^23 from rfl]
    omega
  have r (b : W) (h : b.toNat ≤ 2^24) :
      (b + f <<< 1 + 1#32).toNat = b.toNat + 2 * f.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, a, show (1#32).toNat = 1 from rfl]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up]
  cases t
  · rw [Bool.cond_false, double_toNat (by omega), g, Bool.not_false,
      show bit true <<< 24 = 0x1000000#32 by decide, r _ (by decide),
      show (0x1000000#32).toNat = 2^24 from rfl]
    omega
  · rw [Bool.cond_true, double_toNat (by rw [toNat_up]; omega), toNat_up, Bool.not_true,
      show bit false <<< 24 = 0#32 by decide, r _ (by decide), show (0#32).toNat = 0 from rfl]
    omega

theorem double32_arm (c : W64) (t : Bool) :
    2#64 * cond t (c &&& 0x7fffff#64) ((c &&& 0x7fffff#64) + 0x800000#64) + 1#64 =
      (cond t 1#64 0x1000001#64 &&& 0xff000001#64) + (up (lo c) <<< 1 &&& 0xfffffe#64) := by
  have s : up (lo c) <<< 1 &&& 0xfffffe#64 = (up (lo c) &&& 0x7fffff#64) <<< 1 := by
    rw [BitVec.shiftLeft_and_distrib]
    exact congrArg (up (lo c) <<< 1 &&& ·) (by decide)
  rw [s, up_and_lit, ← up_lo_and_lit c _ (by decide)]
  have l : (lo c &&& 0x7fffff#32).toNat < 2^23 := by
    rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  generalize lo c &&& 0x7fffff#32 = f at *
  have a : (up f <<< 1).toNat = 2 * f.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_up]
    omega
  have g : (up f + 0x800000#64).toNat = f.toNat + 2^23 := by
    rw [BitVec.toNat_add, toNat_up, show (0x800000#64).toNat = 2^23 from rfl]
    omega
  apply BitVec.eq_of_toNat_eq
  cases t
  · rw [Bool.cond_false, Bool.cond_false, double_toNat (by omega), g, BitVec.toNat_add, a,
      show (0x1000001#64 &&& 0xff000001#64).toNat = 2^24 + 1 by decide]
    omega
  · rw [Bool.cond_true, Bool.cond_true, double_toNat (by rw [toNat_up]; omega), toNat_up,
      BitVec.toNat_add, a, show (1#64 &&& 0xff000001#64).toNat = 1 by decide]
    omega

/-- The exponent of the midpoint. -/
theorem below (t : Bool) (a b k m : W) (h : a - 1#32 = b) (g : k + 1#32 = m) (e : W) :
    cond t a (e - k) - 1#32 = cond t b (e - m) := by
  cases t
  · rw [Bool.cond_false, Bool.cond_false, ← g, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · exact h

/-! ### The parts of binary64 numbers -/

theorem split64_x (u : W64) : asif_m64_split64 u =
    ⟨cond (BitVec.ult u 0x10000000000000#64) (u &&& 0xfffffffffffff#64)
        ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64),
      cond (BitVec.ult u 0x10000000000000#64) 0xfffffbce#32 (lo (u >>> 52) - 0x433#32)⟩ := by
  have t : (u >>> 52 == 0#64) = BitVec.ult u 0x10000000000000#64 := by
    rw [ult_lit (by decide), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      shr64_toNat, show (0#64).toNat = 0 from rfl]
    omega
  unfold asif_m64_split64
  dsimp only
  rw [t, parity64_word]
  cases BitVec.ult u 0x10000000000000#64 <;> rfl

theorem split64_y (y : W64) : asif_m64_split64 (y &&& 0x7fffffffffffffff#64) =
    ⟨cond (y >>> 52 &&& 0x7ff#64 == 0#64) (y &&& 0xfffffffffffff#64)
        ((y &&& 0xfffffffffffff#64) + 0x10000000000000#64),
      cond (y >>> 52 &&& 0x7ff#64 == 0#64) 0xfffffbce#32
        (lo (y >>> 52 &&& 0x7ff#64) - 0x433#32)⟩ := by
  have b : (y &&& 0x7fffffffffffffff#64) >>> 52 = y >>> 52 &&& 0x7ff#64 := by
    rw [BitVec.ushiftRight_and_distrib]
    exact congrArg (y >>> 52 &&& ·) (by decide)
  have f : y &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64 = y &&& 0xfffffffffffff#64 := by
    rw [BitVec.and_assoc]
    exact congrArg (y &&& ·) (by decide)
  unfold asif_m64_split64
  dsimp only
  rw [b, f, parity64_word]
  cases y >>> 52 &&& 0x7ff#64 == 0#64 <;> rfl

theorem fraction_lt (c : W64) : (c &&& 0xfffffffffffff#64).toNat = c.toNat % 2^52 := by
  rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem double64 (c : W64) (t : Bool) :
    2#64 * cond t (c &&& 0xfffffffffffff#64)
        ((c &&& 0xfffffffffffff#64) + 0x10000000000000#64) + 1#64 =
      cond t ((c &&& 0xfffffffffffff#64) <<< 1)
        ((c &&& 0xfffffffffffff#64) <<< 1 + 0x20000000000000#64) + 1#64 := by
  have l := fraction_lt c
  generalize c &&& 0xfffffffffffff#64 = f at *
  have a : (f <<< 1).toNat = 2 * f.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  cases t
  · have g : (f + 0x10000000000000#64).toNat = f.toNat + 2^52 := by
      rw [BitVec.toNat_add, show (0x10000000000000#64).toNat = 2^52 from rfl]
      omega
    rw [Bool.cond_false, Bool.cond_false, double_toNat (by omega), g, BitVec.toNat_add,
      BitVec.toNat_add, a, show (0x20000000000000#64).toNat = 2^53 from rfl,
      show (1#64).toNat = 1 from rfl]
    omega
  · rw [Bool.cond_true, Bool.cond_true, double_toNat (by omega), BitVec.toNat_add, a,
      show (1#64).toNat = 1 from rfl]
    omega

theorem fraction_double (c : W64) :
    c + c &&& 0x1ffffffffffffe#64 = (c &&& 0xfffffffffffff#64) <<< 1 := by
  have d : c + c = c <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [d, BitVec.shiftLeft_and_distrib]
  exact congrArg (c <<< 1 &&& ·) (by decide)

/-- The same number from `ubfiz`, `bfi` and `orr`. -/
theorem double64_arm (c : W64) (t : Bool) :
    cond t ((c &&& 0xfffffffffffff#64) <<< 1)
        ((c &&& 0xfffffffffffff#64) <<< 1 + 0x20000000000000#64) + 1#64 =
      cond t (BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1)
        ((c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) ||| 1#64 := by
  have w : BitVec.setWidth 64 (BitVec.setWidth 52 c) = c &&& 0xfffffffffffff#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [fraction_lt, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  have m : c <<< 1 &&& 0x1ffffffffffffe#64 = (c &&& 0xfffffffffffff#64) <<< 1 := by
    rw [BitVec.shiftLeft_and_distrib]
    exact congrArg (c <<< 1 &&& ·) (by decide)
  have even (g : W64) : g <<< 1 &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (0#64).toNat = 0 from rfl]
    omega
  rw [w, m]
  cases t
  · have e : (c &&& 0xfffffffffffff#64) <<< 1 + 0x20000000000000#64 =
        ((c &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (0x20000000000000#64).toNat = 2^53 from rfl,
        show (0x10000000000000#64).toNat = 2^52 from rfl]
      omega
    rw [Bool.cond_false, e, or_eq_add (even _)]
  · rw [Bool.cond_true, or_eq_add (even _)]

end AsIf.Machine.Math64
