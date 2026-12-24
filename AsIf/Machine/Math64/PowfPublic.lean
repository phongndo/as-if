import AsIf.Machine.Math64.PowPublic
import AsIf.Machine.Math64.PowCore
import AsIf.Math64.Powf

/-!
What the proofs of `as_if_powf_cr` on both machines share: the tests of the machine code in the
terms of the source, the conversion of `x`, and the way through `ln`, `exp_core` and `powf_near`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range Places

/-- `normalize` with a variable for the Lean function. With `asif_m64_normalize` itself the kernel
unfolds it in the proof that `machine_goal` makes, and runs out of memory. -/
def normalizeAs (N : W64 → Sscaled) (c : Call) : Callee where
  call := c
  pre := (normalize c).pre
  f
    | 0, [u] => (N u).m
    | 1, [u] => (N u).e
    | _, _ => 0#64

theorem normalizeAs_eq (c : Call) : normalizeAs asif_m64_normalize c = normalize c := by
  unfold normalizeAs normalize
  congr

/-! ### Tests -/

/-- The test for a NaN, with the rest of a register that nothing has written. -/
theorem junk_byte (u : W64) (a b : Bool) :
    (((u &&& 0xffffffffffffff00#64 ||| bit64 a) &&& 255#64 ||| bit64 b) == 1#64) = (b || a) := by
  rw [low_byte u (by decide)]
  cases a <;> cases b <;> decide

/-- The test for a NaN with `ccmp`. -/
theorem nan_arm32 (a b : W64) :
    ((!BitVec.ult b 0x7f800001#64 || !BitVec.ult a 0x7f800000#64) &&
      !(BitVec.ult b 0x7f800001#64 && a == 0x7f800000#64)) =
    (!BitVec.ult a 0x7f800001#64 || !BitVec.ult b 0x7f800001#64) := by
  have e : BitVec.ult a 0x7f800001#64 = (BitVec.ult a 0x7f800000#64 || a == 0x7f800000#64) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, BitVec.ult, BitVec.ult, decide_eq_true_eq,
      decide_eq_true_eq, ← BitVec.toNat_inj]
    change _ < 0x7f800001 ↔ _ < 0x7f800000 ∨ _ = 0x7f800000
    omega
  rw [e]
  cases BitVec.ult b 0x7f800001#64 <;> cases BitVec.ult a 0x7f800000#64 <;>
    cases a == 0x7f800000#64 <;> rfl

theorem abs32_toNat (u : W) : (u &&& 0x7fffffff#32).toNat = u.toNat % 2^31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2^31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem negative32 (u : W) : BitVec.slt u 0#32 = decide (2^31 ≤ u.toNat) := by
  rw [← msb_slt32, BitVec.msb_eq_decide]

theorem negative_zero32 {x : W} (h : BitVec.slt x 0#32 = true) :
    BitVec.slt (x &&& 0#32 - x) 0#32 = (x == 0x80000000#32) := by
  have l := x.isLt
  have g : 2^31 ≤ x.toNat := of_decide_eq_true (negative32 x ▸ h)
  have m : BitVec.msb x = true := by rw [msb_slt32, h]
  rw [← msb_slt32, BitVec.msb_and, m, Bool.true_and, BitVec.msb_eq_decide,
    Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_sub,
    show (0#32).toNat = 0 from rfl, show (0x80000000#32).toNat = 2^31 from rfl]
  omega

theorem abs_ne32 (x : W) : (x != x &&& 0x7fffffff#32) = BitVec.slt x 0#32 := by
  have l := x.isLt
  rw [negative32, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, Ne, ← BitVec.toNat_inj,
    abs32_toNat]
  omega

theorem abs_neg32 {x c d : W} (h : BitVec.slt x 0#32 = true) (hc : c.toNat = d.toNat + 2^31) :
    (x == c) = (x &&& 0x7fffffff#32 == d) := by
  have l := x.isLt
  have k := c.isLt
  have g : 2^31 ≤ x.toNat := of_decide_eq_true (negative32 x ▸ h)
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, abs32_toNat]
  omega

theorem abs_pos32 {x : W} (h : BitVec.slt x 0#32 = false) : x &&& 0x7fffffff#32 = x := by
  have g : ¬ 2^31 ≤ x.toNat := of_decide_eq_false (negative32 x ▸ h)
  apply BitVec.eq_of_toNat_eq
  rw [abs32_toNat]
  omega

theorem special32 (x y : W) :
    cond ((cond (BitVec.ult 0x3f800000#32 x) 1#32 0#32) ^^^ (y >>> 31) != 0#32) 0x7f800000#32 0#32 =
    cond (BitVec.slt y 0#32 == !BitVec.ult x 0x3f800001#32) 0#32 0x7f800000#32 := by
  rw [ult_next (d := 0x3f800001#32) (by decide), top32]
  cases BitVec.ult x 0x3f800001#32 <;> cases BitVec.slt y 0#32 <;> decide

/-! ### The conversion of `x` -/

theorem shl52_toNat (a : W64) : (a <<< 52).toNat = a.toNat % 2^12 * 2^52 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The parts of a subnormal number: the count of zeros on both machines, and the shift. -/
theorem low_parts {a : W} (h0 : 0 < a.toNat) (h : a.toNat < 2^23) : ∃ l : Nat, l < 23 ∧
    a.toNat < 2^(l+1) ∧ clz32 (up a) = BitVec.ofNat 64 (31 - l) ∧
    BitVec.signExtend 64 (clzll (up a)) = BitVec.ofNat 64 (63 - l) := by
  have n : a.toNat ≠ 0 := Nat.ne_of_gt h0
  have l3 : a.toNat.log2 < 23 := (Nat.log2_lt n).mpr h
  refine ⟨a.toNat.log2, l3, Nat.lt_log2_self, ?_, ?_⟩
  · show cond (Nat.beq ((up a).toNat % 2^32) 0) _ _ = _
    rw [toNat_up, Nat.mod_eq_of_lt a.isLt]
    cases e : Nat.beq a.toNat 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) n
  · apply BitVec.eq_of_toNat_eq
    have z := clzll_toNat (up a)
    rw [toNat_up] at z
    rw [sext_clzll, toNat_up, z, BitVec.toNat_ofNat]
    omega

theorem widen_low {a : W} (h : a.toNat < 2^23) : asif_m64_widen32 a =
    (936#64 - BitVec.signExtend 64 (clzll (up a))) <<< 52 +
      up a <<< (BitVec.signExtend 64 (clzll (up a)) - 11#64).toNat := by
  unfold asif_m64_widen32
  dsimp only
  rw [show BitVec.ule 0x800000#64 (BitVec.setWidth 64 a) = false from
    decide_eq_false (by rw [setWidth_eq_up, toNat_up]; exact Nat.not_le.mpr h), Bool.cond_false]
  rfl

theorem low_sum (v : W64) {l : Nat} (h : l < 23) :
    v - BitVec.ofNat 64 (63 - l) <<< 52 + 0x3a80000000000000#64 =
      (936#64 - BitVec.ofNat 64 (63 - l)) <<< 52 + v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add, shl52_toNat, shl52_toNat,
    BitVec.toNat_sub, BitVec.toNat_ofNat, show (936#64).toNat = 936 from rfl,
    show (0x3a80000000000000#64).toNat = 936 * 2^52 from rfl]
  omega

/-- The conversion of a subnormal number on AArch64. -/
theorem widen_low_arm {a : W} (h0 : 0 < a.toNat) (h : a.toNat < 2^23) :
    let w := lo (clz32 (up a)) + 32#32
    up a <<< ((up w - 11#64).toNat % 64) - up w <<< 52 + 0x3a80000000000000#64 =
      asif_m64_widen32 a := by
  obtain ⟨l, hl, -, c, z⟩ := low_parts h0 h
  have w : up (lo (BitVec.ofNat 64 (31 - l)) + 32#32) = BitVec.ofNat 64 (63 - l) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_up, BitVec.toNat_add, lo_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have s : (BitVec.ofNat 64 (63 - l) - 11#64).toNat = 52 - l := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  dsimp only
  rw [widen_low h, z, c, w, s, Nat.mod_eq_of_lt (by omega)]
  exact low_sum _ hl

/-- The conversion of a subnormal number on x86-64. -/
theorem widen_low_x86 {a : W} (h0 : 0 < a.toNat) (h : a.toNat < 2^23) :
    let c := clz32 (up a)
    up a <<< (((c &&& 0xffffffffffffff00#64) + (c + 21#64 &&& 255#64)).toNat % 64) -
      up (lo c + 32#32) <<< 52 + 0x3a80000000000000#64 = asif_m64_widen32 a := by
  obtain ⟨l, hl, -, c, -⟩ := low_parts h0 h
  have t : ∀ l < 23, ((BitVec.ofNat 64 (31 - l) &&& 0xffffffffffffff00#64) +
      (BitVec.ofNat 64 (31 - l) + 21#64 &&& 255#64)).toNat % 64 =
      (up (lo (BitVec.ofNat 64 (31 - l)) + 32#32) - 11#64).toNat % 64 := by decide +kernel
  rw [← widen_low_arm h0 h]
  dsimp only
  rw [c, t l hl]

/-- The conversion of a normal number. -/
theorem widen_high (x : W64) (h : ¬ (lo x &&& 0x7fffffff#32).toNat < 2^23) :
    (x <<< 29 &&& 0xfffffffe0000000#64) + 0x3800000000000000#64 =
      asif_m64_widen32 (lo x &&& 0x7fffffff#32) := by
  have e : x <<< 29 &&& 0xfffffffe0000000#64 = up (lo x &&& 0x7fffffff#32) <<< 29 := by
    rw [up_lo_and_lit x _ (by decide), BitVec.shiftLeft_and_distrib]
    exact congrArg (x <<< 29 &&& ·) (by decide)
  unfold asif_m64_widen32
  dsimp only
  rw [e, show BitVec.ule 0x800000#64 (BitVec.setWidth 64 (lo x &&& 0x7fffffff#32)) = true from
    decide_eq_true (by rw [setWidth_eq_up, toNat_up]; exact Nat.not_lt.mp h), Bool.cond_true]
  rfl

theorem widen_range {a : W} (h0 : 0 < a.toNat) (h : a.toNat < 0x7f800000) :
    0 < (asif_m64_widen32 a).toNat ∧ (asif_m64_widen32 a).toNat < 0x7ff0000000000000 := by
  by_cases c : a.toNat < 2^23
  · obtain ⟨l, hl, b, -, z⟩ := low_parts h0 c
    have s : (BitVec.ofNat 64 (63 - l) - 11#64).toNat = 52 - l := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    have hi : a.toNat * 2^(52-l) < 2^53 := by
      calc a.toNat * 2^(52-l) < 2^(l+1) * 2^(52-l) :=
            Nat.mul_lt_mul_of_pos_right b (Nat.two_pow_pos _)
        _ = 2^53 := by rw [← Nat.pow_add, show l + 1 + (52 - l) = 53 by omega]
    rw [widen_low c, z, s, BitVec.toNat_add, shl52_toNat, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_up, show (936#64).toNat = 936 from rfl]
    omega
  · unfold asif_m64_widen32
    dsimp only
    rw [show BitVec.ule 0x800000#64 (BitVec.setWidth 64 a) = true from
      decide_eq_true (by rw [setWidth_eq_up, toNat_up]; exact Nat.not_lt.mp c), Bool.cond_true,
      BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, setWidth_eq_up, toNat_up,
      show (0x3800000000000000#64).toNat = 896 * 2^52 from rfl]
    omega

/-! ### The function -/

/-- `y * ln |x|`. -/
def powfSum (x y : W) : W64 :=
  dmul (f2d y) (asif_m64_ln (asif_m64_normalize (asif_m64_widen32 (x &&& 0x7fffffff#32)))).hi

def powfSign (x y : W) : W :=
  cond (asif_m64_parity32 (y &&& 0x7fffffff#32) == 1#32) (x &&& 0x80000000#32) 0#32

/-- The result below and above the error of the exponential. -/
def powfLow (t : W64) : W := d2f (dmul (asif_m64_exp_near t) 0x3feffffffffff800#64)
def powfHigh (t : W64) : W := d2f (dmul (asif_m64_exp_near t) 0x3ff0000000000400#64)

/-- The end of `as_if_powf_cr`, for a number `x` that is not zero and a number `y`. -/
def powfMain (n : Nat) (x y : W) : Option W :=
  cond (dlt 0x4056400000000000#64 (powfSum x y)) (some (powfSign x y ||| 0x7f800000#32))
    (cond (dlt (powfSum x y) 0xc05a000000000000#64) (some (powfSign x y))
      (cond (powfLow (powfSum x y) == powfHigh (powfSum x y))
        (some (powfSign x y ||| powfLow (powfSum x y)))
        ((asif_m64_powf_near n (powfLow (powfSum x y)) (x &&& 0x7fffffff#32) y).bind
          fun w => some (powfSign x y ||| w))))

theorem lit_beq (x : W64) (n : Nat) (h : n < 2^32) :
    (lo x &&& 0x7fffffff#32 == BitVec.ofNat 32 n) =
      (x &&& 0x7fffffff#64 == BitVec.ofNat 64 n) := by
  rw [← up_beq_lit _ n h, up_lo_and_lit x _ (by decide)]

theorem lit_ult (x : W64) (n : Nat) (h : n < 2^32) :
    BitVec.ult (lo x &&& 0x7fffffff#32) (BitVec.ofNat 32 n) =
      BitVec.ult (x &&& 0x7fffffff#64) (BitVec.ofNat 64 n) := by
  rw [← up_ult_lit _ n h, up_lo_and_lit x _ (by decide)]

theorem powf_eq (n : Nat) (x y : W64) : as_if_powf_cr n (lo x) (lo y) =
    let ax := x &&& 0x7fffffff#64
    let ay := y &&& 0x7fffffff#64
    let p := asif_m64_parity32 (lo y &&& 0x7fffffff#32)
    let s := powfSign (lo x) (lo y)
    cond (ay == 0#64 || lo x == 0x3f800000#32) (some 0x3f800000#32)
      (cond (!BitVec.ult ax 0x7f800001#64 || !BitVec.ult ay 0x7f800001#64)
        (some (fadd (lo x) (lo y)))
        (cond (ax == 0x3f800000#64 && p != 0#32) (some (s ||| 0x3f800000#32))
          (cond ((ax == 0#64 || ax == 0x7f800000#64) || ay == 0x7f800000#64)
            (some (s ||| cond (BitVec.slt (lo y) 0#32 == !BitVec.ult ax 0x3f800001#64) 0#32
              0x7f800000#32))
            (cond (BitVec.slt (lo x) 0#32 && p == 0#32)
              (some (fdiv (fsub (lo x) (lo x)) (fsub (lo x) (lo x))))
              (powfMain n (lo x) (lo y)))))) := by
  have above (a : W) : (!BitVec.ult a 0x7f800001#32) = BitVec.ult 0x7f800000#32 a :=
    (ult_next (by decide)).symm
  dsimp only
  rw [← lit_beq y 0 (by decide), ← lit_ult x 0x7f800001 (by decide),
    ← lit_ult y 0x7f800001 (by decide), ← lit_beq x 0x3f800000 (by decide),
    ← lit_beq x 0 (by decide), ← lit_beq x 0x7f800000 (by decide),
    ← lit_beq y 0x7f800000 (by decide), ← lit_ult x 0x3f800001 (by decide), above, above,
    ← special32, ← abs_ne32 (lo x)]
  unfold as_if_powf_cr powfMain
  rw [show dneg 0x405a000000000000#64 = 0xc05a000000000000#64 by decide +kernel]
  dsimp only
  unfold powfSum powfSign powfLow powfHigh
  cases asif_m64_powf_near n _ _ (lo y) <;> rfl

/-- What holds at the conversion of `x` and after it. -/
structure PowfArgs (x y : W) : Prop where
  x0 : 0 < (x &&& 0x7fffffff#32).toNat
  x1 : (x &&& 0x7fffffff#32).toNat < 0x7f800000
  y0 : y &&& 0x7fffffff#32 ≠ 0#32
  y1 : (y &&& 0x7fffffff#32).toNat < 0x7f800000

theorem powf_args {x y : W64} (x0 : (x &&& 0x7fffffff#64 == 0#64) = false)
    (xi : (x &&& 0x7fffffff#64 == 0x7f800000#64) = false)
    (xn : BitVec.ult (x &&& 0x7fffffff#64) 0x7f800001#64 = true)
    (y0 : (y &&& 0x7fffffff#64 == 0#64) = false)
    (yi : (y &&& 0x7fffffff#64 == 0x7f800000#64) = false)
    (yn : BitVec.ult (y &&& 0x7fffffff#64) 0x7f800001#64 = true) : PowfArgs (lo x) (lo y) := by
  rw [← lit_beq _ _ (by decide)] at x0 xi y0 yi
  rw [← lit_ult _ _ (by decide)] at xn yn
  have low {a : W} (n : BitVec.ult a 0x7f800001#32 = true) (i : (a == 0x7f800000#32) = false) :
      a.toNat < 0x7f800000 := by
    rw [beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj] at i
    rw [BitVec.ult, decide_eq_true_eq] at n
    rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl] at i
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at n
    omega
  rw [beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj, show (0#32).toNat = 0 from rfl] at x0
  exact ⟨Nat.pos_of_ne_zero x0, low xn xi, beq_eq_false_iff_ne.mp y0, low yn yi⟩

variable {x y : W}

theorem PowfArgs.significand (h : PowfArgs x y) :
    let n := asif_m64_normalize (asif_m64_widen32 (x &&& 0x7fffffff#32))
    2^52 ≤ n.m.toNat ∧ n.m.toNat < 2^53 := by
  obtain ⟨r0, r1⟩ := widen_range h.x0 h.x1
  obtain ⟨a, b, -⟩ := normalize_eq r0 r1
  exact ⟨a, b⟩

theorem PowfArgs.sum (h : PowfArgs x y) : isNaN64 (powfSum x y) = false := by
  obtain ⟨a, b⟩ := h.significand
  obtain ⟨p, -⟩ := Places.ln a b
  have f : EFT.Lane.finite y := by
    have := h.y1
    rw [abs32_toNat] at this
    exact this
  have := In.of_finite (Widen.f2d_finite f).1
  unfold powfSum
  generalize asif_m64_ln _ = l at *
  num64_range

theorem PowfArgs.exp (h : PowfArgs x y) (c0 : dlt 0x4056400000000000#64 (powfSum x y) = false)
    (c1 : dlt (powfSum x y) 0xc05a000000000000#64 = false) :
    In (powfSum x y) (within 0x405a000000000000) := by
  have n := h.sum
  refine .of_key n ?_ ?_
  · have : ¬ key (powfSum x y) < key 0xc05a000000000000#64 := fun a => by
      rw [dlt_key.mpr ⟨n, by decide +kernel, a⟩] at c1
      cases c1
    have e : key 0xc05a000000000000#64 = -0x405a000000000000 := by decide +kernel
    omega
  · have : ¬ key 0x4056400000000000#64 < key (powfSum x y) := fun a => by
      rw [dlt_key.mpr ⟨by decide +kernel, n, a⟩] at c0
      cases c0
    have e : key 0x4056400000000000#64 = 0x4056400000000000 := by decide +kernel
    omega

/-- The two results are numbers. -/
theorem powf_numbers {t : W64} (h : In t (within 0x405a000000000000)) :
    isNaN32 (powfLow t) = false ∧ isNaN32 (powfHigh t) = false := by
  unfold powfLow powfHigh
  constructor <;> num64_range [asif_m64_exp_near, asif_m64_exp_core, asif_m64_two_prod,
    asif_m64_fast_two_sum]

/-- The end of the function. -/
theorem PowfArgs.main (h : PowfArgs x y) (en : Ends (as_if_powf_cr · x y))
    (eq : ∀ n, as_if_powf_cr n x y = powfMain n x y) :
    let r := limit (as_if_powf_cr · x y)
    let t := powfSum x y
    let c := powfLow t
    isNaN64 t = false ∧
    (dlt 0x4056400000000000#64 t = true → powfSign x y ||| 0x7f800000#32 = r) ∧
    (dlt 0x4056400000000000#64 t = false →
      (dlt t 0xc05a000000000000#64 = true → powfSign x y = r) ∧
      (dlt t 0xc05a000000000000#64 = false →
        In t (within 0x405a000000000000) ∧
        ((c == powfHigh t) = true → powfSign x y ||| c = r) ∧
        ((c == powfHigh t) = false →
          (x &&& 0x7fffffff#32 ≠ 0#32 ∧ y &&& 0x7fffffff#32 ≠ 0#32 ∧
            Ends fun n => asif_m64_powf_near n c (x &&& 0x7fffffff#32) y) ∧
            powfSign x y ||| (limit fun n => asif_m64_powf_near n c (x &&& 0x7fffffff#32) y) =
              r))) := by
  dsimp only
  unfold powfMain at eq
  refine ⟨h.sum, fun a => leaf (way_true eq a), fun a =>
    ⟨fun b => leaf (way_true (way_false eq a) b), fun b => ⟨h.exp a b,
      fun c => leaf (way_true (way_false (way_false eq a) b) c), fun c => ?_⟩⟩⟩
  replace eq := way_false (way_false (way_false eq a) b) c
  simp only [eq] at en ⊢
  have r := limit_map (f := fun w => powfSign x y ||| w) (powf_near_mono ..) en
  exact ⟨⟨fun e => absurd (congrArg BitVec.toNat e) (Nat.ne_of_gt h.x0), h.y0, r.1⟩, r.2.symm⟩

/-- The scale `2^e` for the converted number of steps. -/
theorem scale_eq (n : W) : up (lo (up n >>> 7) + 1023#32) <<< 52 =
    BitVec.signExtend 64 (n.sshiftRight 7 + 1023#32) <<< 52 := by
  rw [shl_exponent]
  apply BitVec.eq_of_toNat_eq
  have l := n.isLt
  have s : (n.sshiftRight 7).toNat % 2^12 = n.toNat / 2^7 % 2^12 := by
    have a := BitVec.toInt_eq_toNat_cond n
    have b := BitVec.toInt_eq_toNat_cond (n.sshiftRight 7)
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at b
    have k := (n.sshiftRight 7).isLt
    split at a <;> split at b <;> omega
  rw [shl52_toNat, shl52_toNat, toNat_up, toNat_up, BitVec.toNat_add, BitVec.toNat_add, lo_toNat,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_up,
    show (1023#32).toNat = 1023 from rfl]
  omega

/-- `exp_near` in the machine code, for the converted number `e` of steps. -/
theorem exp_near_form {t e : W64} (h : e = up (d2i32 (drint (dmul t 0x40671547652b82fe#64)))) :
    let p := asif_m64_exp_core (dfma (drint (dmul t 0x40671547652b82fe#64)) 0xbf762e42fefa39ef#64 t)
      0#64 (lo (e &&& 127#64))
    (lo (e &&& 127#64)).toNat < 128 ∧
      dmul (dadd p.hi p.lo) (up (lo (e >>> 7) + 1023#32) <<< 52) = asif_m64_exp_near t := by
  subst h
  have i (n : W) : lo (up n &&& 127#64) = n &&& 127#32 := by
    rw [Machine.lo_and, Machine.lo_up]
    exact congrArg (n &&& ·) (by decide)
  dsimp only
  rw [i, scale_eq]
  refine ⟨and_127 _, ?_⟩
  unfold asif_m64_exp_near
  rw [show dneg 0x3f762e42fefa39ef#64 = 0xbf762e42fefa39ef#64 by decide +kernel]

end AsIf.Machine.Math64
