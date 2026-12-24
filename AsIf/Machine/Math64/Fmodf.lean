import AsIf.Machine.Arith
import AsIf.Machine.Lift
import AsIf.Machine.Float
import AsIf.Machine.Math64.Div128
import AsIf.Machine.Math64.Public
import AsIf.Machine.Places
import AsIf.Math64.Fmodf

/-!
The contract of `as_if_fmodf_cr` for any registers, and what its proofs on both machines share: the
invariant of the loop, which divides by the significand of `y`, 40 bits at a time.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `as_if_fmodf_cr(x, y)`, with binary32 words in the low halves and no condition on them. -/
def fmodf_cr (c : Call) : Callee where
  call := c
  f
    | 0, [x, y] => up (as_if_fmodf_cr (lo x) (lo y))
    | _, _ => 0#64

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Fmodf

open AsIf.Machine.Sym AsIf.Math64
open AsIf.Dyadic (mant shift)
open AsIf.Grid AsIf.Format AsIf.Math64.Widen

/-- The significand and the exponent of a magnitude, as the source takes them. -/
def sig (a : W) : W64 × W :=
  cond ((a >>> 23) != 0#32)
    (BitVec.setWidth 64 (a &&& 0x7fffff#32) + 0x800000#64, (a >>> 23) - 1#32)
    (BitVec.setWidth 64 (a &&& 0x7fffff#32), a >>> 23)

/-- `c` more steps of 40 bits. -/
def rest (n : W64) (c : Nat) (m : W64) : W64 :=
  loop (fun _ m => asif_m64_shift_mod m 40#32 n) c m

/-- The code after the loop. -/
def finish (x : W) (m n : W64) (k j : W) : W :=
  d2f (dmul (u64d (asif_m64_shift_mod m (urem k 40#32) n))
    ((BitVec.setWidth 64 (j + 874#32)) <<< 52)) ||| (x &&& 0x80000000#32)

theorem rest_succ (n : W64) (c : Nat) (m : W64) :
    rest n (c+1) m = rest n c (asif_m64_shift_mod m 40#32 n) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    unfold rest at ih ⊢
    rw [MathCore.loop.eq_2, ih, MathCore.loop.eq_2]

/-- Before each division: the significand `m` of what is left, that of `y`, the exponents, and `c`
steps to go. -/
structure Loop (x y : W) (m n : W64) (k j c : W) : Prop where
  small : m.toNat < 2^24
  pos : 0 < n.toNat
  below : n.toNat < 2^24
  low : j.toNat ≤ 253
  out : as_if_fmodf_cr x y = finish x (rest n c.toNat m) n k j

/-- The special cases of the source. -/
def Plain (a b : W) : Prop :=
  (BitVec.ult a b && BitVec.ule b 0x7f800000#32) = false ∧
    ((BitVec.ule 0x7f800000#32 a || BitVec.ult 0x7f800000#32 b) || (b == 0#32)) = false

theorem start {x y : W} (h : Plain (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32)) :
    Loop x y (sig (x &&& 0x7fffffff#32)).1 (sig (y &&& 0x7fffffff#32)).1
      ((sig (x &&& 0x7fffffff#32)).2 - (sig (y &&& 0x7fffffff#32)).2)
      (sig (y &&& 0x7fffffff#32)).2
      (((sig (x &&& 0x7fffffff#32)).2 - (sig (y &&& 0x7fffffff#32)).2) / 40#32) := by
  obtain ⟨h1, h2⟩ := h
  have la : (x &&& 0x7fffffff#32).toNat < 2^31 := by
    rw [Fmodf.and_low]; exact Nat.mod_lt _ (by decide)
  have lb : (y &&& 0x7fffffff#32).toNat < 2^31 := by
    rw [Fmodf.and_low]; exact Nat.mod_lt _ (by decide)
  have out : as_if_fmodf_cr x y = finish x
      (rest (sig (y &&& 0x7fffffff#32)).1
        (((sig (x &&& 0x7fffffff#32)).2 - (sig (y &&& 0x7fffffff#32)).2) / 40#32).toNat
        (sig (x &&& 0x7fffffff#32)).1)
      (sig (y &&& 0x7fffffff#32)).1
      ((sig (x &&& 0x7fffffff#32)).2 - (sig (y &&& 0x7fffffff#32)).2)
      (sig (y &&& 0x7fffffff#32)).2 := by
    unfold as_if_fmodf_cr
    dsimp only
    rw [h1, h2, Bool.cond_false, Bool.cond_false]
    have count (k : W) : steps 0#32 (udiv k 40#32) = (k / 40#32).toNat := by
      have l : (k / 40#32).toNat < 2^31 := by
        rw [BitVec.toNat_udiv]; have := k.isLt; simp; omega
      unfold steps udiv
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), show (0#32).toInt = 0 from rfl, Int.sub_zero,
        Int.toNat_natCast]
    rw [count]
    rfl
  generalize x &&& 0x7fffffff#32 = a at *
  generalize y &&& 0x7fffffff#32 = b at *
  obtain ⟨m, i, em, vm, vi⟩ := Fmodf.parts la
  obtain ⟨n, j, en, vn, vj⟩ := Fmodf.parts lb
  change sig a = _ at em
  change sig b = _ at en
  rw [em, en] at out ⊢
  have b0 : b.toNat ≠ 0 := by
    intro e
    have : b = 0#32 := BitVec.eq_of_toNat_eq e
    rw [this] at h2
    simp at h2
  have bound (c : Nat) : mant S.n c < 2^24 := by
    have := Division.mant_lt S.nt c
    rw [show S.n = 2^23 from rfl] at this ⊢
    omega
  have bj : shift S.n b.toNat ≤ 253 := by
    rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_false_iff_not] at h1
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, BitVec.ule_eq_decide, BitVec.ult_eq_decide,
      decide_eq_false_iff_not, decide_eq_false_iff_not] at h2
    have e : (0x7f800000#32).toNat = 0x7f800000 := rfl
    rw [e] at h1 h2
    unfold shift
    rw [show S.n = 2^23 from rfl]
    omega
  refine ⟨by rw [vm]; exact bound _, ?_, by rw [vn]; exact bound _, by rw [vj]; exact bj, out⟩
  rw [vn]
  have := Division.positive S.nt (Nat.pos_of_ne_zero b0)
  rw [Dyadic.fields] at this
  exact Nat.pos_of_mul_pos_right this

variable {x y : W} {m n : W64} {k j c : W}

theorem Loop.mod_lt (h : Loop x y m n k j c) (a : W64) : (a % n).toNat < 2^24 := by
  rw [BitVec.toNat_umod]
  exact Nat.lt_trans (Nat.mod_lt _ h.pos) h.below

theorem Loop.ne (h : Loop x y m n k j c) : n ≠ 0#64 := by
  rintro rfl
  exact absurd h.pos (by decide)

/-- One step of the loop. -/
theorem Loop.next {c' : W} (h : Loop x y m n k j c) (e : c.toNat = c'.toNat + 1) :
    Loop x y ((m <<< 40) % n) n k j c' := by
  refine ⟨h.mod_lt _, h.pos, h.below, h.low, ?_⟩
  rw [h.out, e, rest_succ]
  rfl

/-- After the last step. -/
theorem Loop.done (h : Loop x y m n k j 0#32) :
    as_if_fmodf_cr x y = d2f (dmul (u64d ((m <<< (k % 40#32).toNat) % n))
      ((BitVec.setWidth 64 (j + 874#32)) <<< 52)) ||| (x &&& 0x80000000#32) := h.out

/-! The same in the operations of the machines -/

/-- The magnitude, the exponent and the fraction of a binary32 word in a register. -/
theorem mag_up (x : W64) : x &&& 0x7fffffff#64 = up (lo x &&& 0x7fffffff#32) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, Fmodf.and_low, lo_toNat, BitVec.toNat_and,
    show (0x7fffffff#64).toNat = 2^31-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem exp_up (x : W64) : x >>> 23 &&& 255#64 = up ((lo x &&& 0x7fffffff#32) >>> 23) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, BitVec.toNat_ushiftRight, Fmodf.and_low, lo_toNat, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, show (255#64).toNat = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  omega

theorem frac_up (x : W64) :
    x &&& 0x7fffff#64 = BitVec.setWidth 64 ((lo x &&& 0x7fffffff#32) &&& 0x7fffff#32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Fmodf.and_fraction, Fmodf.and_low, lo_toNat, BitVec.toNat_and,
    show (0x7fffff#64).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem up_zero (a : W) : (up a == 0#64) = (a == 0#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_up]
  rfl

theorem sig_fst (x : W64) :
    (bif x >>> 23 &&& 255#64 == 0#64 then x &&& 0x7fffff#64
      else (x &&& 0x7fffff#64) + 0x800000#64) = (sig (lo x &&& 0x7fffffff#32)).1 := by
  rw [exp_up, up_zero, frac_up]
  unfold sig bne
  cases (lo x &&& 0x7fffffff#32) >>> 23 == 0#32 <;> rfl

theorem sig_snd (x : W64) :
    (bif x >>> 23 &&& 255#64 == 0#64 then 0#32 else lo (x >>> 23 &&& 255#64) - 1#32) =
      (sig (lo x &&& 0x7fffffff#32)).2 := by
  rw [exp_up, up_zero, lo_up]
  unfold sig bne
  cases e : (lo x &&& 0x7fffffff#32) >>> 23 == 0#32
  · rfl
  · exact (eq_of_beq e).symm

theorem Loop.enter {c : W} (h : Loop x y m n k j (k / 40#32)) (l : BitVec.ult k 40#32 = false)
    (hc : c = k / 40#32) : 0#32 - c ≠ 0#32 ∧ Loop x y m n k j (0#32 - (0#32 - c)) := by
  subst hc
  have e : 0#32 - (0#32 - k / 40#32) = k / 40#32 := by simp
  rw [e]
  refine ⟨fun z => ?_, h⟩
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at l
  have q : (k / 40#32).toNat = 0 := by rw [← e, z]; rfl
  rw [show (40#32).toNat = 40 from rfl] at l
  rw [BitVec.toNat_udiv, show (40#32).toNat = 40 from rfl] at q
  omega

theorem Loop.none (h : Loop x y m n k j (k / 40#32)) (l : BitVec.ult k 40#32 = true) :
    Loop x y m n k j 0#32 := by
  have : k / 40#32 = 0#32 := by
    rw [BitVec.ult_eq_decide, decide_eq_true_iff] at l
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv]
    exact Nat.div_eq_of_lt l
  exact this ▸ h

theorem Loop.last_step (h : Loop x y m n k j (0#32 - c)) (e : c = 0xffffffff#32) :
    Loop x y ((m <<< 40) % n) n k j 0#32 := h.next (by rw [e]; rfl)

theorem Loop.step (h : Loop x y m n k j (0#32 - c)) (c0 : c ≠ 0#32) (e : c ≠ 0xffffffff#32) :
    c + 1#32 ≠ 0#32 ∧ Loop x y ((m <<< 40) % n) n k j (0#32 - (c + 1#32)) ∧
      (0#32 - (c + 1#32)).toNat < (0#32 - c).toNat := by
  have l := c.isLt
  have p : c.toNat ≠ 0 := fun z => c0 (BitVec.eq_of_toNat_eq z)
  have q : c.toNat ≠ 0xffffffff := fun z => e (BitVec.eq_of_toNat_eq z)
  have t : (c + 1#32).toNat = c.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
  have t1 : (0#32 - c).toNat = 2^32 - c.toNat := by
    rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]; omega
  have t2 : (0#32 - (c + 1#32)).toNat = 2^32 - (c.toNat + 1) := by
    rw [BitVec.toNat_sub, t, show (0#32).toNat = 0 from rfl]; omega
  refine ⟨fun z => ?_, h.next (by omega), by omega⟩
  rw [z] at t
  exact absurd t (by simp)

/-- The conversion and the sign, for the last remainder `t`. -/
theorem Loop.last (h : Loop x y m n k j 0#32) {s : Nat} {t : W64} (hs : s = (k % 40#32).toNat)
    (ht : t = (m <<< s) % n) :
    isNaN32 (d2f (dmul (up (j + 874#32) <<< 52) (u64d t))) = false ∧
      d2f (dmul (up (j + 874#32) <<< 52) (u64d t)) ||| x &&& 0x80000000#32 =
        as_if_fmodf_cr x y := by
  subst hs ht
  rw [dmul_comm]
  exact ⟨Places.fmodf_result (h.mod_lt _) h.low, h.done.symm⟩

/-- The machines divide a double word whose high half is zero. -/
theorem rem_eq (a : W64) (h : n ≠ 0#64) : Tr.rem.eval 0#64 a n = a % n := by
  apply BitVec.eq_of_toNat_eq
  rw [Div128.rem_high h, BitVec.toNat_umod]

theorem msub_eq (a : W64) (h : n ≠ 0#64) : a - Tr.quot.eval 0#64 a n * n = a % n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod]
  exact Div128.msub_toNat h

/-- `cvtsi2sd` of the low half, for a number below `2^31`. -/
theorem i32d_eq {t : W64} (h : t.toNat < 2^31) : i32d (lo t) = u64d t := by
  have e : (lo t).toNat = t.toNat := by rw [lo_toNat]; omega
  unfold i32d u64d
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), e]

theorem shift_x86 (k : W) :
    (k - (k / 40#32) <<< 3 * 5#32).toNat % 64 = (k % 40#32).toNat := by
  have l := k.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_umod,
    BitVec.toNat_udiv, Nat.shiftLeft_eq, show (40#32).toNat = 40 from rfl,
    show (5#32).toNat = 5 from rfl]
  omega

theorem shift_arm (k : W) : (k - k / 40#32 * 40#32).toNat % 64 = (k % 40#32).toNat := by
  have l := k.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_udiv,
    show (40#32).toNat = 40 from rfl]
  omega

theorem shift_mod64 (k : W) : (k % 40#32).toNat % 64 = (k % 40#32).toNat := by
  rw [BitVec.toNat_umod, show (40#32).toNat = 40 from rfl]
  omega

/-! The special cases -/

theorem first_case (h : (BitVec.ult (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32) &&
    BitVec.ule (y &&& 0x7fffffff#32) 0x7f800000#32) = true) : as_if_fmodf_cr x y = x := by
  unfold as_if_fmodf_cr
  dsimp only
  rw [h, Bool.cond_true]

theorem second_case (h : (BitVec.ult (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32) &&
      BitVec.ule (y &&& 0x7fffffff#32) 0x7f800000#32) = false)
    (g : ((BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) ||
      BitVec.ult 0x7f800000#32 (y &&& 0x7fffffff#32)) || (y &&& 0x7fffffff#32 == 0#32)) = true) :
    as_if_fmodf_cr x y = fdiv (fmul x y) (fmul x y) := by
  unfold as_if_fmodf_cr
  dsimp only
  rw [h, g, Bool.cond_false, Bool.cond_true]

theorem mag_lt (x : W) : (x &&& 0x7fffffff#32).toNat < 2^31 := by
  rw [Fmodf.and_low]; exact Nat.mod_lt _ (by decide)

theorem byte_and (v : W64) (p q : Bool) :
    ((v &&& 0xffffffffffffff00#64 ||| bit64 p) &&& 255#64 &&& bit64 q == 0#64) = !(p && q) := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show 0xffffffffffffff00#64 &&& 255#64 = 0#64 from rfl, BitVec.and_zero, BitVec.zero_or]
  cases p <;> cases q <;> rfl

theorem byte_or (w : W) (p q : Bool) :
    ((up (w &&& 0xffffff00#32) ||| bit64 p) &&& 255#64 ||| bit64 q == 1#64) = (p || q) := by
  rw [BitVec.and_or_distrib_right, show up (w &&& 0xffffff00#32) = up w &&& 0xffffff00#64 from
    BitVec.setWidth_and, BitVec.and_assoc, show 0xffffff00#64 &&& 255#64 = 0#64 from rfl,
    BitVec.and_zero, BitVec.zero_or]
  cases p <;> cases q <;> rfl

theorem ult_mag (a b : W) : BitVec.ult (up a) (up b) = BitVec.ult a b := by
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, toNat_up, toNat_up]

theorem ule_inf (b : W) : BitVec.ult (up b) 0x7f800001#64 = BitVec.ule b 0x7f800000#32 := by
  rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, toNat_up, Bool.eq_iff_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  exact Nat.lt_succ_iff

theorem inf_ule (a : W) : (!BitVec.ult (up a) 0x7f800000#64) = BitVec.ule 0x7f800000#32 a := by
  rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, toNat_up, Bool.eq_iff_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_iff]
  exact Nat.not_lt

/-- One comparison finds a NaN and a zero. -/
theorem nan_or_zero {b : W} (h : b.toNat < 2^31) :
    BitVec.ult (b - 0x7f800001#32) 0x80800000#32 =
      (BitVec.ult 0x7f800000#32 b || b == 0#32) := by
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, Bool.eq_iff_iff, Bool.or_eq_true,
    decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_sub,
    show (0x7f800001#32).toNat = 0x7f800001 from rfl,
    show (0x80800000#32).toNat = 0x80800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl, show (0#32).toNat = 0 from rfl]
  omega

theorem nan_or_zero' (b : W) :
    BitVec.ult ((b - 0x7f800001#32) >>> 23) 257#32 =
      BitVec.ult (b - 0x7f800001#32) 0x80800000#32 := by
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, Bool.eq_iff_iff, decide_eq_true_iff,
    decide_eq_true_iff, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (257#32).toNat = 257 from rfl, show (0x80800000#32).toNat = 0x80800000 from rfl]
  omega

/-- The two comparisons with one flag of the AArch64 code. -/
theorem ccmp_inf (a : W) (p : Bool) :
    ((!(!p) || !BitVec.ult (up a) 0x7f7fffff#64) && !(!p && up a == 0x7f7fffff#64)) =
      (BitVec.ule 0x7f800000#32 a || p) := by
  cases p
  · rw [Bool.eq_iff_iff]
    simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_and, Bool.or_false,
      Bool.and_eq_true, Bool.not_eq_true', BitVec.ult_eq_decide, BitVec.ule_eq_decide, toNat_up,
      decide_eq_true_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    rw [show (0x7f7fffff#64).toNat = 0x7f7fffff from rfl,
      show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    omega
  · simp

/-! The conditions and the ends as `machine_goal` shows them, for `x` and `y` in 64 bits -/

section
variable (x y : W64)

theorem x86_first (v : W64) :
    ((v &&& 0xffffffffffffff00#64 |||
          bit64 (BitVec.ult (x &&& 0x7fffffff#64) (y &&& 0x7fffffff#64))) &&& 255#64 &&&
        bit64 (BitVec.ult (y &&& 0x7fffffff#64) 0x7f800001#64) == 0#64) =
      !(BitVec.ult (lo x &&& 0x7fffffff#32) (lo y &&& 0x7fffffff#32) &&
        BitVec.ule (lo y &&& 0x7fffffff#32) 0x7f800000#32) := by
  rw [byte_and, mag_up x, mag_up y, ult_mag, ule_inf]

theorem x86_second :
    ((up ((lo y &&& 0x7fffffff#32) - 0x7f800001#32 &&& 0xffffff00#32) |||
          bit64 (BitVec.ult ((lo y &&& 0x7fffffff#32) - 0x7f800001#32) 0x80800000#32)) &&&
          255#64 |||
        bit64 (!BitVec.ult (x &&& 0x7fffffff#64) 0x7f800000#64) == 1#64) =
      ((BitVec.ule 0x7f800000#32 (lo x &&& 0x7fffffff#32) ||
        BitVec.ult 0x7f800000#32 (lo y &&& 0x7fffffff#32)) ||
          (lo y &&& 0x7fffffff#32 == 0#32)) := by
  rw [byte_or, mag_up x, inf_ule, nan_or_zero (mag_lt _), Bool.or_comm, Bool.or_assoc]

theorem arm_first :
    (!BitVec.ult (y &&& 0x7fffffff#64) 0x7f800001#64 ||
        !BitVec.ult (x &&& 0x7fffffff#64) (y &&& 0x7fffffff#64)) =
      !(BitVec.ult (lo x &&& 0x7fffffff#32) (lo y &&& 0x7fffffff#32) &&
        BitVec.ule (lo y &&& 0x7fffffff#32) 0x7f800000#32) := by
  rw [mag_up x, mag_up y, ult_mag, ule_inf, Bool.not_and, Bool.or_comm]

theorem arm_second {b : Bool}
    (h : b = !BitVec.ult (((lo y &&& 0x7fffffff#32) - 0x7f800001#32) >>> 23) 257#32) :
    ((!b || !BitVec.ult (x &&& 0x7fffffff#64) 0x7f7fffff#64) &&
        !(b && x &&& 0x7fffffff#64 == 0x7f7fffff#64)) =
      ((BitVec.ule 0x7f800000#32 (lo x &&& 0x7fffffff#32) ||
        BitVec.ult 0x7f800000#32 (lo y &&& 0x7fffffff#32)) ||
          (lo y &&& 0x7fffffff#32 == 0#32)) := by
  rw [h, mag_up x, ccmp_inf, nan_or_zero', nan_or_zero (mag_lt _), Bool.or_assoc]

end

/-- The end of the x86-64 code, where the sign goes to a number in a register for floats. -/
theorem Loop.x86_last (h : Loop x y m n k j 0#32) {s : Nat} (hs : s = (k % 40#32).toNat) {u : W64}
    (e : Tag.s.Same u (up (d2f (dmul (up (j + 874#32) <<< 52)
      (i32d (lo (Tr.rem.eval 0#64 (m <<< s) n))))))) :
    lo u ||| x &&& 0x80000000#32 = as_if_fmodf_cr x y := by
  rw [rem_eq _ h.ne, i32d_eq (Nat.lt_trans (h.mod_lt _) (by decide))] at e
  obtain ⟨num, out⟩ := h.last hs rfl
  rcases e with e | ⟨_, e⟩
  · rw [e, lo_up, out]
  · rw [lo_up, num] at e
    exact absurd e (by decide)

theorem Loop.arm_last (h : Loop x y m n k j 0#32) {s : Nat} (hs : s = (k % 40#32).toNat) :
    let w := d2f (dmul (up (j + 874#32) <<< 52)
      ((Un.u2d 64).eval (m <<< s - Tr.quot.eval 0#64 (m <<< s) n * n)))
    isNaN32 w = false ∧ x &&& 0x80000000#32 ||| w = as_if_fmodf_cr x y := by
  intro w
  have e : w = d2f (dmul (up (j + 874#32) <<< 52) (u64d ((m <<< s) % n))) := by
    rw [← msub_eq _ h.ne]
    rfl
  rw [e, BitVec.or_comm]
  exact h.last hs rfl

theorem Loop.div_ok (h : Loop x y m n k j c) : bit64 (!(n == 0#64)) ≠ 0#64 := by
  rw [beq_eq_false_iff_ne.mpr h.ne]
  decide

theorem count_x86 {k : W} (h : BitVec.ult k 40#32 = false) :
    (bif BitVec.ult (k / 40#32) 2#32 then 1#32 else k / 40#32) = k / 40#32 := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, show (40#32).toNat = 40 from rfl] at h
  rw [BitVec.ult_eq_decide]
  by_cases c : (k / 40#32).toNat < (2#32).toNat
  · rw [decide_eq_true c, Bool.cond_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, show (2#32).toNat = 2 from rfl, show (40#32).toNat = 40 from rfl] at c
    rw [BitVec.toNat_udiv, show (1#32).toNat = 1 from rfl, show (40#32).toNat = 40 from rfl]
    omega
  · rw [decide_eq_false c, Bool.cond_false]

theorem count_arm {k : W} (h : BitVec.ult k 40#32 = false) :
    (bif !(k / 40#32 == 0#32) && !(k / 40#32 == 1#32) then k / 40#32 else 1#32) = k / 40#32 := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, show (40#32).toNat = 40 from rfl] at h
  cases c : k / 40#32 == 1#32
  · have : (k / 40#32 == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_udiv, show (0#32).toNat = 0 from rfl,
        show (40#32).toNat = 40 from rfl] at this
      omega
    rw [this]; rfl
  · rw [Bool.not_true, Bool.and_false, Bool.cond_false, eq_of_beq c]

/-- `adds w13, w13, #1` carries for the last step only. -/
theorem carry_arm (c : W) :
    BitVec.ult (up c + 1#64) 0x100000000#64 = !(c == 0xffffffff#32) := by
  have l := c.isLt
  rw [BitVec.ult_eq_decide, Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add, toNat_up,
    show (1#64).toNat = 1 from rfl, show (0x100000000#64).toNat = 2^32 from rfl,
    show (0xffffffff#32).toNat = 2^32-1 from rfl]
  omega

end AsIf.Machine.Math64.Fmodf
