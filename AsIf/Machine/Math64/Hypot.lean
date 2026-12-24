import AsIf.Machine.Arith
import AsIf.Machine.Places
import AsIf.Machine.Float
import AsIf.Machine.InRom
import AsIf.Machine.Lift
import AsIf.Machine.Math64.Bisect
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.TrigReduce
import AsIf.Math64.Source.Hypot
import AsIf.Math64.Source.Hypotf

/-!
The contracts of the functions behind `hypot`, for any registers, and what their proofs on both
machines share. That of `as_if_hypot_cr` is `binary'` in `Public.lean`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_hypot_guess(m, n, d, g)` for two significands and the distance of their exponents. -/
def hypot_guess (c : Call) : Callee where
  call := c
  pre
    | [m, n, d, _] => 1 ≤ m.toNat ∧ m.toNat < 2^53 ∧ n.toNat < 2^53 ∧ d.toNat ≤ 26
    | _ => False
  f
    | 0, [m, n, d, g] => asif_m64_hypot_guess m n d g
    | _, _ => 0#64

/-- `asif_m64_hypot_search(t)`, with the halves of `t.p`. -/
def hypot_search (c : Call) : Callee where
  call := c
  pre
    | [_, _, _, g] => g.toNat ≤ 1
    | _ => False
  f
    | 0, [l, h, r, g] => asif_m64_hypot_search ⟨h ++ l, r, g⟩
    | _, _ => 0#64

/-- `as_if_hypotf_cr(x, y)`, with binary32 words in the low halves and no condition on them. -/
def hypotf_cr (c : Call) : Callee where
  call := c
  f
    | 0, [x, y] => up (as_if_hypotf_cr (lo x) (lo y))
    | _, _ => 0#64

namespace Hypot

/-! ### The guess -/

/-- The test of the x86 code: `a` is not below the number `c`, also if `a` is a NaN. -/
theorem not_below (a : W64) {c : W64} (h : 0 < Ordered.word Float64.F c.toNat) :
    (!dle a c || !(dlt c a || dlt a c)) = !dlt a c := by
  have key : ∀ x w : Nat, 0 < w → (!decide (0 < x ∧ x ≤ w) || !(decide (0 < w ∧ w < x) ||
      decide (0 < x ∧ x < w))) = !decide (0 < x ∧ x < w) := by
    intro x w p
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  exact key (Ordered.word Float64.F a.toNat) (Ordered.word Float64.F c.toNat) h

theorem shift_sub (d : W64) : (1023#64 - d) <<< 52 = 0x3ff0000000000000#64 - d <<< 52 := by
  have := d.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (1023#64).toNat = 1023 from rfl,
    show (0x3ff0000000000000#64).toNat = 1023 * 2^52 from rfl]
  generalize d.toNat = n at *
  omega

theorem shift_add (r g : W64) :
    r - (0x432#64 + g) <<< 52 = r - g <<< 52 - 0x4320000000000000#64 := by
  have := g.isLt
  have := r.isLt
  have e : (0x432#64 + g) <<< 52 = g <<< 52 + 0x4320000000000000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (0x432#64).toNat = 0x432 from rfl,
      show (0x4320000000000000#64).toNat = 0x432 * 2^52 from rfl]
    generalize g.toNat = n at *
    omega
  rw [e]
  generalize g <<< 52 = a
  generalize 0x4320000000000000#64 = b
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- The root of `a^2 + b^2` with one correction, with the operands in the order of the machines. -/
def root (a b : W64) : W64 :=
  let s := dadd (dmul a a) (dmul b b)
  dadd (dsqrt s) (dmul (ddiv 0x3fe0000000000000#64 (dsqrt s))
    (dadd (dfma (dneg (dsqrt s)) (dsqrt s) s)
      (dadd (dadd (dfma a a (dneg (dmul a a))) (dfma b b (dneg (dmul b b))))
        (dadd (dmul b b) (dsub (dmul a a) s)))))

theorem root_eq (m n d : W64) :
    Places.hypotRoot m n d = root (u64d m) (dmul (u64d n) (0x3ff0000000000000#64 - d <<< 52)) := by
  unfold Places.hypotRoot root
  dsimp only
  rw [shift_sub, dadd_comm (dsub _ _) (dmul _ _), dadd_comm (dadd (dmul _ _) (dsub _ _)),
    dmul_comm (dadd _ _)]

/-- The guess, and the conditions for reading its bits. -/
theorem guess_eq {m n d g : W64} (h : 1 ≤ m.toNat ∧ m.toNat < 2^53 ∧ n.toNat < 2^53 ∧
    d.toNat ≤ 26) :
    let r := root (u64d m) (dmul (u64d n) (0x3ff0000000000000#64 - d <<< 52))
    isNaN64 r = false ∧ isNaN64 (dadd r 0x4330000000000000#64) = false ∧
      asif_m64_hypot_guess m n d g = cond (dlt r 0x4330000000000000#64)
        (dadd r 0x4330000000000000#64 - 0x4330000000000000#64)
        (r - g <<< 52 - 0x4320000000000000#64) := by
  have k := Places.hypot_guess h.1 h.2.1 h.2.2.1 h.2.2.2
  have e := Places.hypot_guess_eq m n d g
  rw [shift_add, root_eq] at e
  rw [root_eq] at k
  exact ⟨k.1, k.2, e⟩

theorem guess_below {m n d g r : W64} (h : asif_m64_hypot_guess m n d g =
    cond (dlt r 0x4330000000000000#64) (dadd r 0x4330000000000000#64 - 0x4330000000000000#64)
      (r - g <<< 52 - 0x4320000000000000#64)) (c : dlt r 0x4330000000000000#64 = true) :
    dadd r 0x4330000000000000#64 - 0x4330000000000000#64 = asif_m64_hypot_guess m n d g := by
  rw [h, c, Bool.cond_true]
theorem guess_above {m n d g r : W64} (h : asif_m64_hypot_guess m n d g =
    cond (dlt r 0x4330000000000000#64) (dadd r 0x4330000000000000#64 - 0x4330000000000000#64)
      (r - g <<< 52 - 0x4320000000000000#64)) (c : dlt r 0x4330000000000000#64 = false) :
    r - g <<< 52 - 0x4320000000000000#64 = asif_m64_hypot_guess m n d g := by
  rw [h, c, Bool.cond_false]

/-! ### The test of a midpoint

The square of `t = (2y - 1) * 2^g` is compared with the words `h` and `l`. Both machines have the
three tests `below`, `same` and `even`. -/

def below (t l h : W64) : Bool := borrowOut (mulhu t t) h (BitVec.ult (t * t) l)
def same (t l h : W64) : Bool := mulhu t t == h && t * t == l
def even (r y : W64) : Bool := r != 0#64 || y &&& 1#64 == 0#64

/-- The odd number between `2(y-1)` and `2y`, times `2^g`. -/
def odd (y g : W64) : W64 := (2#64 * y - 1#64) <<< g.toNat

theorem square_wide (t : W64) :
    BitVec.setWidth 128 t * BitVec.setWidth 128 t = wide (mulhu t t) (t * t) := by
  apply BitVec.eq_of_toNat_eq
  have e := mulhu_toNat t t
  have h := t.isLt
  have k : t.toNat * t.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' h h
  rw [BitVec.toNat_mul, wide_toNat, BitVec.toNat_setWidth, BitVec.toNat_mul, e,
    Nat.mod_eq_of_lt (show t.toNat < 2^128 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem above_eq (l h r g y : W64) : (asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) =
    (below (odd y g) l h || (same (odd y g) l h && even r y)) := by
  have b : ∀ c : Bool, (bit c != 0) = c := by decide
  unfold asif_m64_hypot_above below same even odd
  dsimp only
  rw [b, square_wide, show h ++ l = wide h l from rfl, wide_ult, wide_beq]

theorem search_done (t : Sradicand) :
    (Bisect.search (fun y => asif_m64_hypot_above t y != 0) 54).1 = asif_m64_hypot_search t := by
  unfold Bisect.search asif_m64_hypot_search
  generalize 54 = n
  rfl

/-! The step of the loop on each way through the tests. -/

variable {l h r g y b : W64}

theorem below_true {c : Bool} (e : (!c) = false) : c = true := by
  rwa [Bool.not_eq_false'] at e
theorem below_false {c : Bool} (e : (!c) = true) : c = false := by
  rwa [Bool.not_eq_true'] at e

theorem step_below (e : (!below (odd (y + b) g) l h) = false) :
    y + b = cond (asif_m64_hypot_above ⟨h ++ l, r, g⟩ (y + b) != 0) (y + b) y := by
  rw [above_eq, below_true e, Bool.true_or, Bool.cond_true]
theorem step_apart (e : (!below (odd (y + b) g) l h) = true)
    (f : same (odd (y + b) g) l h = false) :
    y = cond (asif_m64_hypot_above ⟨h ++ l, r, g⟩ (y + b) != 0) (y + b) y := by
  rw [above_eq, below_false e, f, Bool.false_and, Bool.false_or, Bool.cond_false]
theorem step_odd (e : (!below (odd (y + b) g) l h) = true) (f : even r (y + b) = false) :
    y = cond (asif_m64_hypot_above ⟨h ++ l, r, g⟩ (y + b) != 0) (y + b) y := by
  rw [above_eq, below_false e, f, Bool.and_false, Bool.false_or, Bool.cond_false]
theorem step_even (f : same (odd (y + b) g) l h = true) (k : even r (y + b) = true) :
    y + b = cond (asif_m64_hypot_above ⟨h ++ l, r, g⟩ (y + b) != 0) (y + b) y := by
  rw [above_eq, f, k, Bool.and_true, Bool.or_true, Bool.cond_true]

/-! The tests as the two machines make them. -/

theorem and_one_beq (x : W64) : (x &&& 1#64 == 0#64) = !x.getLsbD 0 := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.not_eq_true', ← BitVec.toNat_inj, BitVec.toNat_and,
    show (1#64).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.getLsbD,
    Nat.testBit_zero, decide_eq_false_iff_not, show (0#64).toNat = 0 from rfl]
  omega

theorem small_shift (g : W64) (hg : g.toNat ≤ 1) :
    (Bi.and.eval ((Un.zext 32).eval g) 63#64).toNat % 64 = g.toNat := by
  have : (Un.zext 32).eval g = g := by
    show (g.setWidth 32).setWidth 64 = g
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [this]
  show (g &&& 63#64).toNat % 64 = _
  rw [BitVec.toNat_and, show (63#64).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem odd_x86 (hg : g.toNat ≤ 1) (y b : W64) :
    Bi.shl.eval (Bi.shl.eval (Bi.add.eval y b) 1#64 + 0xffffffffffffffff#64)
      (Bi.and.eval ((Un.zext 32).eval g) 63#64) = odd (y + b) g := by
  rw [Bisect.twice_pred, BitVec.add_comm b y]
  show (2#64 * (y + b) - 1#64) <<< ((Bi.and.eval ((Un.zext 32).eval g) 63#64).toNat % 64) = _
  rw [small_shift g hg]
  rfl
theorem odd_arm (hg : g.toNat ≤ 1) (y b : W64) :
    Bi.shl.eval (Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64) g = odd (y + b) g := by
  rw [Bisect.twice_pred]
  show (2#64 * (y + b) - 1#64) <<< (g.toNat % 64) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem below_x86 (t l h : W64) : (Tr.borrow.eval (Bi.mulhu.eval t t) h
    (Bi.ult.eval (Bi.mul.eval t t) l) == 0#64) = !below t l h := by
  rw [show Bi.ult.eval (Bi.mul.eval t t) l = bit64 (BitVec.ult (t * t) l) from rfl, borrow_bit,
    Bisect.beq_bit]
  rfl

theorem carry_not (a h : W64) (k : Bool) :
    carryOut a (h ^^^ 0xffffffffffffffff#64) (!k) = !borrowOut a h k := by
  have e : (h ^^^ 0xffffffffffffffff#64).toNat = 2^64 - 1 - h.toNat := by
    rw [show h ^^^ 0xffffffffffffffff#64 = ~~~h from BitVec.xor_allOnes, BitVec.toNat_not]
  have := a.isLt
  have := h.isLt
  unfold carryOut borrowOut
  rw [e, ← decide_not, decide_eq_decide]
  cases k <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem below_arm (t l h : W64) : (Bi.eq.eval (Tr.carry.eval (Bi.mulhu.eval t t)
    (Bi.xor.eval h 0xffffffffffffffff#64)
    (Bi.xor.eval (Bi.ult.eval (Bi.mul.eval t t) l) 1#64)) 0#64 == 0#64) = !below t l h := by
  have e : ∀ c : Bool, bit64 c ^^^ 1#64 = bit64 !c := by decide
  rw [show Bi.xor.eval (Bi.ult.eval (Bi.mul.eval t t) l) 1#64 =
    bit64 (BitVec.ult (t * t) l) ^^^ 1#64 from rfl, e, carry_bit]
  show (bit64 (bit64 _ == 0#64) == 0#64) = _
  rw [Bisect.beq_bit, Bisect.beq_bit, Bool.not_not]
  exact carry_not _ _ _

theorem same_x86 (t l h : W64) : (Bi.xor.eval (Bi.eq.eval (Bi.or.eval
    (Bi.xor.eval (Bi.mulhu.eval t t) h) (Bi.xor.eval (Bi.mul.eval t t) l)) 0#64) 1#64 == 0#64) =
      same t l h := by
  have e : ∀ c : Bool, (bit64 c ^^^ 1#64 == 0#64) = c := by decide
  show (bit64 ((mulhu t t ^^^ h) ||| (t * t ^^^ l) == 0#64) ^^^ 1#64 == 0#64) = _
  rw [e, Bool.eq_iff_iff, beq_iff_eq, same, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem same_arm (t l h : W64) : (Bi.eq.eval (Tr.sel.eval (Bi.eq.eval (Bi.mulhu.eval t t) h)
    (Bi.eq.eval (Bi.mul.eval t t) l) 0#64) 0#64 == 0#64) = same t l h := by
  have e : ∀ c d : Bool, (bit64 (cond (bit64 c == 0#64) 0#64 (bit64 d) == 0#64) == 0#64) =
    (c && d) := by decide
  exact e (mulhu t t == h) (t * t == l)

theorem even_bit (x : W64) : (Bi.eq.eval (Bi.and.eval x 1#64) 0#64 == 0#64) = x.getLsbD 0 := by
  show (bit64 (x &&& 1#64 == 0#64) == 0#64) = _
  rw [Bisect.beq_bit, and_one_beq, Bool.not_not]

theorem zext_bit (w : Nat) (hw : 0 < w) (x : W64) :
    ((Un.zext w).eval x).getLsbD 0 = x.getLsbD 0 := by
  show ((x.setWidth w).setWidth 64).getLsbD 0 = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (by decide),
    decide_eq_true hw, Bool.true_and, Bool.true_and]
theorem or_bit (a b : W64) : (Bi.or.eval a b).getLsbD 0 = (a.getLsbD 0 || b.getLsbD 0) :=
  BitVec.getLsbD_or
theorem and_bit (a b : W64) : (Bi.and.eval a b).getLsbD 0 = (a.getLsbD 0 && b.getLsbD 0) :=
  BitVec.getLsbD_and
theorem xor_bit (a b : W64) : (Bi.xor.eval a b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) :=
  BitVec.getLsbD_xor

theorem even_eq (r z : W64) : even r z = (!(r == 0#64) || !z.getLsbD 0) := by
  unfold even
  rw [and_one_beq]
  rfl

/-- The x86 code computes the last test in the low bytes of two registers. -/
theorem even_x86 (z w r : W64) : (Bi.eq.eval (Bi.and.eval ((Un.zext 8).eval (Bi.or.eval
    (Bi.and.eval (Bi.or.eval (Bi.and.eval ((Un.zext 32).eval z) 0xffffffffffffff00#64)
      (Bi.xor.eval ((Un.zext 8).eval ((Un.zext 32).eval z)) 255#64)) 0xffffffffffffff00#64)
    (Bi.or.eval ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval ((Un.zext 32).eval z)
        0xffffffffffffff00#64) (Bi.xor.eval ((Un.zext 8).eval ((Un.zext 32).eval z)) 255#64)))
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval w 0xffffffffffffff00#64)
        (Bi.xor.eval (Bi.eq.eval r 0#64) 1#64)))))) 1#64) 0#64 == 0#64) = even r z := by
  have m : (0xffffffffffffff00#64).getLsbD 0 = false := by decide
  have o : (255#64).getLsbD 0 = true := by decide
  have u : (1#64).getLsbD 0 = true := by decide
  have q : ∀ c : Bool, (bit64 c).getLsbD 0 = c := by decide
  rw [even_bit, even_eq, show Bi.eq.eval r 0#64 = bit64 (r == 0#64) from rfl]
  simp only [zext_bit 8 (by decide), zext_bit 32 (by decide), or_bit, and_bit, xor_bit, m, o, u, q]
  generalize (r == 0#64) = c
  generalize z.getLsbD 0 = d
  cases c <;> cases d <;> simp

theorem even_arm (y b r : W64) : (Bi.eq.eval (Bi.and.eval (Bi.or.eval (Tr.sel.eval
    (Bi.eq.eval r 0#64) 0#64 1#64)
    (Bi.xor.eval ((Un.zext 32).eval (Bi.add.eval b y)) 0xffffffff#64)) 1#64) 0#64 == 0#64) =
      even r (y + b) := by
  have o : (0xffffffff#64).getLsbD 0 = true := by decide
  have q : ∀ c : Bool, (cond (bit64 c == 0#64) 1#64 0#64).getLsbD 0 = !c := by decide
  rw [even_bit, even_eq, show Tr.sel.eval (Bi.eq.eval r 0#64) 0#64 1#64 =
    cond (bit64 (r == 0#64) == 0#64) 1#64 0#64 from rfl]
  simp only [zext_bit 32 (by decide), or_bit, xor_bit, o, q]
  rw [Bool.xor_true, show Bi.add.eval b y = y + b from BitVec.add_comm b y]

/-- AArch64 leaves the loop if the old counter is one. -/
theorem count_out (n : W64) :
    ((Bi.eq.eval n 1#64 == 0#64) = false → n + 0xffffffffffffffff#64 = 0#64) ∧
    ((Bi.eq.eval n 1#64 == 0#64) = true → n + 0xffffffffffffffff#64 ≠ 0#64) := by
  have k := Bisect.count_arm n
  rw [show Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 = bit64 (Bi.eq.eval n 1#64 == 0#64) from rfl,
    Bisect.beq_bit] at k
  exact ⟨fun c => k.2 (by rw [c]; rfl), fun c => k.1 (by rw [c]; rfl)⟩

end Hypot

end AsIf.Machine.Math64
