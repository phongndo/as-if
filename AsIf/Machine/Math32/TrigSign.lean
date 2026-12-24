import AsIf.Machine.Math32.Cases
import AsIf.MathCore.Source

/-!
The sign of a constant factor. The compiler writes `x - 0.5 * k` as `x + k * -0.5`, and the pair
`-(2 * q)` as `q * -2`. The first two are equal for all words. The second two differ in the sign bit
of a NaN, which `asif_df_add` does not see.
-/

namespace AsIf.Machine.TrigSign

open AsIf.MathCore

/-! ### Constant factors -/

theorem half_right (k x : W) :
    fadd x (fmul k 0xbf000000#32) = fsub x (fmul k 0x3f000000#32) := by
  rw [show fmul k 0xbf000000#32 = fnmul k 0x3f000000#32 by rw [← fmul_fneg_right]; rfl]
  exact fadd_product_2 ..

theorem half_left (k x : W) :
    fadd (fmul k 0xbf000000#32) x = fsub x (fmul k 0x3f000000#32) :=
  (fadd_comm ..).trans (half_right ..)

/-- `asif_df_add` sees only the numbers of its second argument. -/
theorem add_see {r p q : DF} (h : see32 p.hi = see32 q.hi) (l : see32 p.lo = see32 q.lo) :
    asif_df_add r p = asif_df_add r q := by
  have h1 (x : W) : fadd x p.hi = fadd x q.hi := (fadd_see32 x h).2
  have l1 (x : W) : fadd x p.lo = fadd x q.lo := (fadd_see32 x l).2
  have h2 (x : W) : fsub p.hi x = fsub q.hi x := (fadd_see32 (fneg x) h).1
  have l2 (x : W) : fsub p.lo x = fsub q.lo x := (fadd_see32 (fneg x) l).1
  unfold asif_df_add asif_df_2sum
  simp only [h1, l1, h2, l2]

theorem twice_see (x : W) :
    see32 (fmul x 0xc0000000#32) = see32 (fneg (fmul x 0x40000000#32)) := by
  rw [show fmul x 0xc0000000#32 = fmul (fneg x) 0x40000000#32 by
    rw [fmul_fneg_left, ← fmul_fneg_right]; rfl]
  exact see32_fmul_fneg x _

theorem minus_twice (r : DF) (x y : W) :
    asif_df_add r ⟨fmul x 0xc0000000#32, fmul y 0xc0000000#32⟩ =
      asif_df_add r ⟨fneg (fmul x 0x40000000#32), fneg (fmul y 0x40000000#32)⟩ :=
  add_see (twice_see x) (twice_see y)

/-! ### The sign bit

`as_if_sinpif_cr` and `as_if_tanpif_cr` change the sign if bit 1 of the quarter turn `k` is set. The
binaries shift that bit to the sign, `k <<< 30`, and add an exponent where C has an exclusive or. -/

theorem and_xor (x y m : W) : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem bit_toNat (x : W) (k : Nat) : (x >>> k &&& 1#32).toNat = x.toNat / 2^k % 2^1 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem sign_toNat (x : W) : (x &&& 0x80000000#32).toNat = x.toNat / 2^31 * 2^31 := by
  have h : up (x &&& 0x80000000#32) = up (x >>> 31 &&& 1#32) <<< 31 :=
    Word32.place_and (m := 0x80000000) x 31 (by decide)
  have := congrArg BitVec.toNat h
  have l := x.isLt
  rw [toNat_up, BitVec.toNat_shiftLeft, toNat_up, bit_toNat, Nat.shiftLeft_eq] at this
  omega

theorem sign_two (x : W) : x &&& 0x80000000#32 = 0#32 ∨ x &&& 0x80000000#32 = 0x80000000#32 := by
  have h := sign_toNat x
  have l := x.isLt
  by_cases k : x.toNat < 2^31
  · exact .inl (BitVec.eq_of_toNat_eq (h.trans (by show _ = 0; omega)))
  · exact .inr (BitVec.eq_of_toNat_eq (h.trans (by show _ = 2^31; omega)))

theorem shl30_toNat (k : W) : (k <<< 30).toNat = k.toNat % 4 * 2^30 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem two_toNat (k : W) : (k &&& 2#32).toNat = k.toNat / 2 % 2 * 2 := by
  have h : up (k &&& 2#32) = up (k >>> 1 &&& 1#32) <<< 1 :=
    Word32.place_and (m := 2) k 1 (by decide)
  have := congrArg BitVec.toNat h
  rw [toNat_up, BitVec.toNat_shiftLeft, toNat_up, bit_toNat, Nat.shiftLeft_eq] at this
  omega

theorem turn30 (k : W) :
    k <<< 30 &&& 0x80000000#32 = cond (k &&& 2#32 == 0#32) 0#32 0x80000000#32 := by
  have a := (sign_toNat (k <<< 30)).trans (by rw [shl30_toNat])
  have b := two_toNat k
  cases e : k &&& 2#32 == 0#32 with
  | true =>
    have z := b.symm.trans (congrArg BitVec.toNat (eq_of_beq e))
    rw [show (0#32).toNat = 0 from rfl] at z
    exact BitVec.eq_of_toNat_eq (a.trans (by show _ = 0; omega))
  | false =>
    have z : k.toNat / 2 % 2 * 2 ≠ 0 := fun z =>
      beq_eq_false_iff_ne.mp e (BitVec.eq_of_toNat_eq (b.trans z))
    exact BitVec.eq_of_toNat_eq (a.trans (by show _ = 2^31; omega))

theorem flip_right (x k : W) : (x ^^^ k <<< 30) &&& 0x80000000#32 =
    cond (k &&& 2#32 == 0#32) (x &&& 0x80000000#32) (fneg (x &&& 0x80000000#32)) := by
  rw [and_xor, turn30]
  cases k &&& 2#32 == 0#32 with
  | true => exact BitVec.xor_zero
  | false => rfl

theorem flip_left (x k : W) : (k <<< 30 ^^^ x) &&& 0x80000000#32 =
    cond (k &&& 2#32 == 0#32) (x &&& 0x80000000#32) (fneg (x &&& 0x80000000#32)) := by
  rw [BitVec.xor_comm, flip_right]

/-- For an even `k` the shift has no other bit. -/
theorem even30 {k : W} (h : (k &&& 1#32 == 0#32) = true) :
    k <<< 30 = cond (k &&& 2#32 == 0#32) 0#32 0x80000000#32 := by
  have o : (k &&& 1#32).toNat = k.toNat % 2^1 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have z := o.symm.trans (congrArg BitVec.toNat (eq_of_beq h))
  rw [show (0#32).toNat = 0 from rfl] at z
  rw [← turn30]
  exact BitVec.eq_of_toNat_eq (by rw [sign_toNat, shl30_toNat]; omega)

theorem even_right {k : W} (s : W) (h : (k &&& 1#32 == 0#32) = true) :
    s ^^^ k <<< 30 = cond (k &&& 2#32 == 0#32) s (fneg s) := by
  rw [even30 h]
  cases k &&& 2#32 == 0#32 with
  | true => exact BitVec.xor_zero
  | false => rfl

theorem even_left {k : W} (s : W) (h : (k &&& 1#32 == 0#32) = true) :
    k <<< 30 ^^^ s = cond (k &&& 2#32 == 0#32) s (fneg s) := by
  rw [BitVec.xor_comm, even_right s h]

theorem add_one (x : W) :
    (x &&& 0x80000000#32) + 0x3f800000#32 = x &&& 0x80000000#32 ^^^ 0x3f800000#32 := by
  rcases sign_two x with e | e <;> rw [e] <;> rfl

theorem add_minus_one (x : W) :
    fneg (x &&& 0x80000000#32) + 0x3f800000#32 = fneg (x &&& 0x80000000#32) ^^^ 0x3f800000#32 := by
  rcases sign_two x with e | e <;> rw [e] <;> rfl

theorem add_inf (x : W) :
    (x &&& 0x80000000#32) + 0x7f800000#32 = x &&& 0x80000000#32 ^^^ 0x7f800000#32 := by
  rcases sign_two x with e | e <;> rw [e] <;> rfl

theorem add_minus_inf (x : W) :
    fneg (x &&& 0x80000000#32) + 0x7f800000#32 = fneg (x &&& 0x80000000#32) ^^^ 0x7f800000#32 := by
  rcases sign_two x with e | e <;> rw [e] <;> rfl

/-- One order for the comparison of a sign with a bit at its place. -/
theorem sign_beq (a y : W) :
    (y &&& 0x80000000#32 == a <<< 31) = (a <<< 31 == y &&& 0x80000000#32) := BEq.comm

/-- The address of one of two constants on x86-64, by a test. -/
theorem two_places (p : Bool) (c : Nat) : bit64 p <<< 2 + BitVec.ofNat 64 c =
    cond p (BitVec.ofNat 64 (c + 4)) (BitVec.ofNat 64 c) := by
  cases p with
  | false =>
    rw [show bit64 false <<< 2 = 0#64 from rfl, BitVec.zero_add]; rfl
  | true =>
    rw [show bit64 true <<< 2 = BitVec.ofNat 64 4 from rfl, Nat.add_comm c 4, BitVec.ofNat_add]; rfl

end AsIf.Machine.TrigSign
