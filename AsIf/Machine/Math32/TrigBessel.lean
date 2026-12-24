import AsIf.Machine.Math32.TrigPayne
import AsIf.Machine.Math32.TrigRange
import AsIf.Machine.ArithSum

/-!
`asif_bessel_payne_hanek` as the machine code computes it. As in TrigPayne.lean, `form` has no loop,
and `form_eq` says that it is the definition. The other theorems are rules for the binaries: they
subtract the fraction from a quarter turn with an arithmetic shift for the borrow, put its 128 bits
together in another order, and make the scale `2^-sh` with an exclusive or.
-/

namespace AsIf.Machine.TrigBessel

open AsIf.MathCore TrigPayne TrigRange

/-- The sign bit as a word of ones is the negation of the sign bit as a number. -/
theorem sar_neg (t : W64) : t.sshiftRight 63 = 0#64 - t >>> 63 := by
  have l := t.isLt
  cases m : t.msb with
  | false =>
    have h : 2 * t.toNat < 2^64 := BitVec.msb_eq_false_iff_two_mul_lt.mp m
    rw [BitVec.sshiftRight_eq_of_msb_false m, show t >>> 63 = 0#64 from
      BitVec.eq_of_toNat_eq (by rw [shr_toNat', BitVec.toNat_ofNat]; omega)]
    rfl
  | true =>
    have h : 2^64 ≤ 2 * t.toNat := BitVec.msb_eq_true_iff_two_mul_ge.mp m
    rw [BitVec.sshiftRight_eq_of_msb_true m, show ~~~t >>> 63 = 0#64 from
      BitVec.eq_of_toNat_eq (by rw [shr_toNat', BitVec.toNat_not, BitVec.toNat_ofNat]; omega),
      show t >>> 63 = 1#64 from
      BitVec.eq_of_toNat_eq (by rw [shr_toNat', BitVec.toNat_ofNat]; omega)]
    rfl

theorem sar_sub (t b : W64) : t.sshiftRight 63 - b = 0#64 - b - t >>> 63 := by
  rw [sar_neg]
  have := t.isLt
  have := b.isLt
  have := (t >>> 63).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sub_turn (c w k : W) : 0#32 - c - w + k = k - w - c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
  rw [BitVec.add_comm _ k, BitVec.add_comm (-c) (-w), BitVec.add_assoc]

/-- The same in the last step, which has 32 bits. -/
theorem sar_low (t : W64) (w : W) :
    lo (t.sshiftRight 63) - w + 0x20000000#32 = 0x20000000#32 - w - lo (t >>> 63) := by
  rw [sar_neg, lo_sub]
  exact sub_turn (lo (t >>> 63)) w 0x20000000#32

/-! ### The first 64 bits of the fraction -/

/-- They have one form for both CPUs and the definition. -/
def top (a b c : W) : W64 := (up a <<< 34 ||| up b <<< 2) ||| up (c >>> 30)

theorem top_sum (a b : W) : up a <<< 34 + up b <<< 2 = up a <<< 34 ||| up b <<< 2 := by
  have hb := b.isLt
  have t : (up b <<< 2).toNat = b.toNat * 2^2 := by
    rw [BitVec.toNat_shiftLeft, toNat_up, Nat.shiftLeft_eq]; omega
  have u : (up a <<< 34).toNat = a.toNat % 2^30 * 2^34 := by
    rw [BitVec.toNat_shiftLeft, toNat_up, Nat.shiftLeft_eq]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_or, t, u, ← Nat.shiftLeft_eq (a.toNat % 2^30),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat * 2^2 < 2^34), Nat.shiftLeft_eq]
  omega

theorem top_or1 (a b c : W) : (up a <<< 34 ||| up b <<< 2) ||| up (c >>> 30) = top a b c :=
  rfl
theorem top_or2 (a b c : W) : up (c >>> 30) ||| (up a <<< 34 ||| up b <<< 2) = top a b c :=
  BitVec.or_comm ..
theorem top_or3 (a b c : W) : (up b <<< 2 ||| up a <<< 34) ||| up (c >>> 30) = top a b c :=
  congrArg (· ||| up (c >>> 30)) (BitVec.or_comm ..)
theorem top_or4 (a b c : W) : up (c >>> 30) ||| (up b <<< 2 ||| up a <<< 34) = top a b c :=
  (BitVec.or_comm ..).trans (top_or3 a b c)
theorem top_add1 (a b c : W) : (up a <<< 34 + up b <<< 2) ||| up (c >>> 30) = top a b c :=
  congrArg (· ||| up (c >>> 30)) (top_sum a b)
theorem top_add2 (a b c : W) : up (c >>> 30) ||| (up a <<< 34 + up b <<< 2) = top a b c :=
  (BitVec.or_comm ..).trans (top_add1 a b c)
theorem top_add3 (a b c : W) : (up b <<< 2 + up a <<< 34) ||| up (c >>> 30) = top a b c :=
  (congrArg (· ||| up (c >>> 30)) (BitVec.add_comm ..)).trans (top_add1 a b c)
theorem top_add4 (a b c : W) : up (c >>> 30) ||| (up b <<< 2 + up a <<< 34) = top a b c :=
  (BitVec.or_comm ..).trans (top_add3 a b c)

/-- The other 62 bits. -/
def bot (c d : W) : W64 := up (c &&& 0x3fffffff#32) <<< 32 ||| up d

theorem bot_or1 (c d : W) : up (c &&& 0x3fffffff#32) <<< 32 ||| up d = bot c d := rfl
theorem bot_or2 (c d : W) : up d ||| up (c &&& 0x3fffffff#32) <<< 32 = bot c d := BitVec.or_comm ..

/-- The same with the mask on the register of 64 bits. -/
theorem bot_or3 (t : W64) (d : W) : (t &&& 0x3fffffff#64) <<< 32 ||| up d = bot (lo t) d := by
  unfold bot; rw [up_lo_and_lit t _ (by decide)]
theorem bot_or4 (t : W64) (d : W) : up d ||| (t &&& 0x3fffffff#64) <<< 32 = bot (lo t) d := by
  rw [BitVec.or_comm, bot_or3]

/-! The same with the shift before the mask, also where the borrow of the middle word is known. -/

theorem shift_mask (t : W64) :
    t <<< 32 &&& 0x3fffffff00000000#64 = (t &&& 0x3fffffff#64) <<< 32 := by
  rw [BitVec.shiftLeft_and_distrib]; rfl

theorem shift_sub (k t : W64) : k <<< 32 - t <<< 32 = (k - t) <<< 32 := by
  have := k.isLt
  have := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem bot_or5 (t : W64) (d : W) :
    t <<< 32 &&& 0x3fffffff00000000#64 ||| up d = bot (lo t) d := by
  rw [shift_mask, bot_or3]
theorem bot_or6 (t : W64) (d : W) :
    up d ||| t <<< 32 &&& 0x3fffffff00000000#64 = bot (lo t) d := by
  rw [shift_mask, bot_or4]
theorem bot_or7 (t : W64) (d : W) :
    0xffffffff00000000#64 - t <<< 32 &&& 0x3fffffff00000000#64 ||| up d =
      bot (0xffffffff#32 - lo t) d := by
  rw [show 0xffffffff00000000#64 = 0xffffffff#64 <<< 32 from rfl, shift_sub, bot_or5, lo_sub]; rfl
theorem bot_or8 (t : W64) (d : W) :
    up d ||| 0xffffffff00000000#64 - t <<< 32 &&& 0x3fffffff00000000#64 =
      bot (0xffffffff#32 - lo t) d := by
  rw [BitVec.or_comm, bot_or7]
theorem bot_or9 (t : W64) (d : W) :
    0#64 - t <<< 32 &&& 0x3fffffff00000000#64 ||| up d = bot (0#32 - lo t) d := by
  rw [show 0#64 = 0#64 <<< 32 from rfl, shift_sub, bot_or5, lo_sub]; rfl
theorem bot_or10 (t : W64) (d : W) :
    up d ||| 0#64 - t <<< 32 &&& 0x3fffffff00000000#64 = bot (0#32 - lo t) d := by
  rw [BitVec.or_comm, bot_or9]

theorem bot_lt (c d : W) : (bot c d).toNat < 2^62 := by
  have hd := d.isLt
  unfold bot
  rw [BitVec.toNat_or]
  refine Nat.or_lt_two_pow ?_ (by rw [toNat_up]; omega)
  rw [BitVec.toNat_shiftLeft, toNat_up, mask_toNat, Nat.shiftLeft_eq]
  omega

/-! ### The first one bit -/

theorem clz_path {t : W64} (h : (t == 0#64) = false) : clz64 t = up (clzll t) :=
  clz64_up (beq_eq_false_iff_ne.mp h)

theorem clzll_mod (t : W64) : (clzll t).toNat % 64 = (clzll t).toNat :=
  Nat.mod_eq_of_lt (clzll_lt t)

theorem slt_zero {z : W} (h : z.toNat < 64) : BitVec.slt 0#32 z = !(z == 0#32) := by
  have i : z.toInt = z.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  unfold BitVec.slt
  rw [i]
  cases k : z == 0#32 with
  | true => rw [eq_of_beq k]; rfl
  | false =>
    have : z.toNat ≠ 0 := fun e =>
      beq_eq_false_iff_ne.mp k (BitVec.eq_of_toNat_eq (show z.toNat = (0#32).toNat from e))
    exact decide_eq_true (show (0 : Int) < z.toNat by omega)

/-- The shift by `62 - z` is by 63 on the machine if `z` is 63. Both give zero. -/
theorem rest_eq {b : W64} (hb : b.toNat < 2^62) {z : W} (h : z.toNat < 64) :
    b >>> (62#32 - z).toNat = b >>> ((62#64 - up z).toNat % 64) := by
  have u : (62#32 - z).toNat = (2^32 - z.toNat + 62) % 2^32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have v : (62#64 - up z).toNat = (2^64 - z.toNat + 62) % 2^64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, toNat_up]
  by_cases k : z.toNat ≤ 62
  · have e : (62#32 - z).toNat = (62#64 - up z).toNat % 64 := by omega
    rw [e]
  · have zero (n : Nat) (l : 62 ≤ n) : b >>> n = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [shr_toNat', Nat.div_eq_of_lt
        (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) l))]
      rfl
    rw [zero _ (by omega), zero _ (by omega)]

/-! The amount `62 - z` as the two machines make it. x86-64 writes the last byte of a register whose
other bytes are those of some `u`. -/

theorem rest_A (z : W) : (62#32 - z).toNat % 64 = (62#64 - up z).toNat % 64 := by
  have := z.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_up, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem rest_byte (z : W) :
    (62#64 - up (z &&& 255#32)).toNat % 64 = (62#64 - up z).toNat % 64 := by
  have := z.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_up, toNat_up, byte_toNat, BitVec.toNat_ofNat]
  omega

theorem no_byte (u : W64) : (u &&& 0xffffffffffffff00#64).toNat % 2^6 = 0 := by
  rw [BitVec.toNat_and, Nat.and_mod_two_pow]
  exact Nat.and_zero _

theorem last_byte (v : W64) : (v &&& 255#64).toNat = v.toNat % 2^8 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem amount_add (u v : W64) :
    ((u &&& 0xffffffffffffff00#64) + (v &&& 255#64)).toNat % 64 = v.toNat % 64 := by
  have := no_byte u
  rw [BitVec.toNat_add, last_byte]
  omega
theorem amount_add' (u v : W64) :
    ((v &&& 255#64) + (u &&& 0xffffffffffffff00#64)).toNat % 64 = v.toNat % 64 := by
  rw [BitVec.add_comm, amount_add]
theorem amount_or (u v : W64) :
    ((u &&& 0xffffffffffffff00#64) ||| (v &&& 255#64)).toNat % 64 = v.toNat % 64 := by
  have := Nat.or_mod_two_pow (a := (u &&& 0xffffffffffffff00#64).toNat) (b := v.toNat % 2^8)
    (n := 6)
  rw [no_byte, Nat.zero_or] at this
  rw [BitVec.toNat_or, last_byte]
  omega
theorem amount_or' (u v : W64) :
    ((v &&& 255#64) ||| (u &&& 0xffffffffffffff00#64)).toNat % 64 = v.toNat % 64 := by
  rw [BitVec.or_comm, amount_or]

/-- The same in a register of 32 bits. -/
theorem amount_lo (u v : W) :
    ((u &&& 0xffffff00#32) + (v &&& 255#32)).toNat % 64 = v.toNat % 64 := by
  have a : (u &&& 0xffffff00#32).toNat % 2^6 = 0 := by
    rw [BitVec.toNat_and, Nat.and_mod_two_pow]
    exact Nat.and_zero _
  have b : (v &&& 255#32).toNat = v.toNat % 2^8 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [BitVec.toNat_add, b]
  omega
theorem amount_lo' (u v : W) :
    ((v &&& 255#32) + (u &&& 0xffffff00#32)).toNat % 64 = v.toNat % 64 := by
  rw [BitVec.add_comm, amount_lo]

/-! ### The borrow -/

/-- The four words of the fraction, or of its distance to a quarter turn. -/
def borrowed (a b c d : W) : W × W × W × W × W :=
  let t3 : W64 := 0#64 - up d
  let t2 : W64 := 0#64 - up c - t3 >>> 63
  let t1 : W64 := 0#64 - up b - t2 >>> 63
  cond (a &&& 0x20000000#32 != 0#32) (a &&& 0x1fffffff#32, 0#32, d, c, b)
    (0x20000000#32 - (a &&& 0x1fffffff#32) - lo (t1 >>> 63), 1#32, lo t3, lo t2, lo t1)

theorem borrow_eq (a b c d : W) : borrow a b c d = borrowed a b c d := by
  unfold borrow borrowed
  dsimp only
  rw [show (a &&& 0x3fffffff#32) &&& 0x20000000#32 = a &&& 0x20000000#32 from BitVec.and_assoc ..]
  cases k : a &&& 0x20000000#32 != 0#32 with
  | true =>
    rw [Bool.cond_true, Bool.cond_true,
      show (a &&& 0x3fffffff#32) &&& 0x1fffffff#32 = a &&& 0x1fffffff#32 from BitVec.and_assoc ..]
  | false =>
    have z : a &&& 0x20000000#32 = 0#32 := by
      have := congrArg (!·) k
      exact eq_of_beq (by simpa only [bne, Bool.not_not, Bool.not_false] using this)
    have low : a &&& 0x3fffffff#32 = a &&& 0x1fffffff#32 := by
      rw [show 0x3fffffff#32 = 0x20000000#32 ||| 0x1fffffff#32 from rfl, BitVec.and_or_distrib_left,
        z, BitVec.zero_or]
    rw [Bool.cond_false, Bool.cond_false, low]
    refine congrArg (Prod.mk · _) ?_
    show lo (0x20000000#64 - up (a &&& 0x1fffffff#32) - _) = _
    rw [lo_sub, lo_sub, lo_up]
    rfl

/-! ### The floats -/

/-- The first 64 bits as a double word. -/
def digits (g : W64) : DF :=
  let h0 : W := fmul (ofInt (lo (g >>> 48))) 0x37800000#32
  let h1 : W := fmul (ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (g >>> 32))))) 0x2f800000#32
  let h2 : W := fmul (ofInt (lo g >>> 16)) 0x27800000#32
  let h3 : W := fmul (ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g)))) 0x1f800000#32
  asif_df_add ⟨fadd h0 h1, fadd h1 (fsub h0 (fadd h0 h1))⟩
    ⟨fadd h2 h3, fadd h3 (fsub h2 (fadd h2 h3))⟩

def times (sc : W) (s : DF) : DF := ⟨fmul s.hi sc, fmul s.lo sc⟩

/-- The end: the sign, and the product with `pi/2`. -/
def finish (n : W) (s : DF) : DF :=
  let t : DF := cond (n != 0#32) ⟨fneg s.hi, fneg s.lo⟩ s
  asif_df_add_f (asif_df_mul t ⟨0x3fc90fdb#32, 0xb33bbd2e#32⟩) (fmul t.hi 0xa6f72ced#32)

theorem scaled_eq (f : W64) (sh n : W) : scaled f sh n = finish n
    (cond (BitVec.slt 0#32 sh) (times ((127#32 - sh) <<< 23) (digits f)) (digits f)) := by
  unfold scaled finish times digits
  dsimp only
  simp only [sum_eq (not_minus_hi _), sum_eq (not_minus_lo _)]
  simp only [digit0, digit1]
  simp only [digit2, digit3]
  rfl

/-! ### The whole function -/

/-- The end from the quadrant `q`, the sign `n` and the 126 bits `t, u` of the fraction. -/
def last (q n : W) (t u : W64) : W × DF :=
  (q, finish n (cond (t == 0#64) (times 0x1f800000#32 (digits (u <<< 2)))
    (cond (clzll t == 0#32) (digits t)
      (times ((127#32 - clzll t) <<< 23)
        (digits (t <<< (clzll t).toNat ||| u >>> ((62#64 - up (clzll t)).toNat % 64)))))))

def neg3 (d : W) : W64 := 0#64 - up d
def neg2 (c d : W) : W64 := 0#64 - up c - neg3 d >>> 63
def neg1 (b c d : W) : W64 := 0#64 - up b - neg2 c d >>> 63

/-- The end from the first four words `a, b, c, d` of the product. It has no tuple that is taken
apart: the kernel would unfold `borrowed` in each comparison of such a `match`. -/
def rest (a b c d : W) : W × DF :=
  cond (a &&& 0x20000000#32 != 0#32)
    (last (a >>> 30) 0#32 (top (a &&& 0x1fffffff#32) b c) (bot c d))
    (last (a >>> 30) 1#32
      (top (0x20000000#32 - (a &&& 0x1fffffff#32) - lo (neg1 b c d >>> 63)) (lo (neg1 b c d))
        (lo (neg2 c d)))
      (bot (lo (neg2 c d)) (lo (neg3 d))))

theorem rest_borrowed (a b c d : W) : rest a b c d =
    (match borrowed a b c d with
    | (f0, n, f3, f2, f1) => last (a >>> 30) n (top f0 f1 f2) (bot f2 f3)) := by
  unfold rest borrowed
  cases a &&& 0x20000000#32 != 0#32 with
  | true => rfl
  | false => rfl

/-- `asif_bessel_payne_hanek` from the bits `p0 .. p4` of `2/pi` and the significand `m`. -/
def form (m p0 p1 p2 p3 p4 : W) : W × DF :=
  let c3 : W64 := (up p4 * up m) >>> 32 + up p3 * up m
  let c2 : W64 := c3 >>> 32 + up p2 * up m
  let c1 : W64 := c2 >>> 32 + up p1 * up m
  rest (lo (c1 >>> 32) + p0 * m) (lo c1) (lo c2) (lo c3)

/-! The three cases of the first bits `t` of the product: no bit, no zero in front, or some. -/

theorem shifted_none {t : W64} (u : W64) (e : (t == 0#64) = true) :
    shifted t u = (u <<< 2, 64#32) := by
  unfold shifted
  rw [e]
  rfl

theorem shifted_top {t : W64} (u : W64) (e : (t == 0#64) = false) (k : (clzll t == 0#32) = true) :
    shifted t u = (t, 0#32) := by
  unfold shifted
  rw [e]
  dsimp only [Bool.cond_false]
  rw [slt_zero (clzll_lt t), k]
  rfl

theorem shifted_some {t u : W64} (hb : u.toNat < 2^62) (e : (t == 0#64) = false)
    (k : (clzll t == 0#32) = false) : shifted t u =
      (t <<< (clzll t).toNat ||| u >>> ((62#64 - up (clzll t)).toNat % 64), clzll t) := by
  unfold shifted
  rw [e]
  dsimp only [Bool.cond_false]
  rw [slt_zero (clzll_lt t), k, rest_eq hb (clzll_lt t)]
  rfl

theorem scale_64 (s : DF) : cond (BitVec.slt 0#32 64#32) (times ((127#32 - 64#32) <<< 23) s) s =
    times 0x1f800000#32 s := rfl

theorem scale_0 (s : DF) :
    cond (BitVec.slt 0#32 0#32) (times ((127#32 - 0#32) <<< 23) s) s = s := rfl

theorem scale_some {k : W} (s : DF) (h : k.toNat < 64) (e : (k == 0#32) = false) :
    cond (BitVec.slt 0#32 k) (times ((127#32 - k) <<< 23) s) s = times ((127#32 - k) <<< 23) s := by
  rw [slt_zero h, e]
  rfl

theorem behind_eq (a b c d : W) : behind a b c d = rest a b c d := by
  rw [rest_borrowed]
  unfold behind last
  rw [borrow_eq, quarter_eq]
  generalize borrowed a b c d = p
  obtain ⟨f0, n, f3, f2, f1⟩ := p
  dsimp only
  show (a >>> 30, scaled (shifted (top f0 f1 f2) (bot f2 f3)).1
    (shifted (top f0 f1 f2) (bot f2 f3)).2 n) = _
  have hb := bot_lt f2 f3
  generalize top f0 f1 f2 = t
  generalize bot f2 f3 = u at hb ⊢
  rw [scaled_eq]
  refine congrArg (fun s => (a >>> 30, finish n s)) ?_
  cases e : t == 0#64 with
  | true =>
    rw [shifted_none u e]
    exact scale_64 _
  | false =>
    cases k : clzll t == 0#32 with
    | true =>
      rw [shifted_top u e k]
      exact scale_0 _
    | false =>
      rw [shifted_some hb e k]
      exact scale_some _ (clzll_lt t) k

/-- The definition without its loops. -/
def flat (x : W) : W × DF :=
  let e : W := ((((x >>> 23) &&& 255#32) - 127#32) - 23#32)
  let b : W := (e + 30#32)
  let i : W := (b.sshiftRight 5)
  let s : W := (b &&& 31#32)
  let m : W := ((x &&& 0x7fffff#32) ||| 0x800000#32)
  let c4 : W64 := prod (piece s (word (i + 4#32)) (word (i + 5#32))) m (BitVec.signExtend 64 0#32)
  let c3 : W64 := prod (piece s (word (i + 3#32)) (word (i + 4#32))) m (c4 >>> 32)
  let c2 : W64 := prod (piece s (word (i + 2#32)) (word (i + 3#32))) m (c3 >>> 32)
  let c1 : W64 := prod (piece s (word (i + 1#32)) (word (i + 2#32))) m (c2 >>> 32)
  let c0 : W64 := prod (piece s (word (i + 0#32)) (word (i + 1#32))) m (c1 >>> 32)
  behind (BitVec.setWidth 32 c0) (BitVec.setWidth 32 c1) (BitVec.setWidth 32 c2)
    (BitVec.setWidth 32 c3)

theorem flat_eq (x : W) : asif_bessel_payne_hanek x = flat x := by
  rfl

theorem product_eq (m p0 p1 p2 p3 p4 : W) :
    let c4 : W64 := prod p4 m 0#64
    let c3 : W64 := prod p3 m (c4 >>> 32)
    let c2 : W64 := prod p2 m (c3 >>> 32)
    let c1 : W64 := prod p1 m (c2 >>> 32)
    behind (lo (prod p0 m (c1 >>> 32))) (lo c1) (lo c2) (lo c3) = form m p0 p1 p2 p3 p4 := by
  dsimp only
  rw [behind_eq, show lo (prod p0 m _) = _ from low_prod ..]
  unfold form
  simp only [prod_eq, BitVec.zero_add]

theorem form_eq (x : W) : asif_bessel_payne_hanek x =
    form ((x &&& 0x7fffff#32) + 0x800000#32)
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 1#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 1#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 2#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 2#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 3#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 3#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 4#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 4#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 5#32))) := by
  have e : ((((x >>> 23) &&& 255#32) - 127#32) - 23#32) + 30#32 =
      (x >>> 23 &&& 255#32) - 120#32 := by
    generalize x >>> 23 &&& 255#32 = y
    have := y.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have m : (x &&& 0x7fffff#32) ||| 0x800000#32 = (x &&& 0x7fffff#32) + 0x800000#32 := by
    refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
    rw [BitVec.and_assoc, show 0x7fffff#32 &&& 0x800000#32 = 0#32 from rfl, BitVec.and_zero]
  have five (y : W) : (y &&& 31#32).toNat < 32 := by
    rw [BitVec.toNat_and, show (y.toNat &&& (31#32).toNat) = y.toNat % 2^5 from
      Nat.and_two_pow_sub_one_eq_mod _ 5]
    omega
  rw [flat_eq]
  unfold flat
  dsimp only
  rw [e, m]
  generalize (x >>> 23 &&& 255#32) - 120#32 = b
  simp only [part_eq (five b), BitVec.add_zero]
  exact product_eq ..

/-- The same where the place `k` of the first word of `2/pi` has a name. -/
theorem form_at {x k : W} (e : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = k) :
    asif_bessel_payne_hanek x = form ((x &&& 0x7fffff#32) + 0x800000#32)
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word k) (word (k + 1#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 1#32)) (word (k + 2#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 2#32)) (word (k + 3#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 3#32)) (word (k + 4#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 4#32)) (word (k + 5#32))) := by
  rw [form_eq, e]

/-! ### The words of `2/pi` -/

/-- The place `i` of the first word, for the arguments that the callers pass on. -/
theorem by_place {x : W}
    (h : Span.Is (lo (up x)) [(0x3c000000, 0x7fffffff), (0xbc000000, 0xffffffff)])
    {P : Prop}
    (f : ∀ i : W, Span.Is i [(0, 4)] → ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = i →
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 = i → P) : P := by
  refine TrigPayne.by_index h ?_ ?_ ?_ ?_ ?_ <;>
    exact fun e g => f _ (by unfold Span.Is; decide) e g

theorem place_le {i : W} (h : Span.Is i [(0, 4)]) : i.toNat ≤ 4 := by
  unfold Span.Is Span.mem at h
  rw [show Span.mem i.toNat [] = false from rfl, Bool.or_false, Span.within_iff] at h
  exact h.2

theorem place_sext {i : W} (h : Span.Is i [(0, 4)]) : i.signExtend 64 = up i :=
  sext_small (Nat.lt_of_le_of_lt (place_le h) (by decide))

theorem word_at {i : W} (h : Span.Is i [(0, 4)]) {k : W} (hk : k.toNat ≤ 5) :
    word (i + k) = at1 ASIF_TWO_OVER_PI_WORDS (i + k) := by
  have := place_le h
  have e : (i + k).toNat = i.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  unfold word
  rw [show BitVec.slt (i + k) 10#32 = true by
    unfold BitVec.slt
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), decide_eq_true_eq]
    show _ < (10 : Int)
    omega]
  rfl

theorem words {i : W} (h : Span.Is i [(0, 4)]) :
    word i = at1 ASIF_TWO_OVER_PI_WORDS i ∧
    word (i + 1#32) = at1 ASIF_TWO_OVER_PI_WORDS (i + 1#32) ∧
    word (i + 2#32) = at1 ASIF_TWO_OVER_PI_WORDS (i + 2#32) ∧
    word (i + 3#32) = at1 ASIF_TWO_OVER_PI_WORDS (i + 3#32) ∧
    word (i + 4#32) = at1 ASIF_TWO_OVER_PI_WORDS (i + 4#32) ∧
    word (i + 5#32) = at1 ASIF_TWO_OVER_PI_WORDS (i + 5#32) :=
  ⟨BitVec.add_zero i ▸ word_at h (k := 0#32) (by decide), word_at h (by decide),
    word_at h (by decide), word_at h (by decide), word_at h (by decide), word_at h (by decide)⟩

/-- The program reads the word `i + k` with the offset `o` of the word `k`. -/
theorem read_at {c : Sym.Chunk} {off : Nat} {t : List W} (T : Flat32 c off 10 t) {i : W}
    (h : Span.Is i [(0, 4)]) (k : Nat) (hk : k ≤ 5) {o : Nat} (e : o = off + 4 * k) :
    c.get 4 (up i <<< 2 + BitVec.ofNat 64 o) = up (at1 t (i + BitVec.ofNat 32 k)) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 o) := by
  have l := place_le h
  have s := T.small
  have p : (up i <<< 2 + BitVec.ofNat 64 o).toNat = off + 4 * (i.toNat + k) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_up, BitVec.toNat_ofNat, Nat.shiftLeft_eq, e]
    omega
  have j : (i + BitVec.ofNat 32 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r := T.word (i := i.toNat + k) (by omega) p
  unfold at1
  rw [j]
  exact r

/-- The six reads. `o1 .. o5` are the offsets of the next words. -/
theorem reads {c : Sym.Chunk} {off : Nat} {t : List W} (T : Flat32 c off 10 t) {i : W}
    (h : Span.Is i [(0, 4)]) (o1 o2 o3 o4 o5 : Nat) (e1 : o1 = off + 4 * 1 := by rfl)
    (e2 : o2 = off + 4 * 2 := by rfl) (e3 : o3 = off + 4 * 3 := by rfl)
    (e4 : o4 = off + 4 * 4 := by rfl) (e5 : o5 = off + 4 * 5 := by rfl) :
    (c.get 4 (up i <<< 2 + BitVec.ofNat 64 off) = up (at1 t i) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 off)) ∧
    (c.get 4 (up i <<< 2 + BitVec.ofNat 64 o1) = up (at1 t (i + 1#32)) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 o1)) ∧
    (c.get 4 (up i <<< 2 + BitVec.ofNat 64 o2) = up (at1 t (i + 2#32)) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 o2)) ∧
    (c.get 4 (up i <<< 2 + BitVec.ofNat 64 o3) = up (at1 t (i + 3#32)) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 o3)) ∧
    (c.get 4 (up i <<< 2 + BitVec.ofNat 64 o4) = up (at1 t (i + 4#32)) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 o4)) ∧
    (c.get 4 (up i <<< 2 + BitVec.ofNat 64 o5) = up (at1 t (i + 5#32)) ∧
      c.Has 4 (up i <<< 2 + BitVec.ofNat 64 o5)) :=
  ⟨by have r := read_at T h 0 (by decide) rfl; rwa [BitVec.add_zero] at r,
    read_at T h 1 (by decide) e1,
    read_at T h 2 (by decide) e2, read_at T h 3 (by decide) e3, read_at T h 4 (by decide) e4,
    read_at T h 5 (by decide) e5⟩

/-! ### The scale -/

theorem scale_small {s : W} (h : s.toNat ≤ 127) : s ^^^ 127#32 = 127#32 - s := by
  match s, h with
  | ⟨⟨n, l⟩⟩, h =>
    have h : n < 128 := Nat.lt_succ_of_le h
    have all : ∀ n < 128, BitVec.ofNat 32 n ^^^ 127#32 = 127#32 - BitVec.ofNat 32 n := by decide
    have e : (⟨⟨n, l⟩⟩ : W) = BitVec.ofNat 32 n :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt l).symm
    rw [e]
    exact all n h

theorem clzll_small (t : W64) : (clzll t).toNat ≤ 127 := by
  unfold clzll
  rw [BitVec.toNat_ofNat]
  omega

theorem scale_X (t : W64) : clzll t ^^^ 127#32 = 127#32 - clzll t := scale_small (clzll_small t)

theorem scale_A (t : W64) :
    clzll t <<< 23 ^^^ 0x3f800000#32 = (127#32 - clzll t) <<< 23 := by
  rw [← scale_X, BitVec.shiftLeft_xor_distrib]
  rfl

/-! ### The last digit on AArch64

It is `digit_low` where `lo` is already inside of the shift. -/

theorem digit_shl (g : W64) (n : Nat) : ofUInt (lo g <<< n &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (g <<< n)))) := by
  rw [← digit_low, lo_shl]

theorem digit_or1 (g h : W64) (n : Nat) : ofUInt ((lo g <<< n ||| lo h) &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (g <<< n ||| h)))) := by
  rw [← digit_low, lo_or, lo_shl]

theorem digit_or2 (g h : W64) (n : Nat) : ofUInt ((lo h ||| lo g <<< n) &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (h ||| g <<< n)))) := by
  rw [← digit_low, lo_or, lo_shl]

end AsIf.Machine.TrigBessel
