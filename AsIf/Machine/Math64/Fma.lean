import AsIf.Machine.Math64.CbrtPublic
import AsIf.Machine.Math64.Exact
import AsIf.Machine.Proof
import AsIf.Math64.Fma
import AsIf.Math64.DefinedFma

/-!
What the proofs of `as_if_fma_cr` on both machines share. The product and the third operand are two
terms of 128 bits, `ph, pl` and `qh, 0`. The one with the smaller exponent is shifted, and the bits
that it loses set its lowest bit. The ten sums below are the ways through the signs and the order.
-/

namespace AsIf.Machine.Math64.Fma

open AsIf.Machine.Sym AsIf.Math64

/-! ### The end: the zeros of the sum and its rounding -/

def finish (r : Sterm) : W64 := cond (r.m == 0#128) 0x0000000000000000#64
  (r.s + asif_m64_round_even (r.m <<< (asif_m64_zeros r.m - 1#64).toNat)
    (r.e - (asif_m64_zeros r.m - 1#64)))

/-- `out` is the result for the sum `h, l` with the exponent `e` and the sign `s`. -/
def Ends (h l e s out : W64) : Prop :=
  (wide h l).toNat < 2^127 ∧ out = finish ⟨wide h l, e, s⟩

theorem zeros_wide {h l : W64} (n : (l == 0#64 && h == 0#64) = false) :
    asif_m64_zeros (wide h l) = bif h == 0#64 then clz64 l + 64#64 else clz64 h := by
  unfold asif_m64_zeros
  dsimp only
  rw [wide_high, wide_low]
  cases c : h == 0#64
  · rw [show (h != 0#64) = true by rw [bne, c]; rfl, Bool.cond_true, Bool.cond_false,
      signExtend_clzll (beq_eq_false_iff_ne.mp c)]
  · rw [c, Bool.and_true] at n
    rw [show (h != 0#64) = false by rw [bne, c]; rfl, Bool.cond_false, Bool.cond_true,
      signExtend_clzll (beq_eq_false_iff_ne.mp n)]

theorem wide_zero (h l : W64) : (wide h l == 0#128) = (l == 0#64 && h == 0#64) := by
  rw [show (0#128) = wide 0#64 0#64 from rfl, wide_beq, Bool.and_comm]

theorem ends_zero {h l e s out : W64} (r : Ends h l e s out)
    (z : (l == 0#64 && h == 0#64) = true) : 0#64 = out := by
  rw [r.2, finish, wide_zero, z, Bool.cond_true]

/-- The last call, for a sum `h, l` with `n` zeros. The machines shift by `n - 1` modulo 128. -/
theorem ends_call {h l e s out n i j k : W64} (r : Ends h l e s out)
    (z : (l == 0#64 && h == 0#64) = false)
    (hn : n = bif h == 0#64 then clz64 l + 64#64 else clz64 h)
    (hi : i = shlHi h l ((n - 1#64).toNat % 128)) (hj : j = l <<< ((n - 1#64).toNat % 128))
    (hk : k = e - (n - 1#64)) : asif_m64_round_even (i ++ j) k + s = out := by
  have q : (wide h l == 0#128) = false := by rw [wide_zero, z]
  have pos : 0 < (wide h l).toNat := Nat.pos_of_ne_zero fun c =>
    beq_eq_false_iff_ne.mp q (BitVec.eq_of_toNat_eq c)
  have small : (n - 1#64).toNat < 128 := by
    have a := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr r.1
    have b := (AsIf.Math64.Fma.zeros_eq pos).1
    rw [zeros_wide z, ← hn] at b
    rw [BitVec.toNat_sub, b, show (1#64).toNat = 1 from rfl]
    omega
  rw [Nat.mod_eq_of_lt small] at hi hj
  rw [r.2, finish, q, Bool.cond_false, BitVec.add_comm s]
  dsimp only
  rw [zeros_wide z, ← hn, wide_shl, ← hi, ← hj, ← hk]
  rfl

/-! The end as each machine has it: `n` zeros, the halves `i`, `k` of the shifted sum and the
exponent `q`. The low half of the sum is any word, or the constant that the compiler put there. -/

theorem count_low (n : W64) : (lo n - 1#32 &&& 63#32).toNat % 64 = (n - 1#64).toNat % 64 := by
  rw [BitVec.toNat_and, show (63#32).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_sub, BitVec.toNat_sub, lo_toNat, show (1#32).toNat = 1 from rfl,
    show (1#64).toNat = 1 from rfl]
  omega

section
variable {h l e s out b c : W64} {u : Bool}

theorem exit_x86 {t : Bool} (r : Ends h l e s out) (ht : t = (l == 0#64 && h == 0#64))
    (hu : u = (h == 0#64)) (hq : ∀ n, b - n + c = e - (n - 1#64)) : Branch t (0#64 = out) (
    let n := bif u then clz64 l + 64#64 else clz64 h
    let w := lo n - 1#32 &&& 63#32
    let j := l <<< ((n - 1#64).toNat % 64)
    let i := bif decide ((n - 1#64).toNat % 128 < 64) then
        h <<< (w.toNat % 64) ||| l >>> 1 >>> (63 - w.toNat % 64) else j
    let k := bif decide ((n - 1#64).toNat % 128 < 64) then j else 0#64
    let q := b - n + c
    asif_m64_round_even (i ++ k) q + s = out) := by
  refine ⟨fun z => ends_zero r (ht ▸ z), fun z => ?_⟩
  intro n w j i k q
  refine ends_call (n := n) r (ht ▸ z) (by rw [← hu]) ?_ (shl_fold _ _) (hq n)
  change (bif _ then h <<< ((lo n - 1#32 &&& 63#32).toNat % 64) |||
    l >>> 1 >>> (63 - (lo n - 1#32 &&& 63#32).toNat % 64) else _) = _
  rw [count_low]
  exact shlHi_of rfl rfl

theorem exit_x86_one (r : Ends h 1#64 e s out) (hu : u = (h == 0#64))
    (hq : ∀ n, b - n + c = e - (n - 1#64)) :
    let n := bif u then clz64 1#64 + 64#64 else clz64 h
    let w := lo n - 1#32 &&& 63#32
    let j := 1#64 <<< ((n - 1#64).toNat % 64)
    let i := bif decide ((n - 1#64).toNat % 128 < 64) then
        h <<< (w.toNat % 64) else j
    let k := bif decide ((n - 1#64).toNat % 128 < 64) then j else 0#64
    let q := b - n + c
    asif_m64_round_even (i ++ k) q + s = out := by
  intro n w j i k q
  refine ends_call (n := n) r rfl (by rw [← hu]) ?_ (shl_fold _ _) (hq n)
  have f := shlHi_of (h := h) (l := 1#64) (n := (n - 1#64).toNat)
    rfl rfl
  rw [show 1#64 >>> 1 = 0#64 from rfl, BitVec.zero_ushiftRight, BitVec.or_zero] at f
  change (bif _ then h <<< ((lo n - 1#32 &&& 63#32).toNat % 64) else _) = _
  rw [count_low]
  exact f

theorem exit_x86_ones (r : Ends h 0xffffffffffffffff#64 e s out) (hu : u = (h == 0#64))
    (hq : ∀ n, b - n + c = e - (n - 1#64)) :
    let n := bif u then clz64 0xffffffffffffffff#64 + 64#64 else clz64 h
    let w := lo n - 1#32 &&& 63#32
    let j := 0xffffffffffffffff#64 <<< ((n - 1#64).toNat % 64)
    let i := bif decide ((n - 1#64).toNat % 128 < 64) then
        h <<< (w.toNat % 64) ||| 0x7fffffffffffffff#64 >>> (63 - w.toNat % 64) else j
    let k := bif decide ((n - 1#64).toNat % 128 < 64) then j else 0#64
    let q := b - n + c
    asif_m64_round_even (i ++ k) q + s = out := by
  intro n w j i k q
  refine ends_call (n := n) r rfl (by rw [← hu]) ?_ (shl_fold _ _) (hq n)
  have f := shlHi_of (h := h) (l := 0xffffffffffffffff#64) (n := (n - 1#64).toNat)
    rfl rfl
  rw [show 0xffffffffffffffff#64 >>> 1 = 0x7fffffffffffffff#64 from rfl] at f
  change (bif _ then h <<< ((lo n - 1#32 &&& 63#32).toNat % 64) |||
    0x7fffffffffffffff#64 >>> (63 - (lo n - 1#32 &&& 63#32).toNat % 64) else _) = _
  rw [count_low]
  exact f

theorem exit_arm {t : Bool} (r : Ends h l e s out) (ht : t = (l == 0#64 && h == 0#64))
    (hu : u = (h == 0#64)) (hq : ∀ n, b - n + c = e - (n - 1#64)) : Branch t (0#64 = out) (
    let n := bif u then clz64 l + 64#64 else clz64 h
    let j := l <<< ((n - 1#64).toNat % 64)
    let q := b - n + c
    let k := bif decide ((n - 1#64).toNat % 128 < 64) then j else 0#64
    let i := bif decide ((n - 1#64).toNat % 128 < 64) then
        h <<< ((n - 1#64).toNat % 64) ||| l >>> 1 >>> (63 - (n - 1#64).toNat % 64) else j
    asif_m64_round_even (i ++ k) q + s = out) := by
  refine ⟨fun z => ends_zero r (ht ▸ z), fun z => ?_⟩
  intro n j q k i
  refine ends_call (n := n) r (ht ▸ z) (by rw [← hu]) ?_ (shl_fold _ _) (hq n)
  exact shlHi_of rfl rfl

theorem exit_arm_one (r : Ends h 1#64 e s out) (hu : u = (h == 0#64))
    (hq : ∀ n, b - n + c = e - (n - 1#64)) :
    let n := bif u then clz64 1#64 + 64#64 else clz64 h
    let j := 1#64 <<< ((n - 1#64).toNat % 64)
    let q := b - n + c
    let k := bif decide ((n - 1#64).toNat % 128 < 64) then j else 0#64
    let i := bif decide ((n - 1#64).toNat % 128 < 64) then
        h <<< ((n - 1#64).toNat % 64) else j
    asif_m64_round_even (i ++ k) q + s = out := by
  intro n j q k i
  refine ends_call (n := n) r rfl (by rw [← hu]) ?_ (shl_fold _ _) (hq n)
  have f := shlHi_of (h := h) (l := 1#64) (n := (n - 1#64).toNat)
    rfl rfl
  rw [show 1#64 >>> 1 = 0#64 from rfl, BitVec.zero_ushiftRight, BitVec.or_zero] at f
  exact f

theorem exit_arm_ones (r : Ends h 0xffffffffffffffff#64 e s out) (hu : u = (h == 0#64))
    (hq : ∀ n, b - n + c = e - (n - 1#64)) :
    let n := bif u then clz64 0xffffffffffffffff#64 + 64#64 else clz64 h
    let j := 0xffffffffffffffff#64 <<< ((n - 1#64).toNat % 64)
    let q := b - n + c
    let k := bif decide ((n - 1#64).toNat % 128 < 64) then j else 0#64
    let i := bif decide ((n - 1#64).toNat % 128 < 64) then
        h <<< ((n - 1#64).toNat % 64) |||
          0x7fffffffffffffff#64 >>> (63 - (n - 1#64).toNat % 64) else j
    asif_m64_round_even (i ++ k) q + s = out := by
  intro n j q k i
  refine ends_call (n := n) r rfl (by rw [← hu]) ?_ (shl_fold _ _) (hq n)
  have f := shlHi_of (h := h) (l := 0xffffffffffffffff#64) (n := (n - 1#64).toNat)
    rfl rfl
  rw [show 0xffffffffffffffff#64 >>> 1 = 0x7fffffffffffffff#64 from rfl] at f
  exact f

end

/-! ### The operands -/

/-- What holds before the sum: `ph, pl` is the product with the exponent `e` and the sign `s`, and
`qh, 0` is the third operand with the exponent `f` and the sign `t`. -/
def Start (ph pl qh e f s t out : W64) : Prop :=
  let p : Sterm := ⟨wide ph pl, e, s⟩
  let q : Sterm := ⟨wide qh 0#64, f, t⟩
  let r := cond (BitVec.ult e f) (asif_m64_add_odd q p) (asif_m64_add_odd p q)
  r.m.toNat < 2^127 ∧ out = finish r

/-- A positive finite magnitude. -/
def Number (x : W64) : Prop := 0 < x.toNat ∧ x.toNat < 0x7ff0000000000000

theorem start {x y z : W64} (hx : Number (x &&& 0x7fffffffffffffff#64))
    (hy : Number (y &&& 0x7fffffffffffffff#64)) (hz : Number (z &&& 0x7fffffffffffffff#64)) :
    let u := asif_m64_normalize (x &&& 0x7fffffffffffffff#64)
    let v := asif_m64_normalize (y &&& 0x7fffffffffffffff#64)
    let w := asif_m64_normalize (z &&& 0x7fffffffffffffff#64)
    Start (mulhu u.m v.m <<< 20 ||| (u.m * v.m) >>> 44) ((u.m * v.m) <<< 20) (w.m <<< 8)
      (u.e + v.e + 52#64) (w.e + 0x466#64) ((y ^^^ x) &&& 0x8000000000000000#64)
      (z &&& 0x8000000000000000#64) (as_if_fma_cr x y z) := by
  intro u v w
  have mul (a b : W64) : (BitVec.setWidth 128 a * BitVec.setWidth 128 b) <<< 20 =
      wide (mulhu a b <<< 20 ||| (a * b) >>> 44) ((a * b) <<< 20) := by
    rw [wide_zext, wide_zext, wide_mul_zext, wide_shl_lit _ _ _ (by decide)]
  have shl (a : W64) : BitVec.setWidth 128 a <<< 72 = wide (a <<< 8) 0#64 := by
    rw [wide_zext, wide_shl_big _ _ _ (by decide)]
  have l0 : (z &&& 0x7fffffffffffffff#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    rw [h] at hz
    exact Nat.lt_irrefl _ hz.1
  have l1 : BitVec.ule 0x7ff0000000000000#64 (z &&& 0x7fffffffffffffff#64) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not]
    exact Nat.not_le.mpr hz.2
  obtain ⟨p1, p2, p3, p4, -⟩ := AsIf.Math64.Fma.product_term
    (s := (x ^^^ y) &&& 0x8000000000000000#64) hx hy
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := AsIf.Math64.Fma.number_term
    (s := z &&& 0x8000000000000000#64) hz
  obtain ⟨_, _, -, -, -, hm, -⟩ := AsIf.Math64.Fma.sum_term (AsIf.Math64.Fma.sign_xor x y)
    (AsIf.Math64.Fma.sign_word z) p1 p2 p3 p4 q1 q2 q3 q4 q5
  dsimp only at hm
  rw [mul, shl] at hm
  unfold Start
  rw [BitVec.xor_comm y x]
  refine ⟨hm, ?_⟩
  unfold as_if_fma_cr
  dsimp only
  rw [AsIf.Math64.Fma.special_word.mpr hx, AsIf.Math64.Fma.special_word.mpr hy, l0, l1,
    Bool.or_self, Bool.cond_false, Bool.cond_false, Bool.cond_false, mul, shl]
  rfl

/-! ### The shift of one term -/

theorem shift_near {h l d k : W64} (n : BitVec.ult d 127#64 = true)
    (hk : k = shrLo h l (d.toNat % 128)) : asif_m64_shift_odd (wide h l) d =
      wide (h >>> (d.toNat % 128)) (k ||| bit64 !(k <<< (d.toNat % 128) == l &&
        shlHi (h >>> (d.toNat % 128)) k (d.toNat % 128) == h)) := by
  have c : d.toNat < 127 := of_decide_eq_true n
  have m : d.toNat % 128 = d.toNat := Nat.mod_eq_of_lt (by omega)
  have far : BitVec.ult 126#64 d = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, show (126#64).toNat = 126 from rfl]; omega
  rw [m] at hk ⊢
  unfold asif_m64_shift_odd
  dsimp only
  rw [far, Bool.cond_false, wide_shr, ← hk, wide_shl, wide_beq, Bool.and_comm]
  cases k <<< d.toNat == l && shlHi (h >>> d.toNat) k d.toNat == h
  · rw [Bool.cond_false, show (1#128) = wide 0#64 1#64 from rfl, wide_or, BitVec.or_zero]; rfl
  · rw [Bool.cond_true, show bit64 (!true) = 0#64 from rfl, BitVec.or_zero]

theorem shift_far {m : W128} {d : W64} (n : BitVec.ult d 127#64 = false) :
    asif_m64_shift_odd m d = wide 0#64 1#64 := by
  have c : ¬ d.toNat < 127 := of_decide_eq_false n
  have far : BitVec.ult 126#64 d = true := by
    rw [BitVec.ult, decide_eq_true_iff, show (126#64).toNat = 126 from rfl]; omega
  unfold asif_m64_shift_odd
  rw [far, Bool.cond_true]
  rfl

/-! ### The sum of two terms -/

section
variable {ah al bh bl mh ml e f s t : W64}

theorem add_same (m : asif_m64_shift_odd (wide bh bl) (e - f) = wide mh ml) (g : (s == t) = true) :
    asif_m64_add_odd ⟨wide ah al, e, s⟩ ⟨wide bh bl, f, t⟩ =
      ⟨wide (mh + ah + bit64 (carryOut ml al false)) (ml + al), e, s⟩ := by
  unfold asif_m64_add_odd
  dsimp only
  rw [m, g, Bool.cond_true, BitVec.add_comm (wide ah al), wide_add]

theorem ule_wide : BitVec.ule (wide mh ml) (wide ah al) = !borrowOut ah mh (BitVec.ult al ml) := by
  rw [← wide_ult]
  unfold BitVec.ule BitVec.ult
  rw [← decide_not, decide_eq_decide]
  exact Nat.not_lt.symm

theorem add_less (m : asif_m64_shift_odd (wide bh bl) (e - f) = wide mh ml) (g : (s == t) = false)
    (o : borrowOut ah mh (BitVec.ult al ml) = true) :
    asif_m64_add_odd ⟨wide ah al, e, s⟩ ⟨wide bh bl, f, t⟩ =
      ⟨wide (mh - ah - bit64 (BitVec.ult ml al)) (ml - al), e, t⟩ := by
  unfold asif_m64_add_odd
  dsimp only
  rw [m, g, Bool.cond_false, ule_wide, o, Bool.not_true, Bool.cond_false, wide_sub]

theorem add_more (m : asif_m64_shift_odd (wide bh bl) (e - f) = wide mh ml) (g : (s == t) = false)
    (o : borrowOut ah mh (BitVec.ult al ml) = false) :
    asif_m64_add_odd ⟨wide ah al, e, s⟩ ⟨wide bh bl, f, t⟩ =
      ⟨wide (ah - mh - bit64 (BitVec.ult al ml)) (al - ml), e, s⟩ := by
  unfold asif_m64_add_odd
  dsimp only
  rw [m, g, Bool.cond_false, ule_wide, o, Bool.not_false, Bool.cond_true, wide_sub]

end

/-! ### The ways, with `mh, ml` as the shifted term -/

section
variable {ph pl qh e f s t out mh ml d : W64}

theorem zero_ult (x : W64) : BitVec.ult 0#64 x = !(x == 0#64) := by
  rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_iff, Bool.not_eq_true', beq_eq_false_iff_ne, Ne,
    ← BitVec.toNat_inj, show (0#64).toNat = 0 from rfl]
  omega
theorem ult_zero (x : W64) : BitVec.ult x 0#64 = false := decide_eq_false (Nat.not_lt_zero _)

/-- The third operand has the larger exponent. -/
theorem third_same (st : Start ph pl qh e f s t out) (c : BitVec.ult e f = true) (hd : d = f - e)
    (m : asif_m64_shift_odd (wide ph pl) d = wide mh ml) (g : (t == s) = true) :
    Ends (mh + qh) ml f s out := by
  unfold Start at st
  dsimp only at st
  rw [c, Bool.cond_true, add_same (hd ▸ m) g, carryOut_zero, show bit64 false = 0#64 from rfl,
    BitVec.add_zero, BitVec.add_zero, eq_of_beq g] at st
  exact st
theorem third_less (st : Start ph pl qh e f s t out) (c : BitVec.ult e f = true) (hd : d = f - e)
    (m : asif_m64_shift_odd (wide ph pl) d = wide mh ml) (g : (t == s) = false)
    (o : borrowOut qh mh (!(ml == 0#64)) = true) : Ends (mh - qh) ml f s out := by
  unfold Start at st
  dsimp only at st
  rw [c, Bool.cond_true, add_less (hd ▸ m) g (by rw [zero_ult]; exact o), ult_zero,
    show bit64 false = 0#64 from rfl, BitVec.sub_zero, BitVec.sub_zero] at st
  exact st
theorem third_more (st : Start ph pl qh e f s t out) (c : BitVec.ult e f = true) (hd : d = f - e)
    (m : asif_m64_shift_odd (wide ph pl) d = wide mh ml) (g : (t == s) = false)
    (o : borrowOut qh mh (!(ml == 0#64)) = false) :
    Ends (qh - mh - bit64 (!(ml == 0#64))) (0#64 - ml) f t out := by
  unfold Start at st
  dsimp only at st
  rw [c, Bool.cond_true, add_more (hd ▸ m) g (by rw [zero_ult]; exact o), zero_ult] at st
  exact st

/-- The product has the larger exponent, or an equal one. -/
theorem product_same (st : Start ph pl qh e f s t out) (c : BitVec.ult e f = false)
    (hd : d = e - f) (m : asif_m64_shift_odd (wide qh 0#64) d = wide mh ml)
    (g : (s == t) = true) : Ends (mh + ph + bit64 (carryOut ml pl false)) (ml + pl) e s out := by
  unfold Start at st
  dsimp only at st
  rw [c, Bool.cond_false, add_same (hd ▸ m) g] at st
  exact st
theorem product_less (st : Start ph pl qh e f s t out) (c : BitVec.ult e f = false)
    (hd : d = e - f) (m : asif_m64_shift_odd (wide qh 0#64) d = wide mh ml)
    (g : (s == t) = false) (o : borrowOut ph mh (BitVec.ult pl ml) = true) :
    Ends (mh - ph - bit64 (BitVec.ult ml pl)) (ml - pl) e t out := by
  unfold Start at st
  dsimp only at st
  rw [c, Bool.cond_false, add_less (hd ▸ m) g o] at st
  exact st
theorem product_more (st : Start ph pl qh e f s t out) (c : BitVec.ult e f = false)
    (hd : d = e - f) (m : asif_m64_shift_odd (wide qh 0#64) d = wide mh ml)
    (g : (s == t) = false) (o : borrowOut ph mh (BitVec.ult pl ml) = false) :
    Ends (ph - mh - bit64 (BitVec.ult pl ml)) (pl - ml) e s out := by
  unfold Start at st
  dsimp only at st
  rw [c, Bool.cond_false, add_more (hd ▸ m) g o] at st
  exact st

end

/-! The tests of the machines on the ways where the shifted term is `0, 1`. -/

theorem far_third (a : W64) : borrowOut a 0#64 (!(1#64 == 0#64)) = (a == 0#64) := by
  unfold borrowOut
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← BitVec.toNat_inj]
  change a.toNat < 0 + 1 ↔ a.toNat = 0
  omega
theorem far_product (a b : W64) :
    borrowOut a 0#64 (BitVec.ult b 1#64) = (a == 0#64 && b == 0#64) := by
  rw [ult_one, ← far_third a]
  cases b == 0#64
  · rw [Bool.and_false]; exact decide_eq_false (Nat.not_lt_zero _)
  · rw [Bool.and_true]; rfl
theorem one_ult (x : W64) : BitVec.ult 1#64 x = !BitVec.ult x 2#64 := by
  unfold BitVec.ult
  rw [← decide_not, decide_eq_decide, show (1#64).toNat = 1 from rfl,
    show (2#64).toNat = 2 from rfl]
  omega
/-- The same difference as AArch64 computes it. -/
theorem minus_arm (a : W64) (c : Bool) : 0#64 - a - bit64 (!c) = ~~~a + bit64 c := by
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  cases c <;> simp only [Bool.not_false, Bool.not_true, bit64, Bool.cond_true, Bool.cond_false,
    BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat] <;> omega

theorem sub_beq (a b : W64) : (a - b == 0#64) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h; rw [← BitVec.sub_add_cancel a b, h, BitVec.zero_add]
  · rintro rfl; exact BitVec.sub_self _

theorem zero_sub_beq (a : W64) : (0#64 - a == 0#64) = (a == 0#64) := by
  rw [sub_beq, Bool.beq_comm]
theorem one_beq (a : W64) : (1#64 == a) = (a == 1#64) := Bool.beq_comm ..
theorem ones_beq (a : W64) : (a + 1#64 == 0#64) = (a == 0xffffffffffffffff#64) := by
  rw [← sub_beq a 0xffffffffffffffff#64, BitVec.sub_eq_add_neg]
  rfl

/-! The exponents. -/

theorem count_third (e f : W64) : f - e + 0x432#64 = f + 0x466#64 - (e + 52#64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem count_product (e f : W64) : e - f - 0x432#64 = e + 52#64 - (f + 0x466#64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem exponent_third (f n : W64) : f - n + 0x467#64 = f + 0x466#64 - (n - 1#64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem exponent_product (e n : W64) : e - n + 53#64 = e + 52#64 - (n - 1#64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### The arguments that are no positive finite magnitudes -/

section
variable {x y z : W64}

theorem special_product (h : ¬ (Number (x &&& 0x7fffffffffffffff#64) ∧
    Number (y &&& 0x7fffffffffffffff#64))) : as_if_fma_cr x y z = dadd (dmul x y) z := by
  have k : (BitVec.ule 0x7fefffffffffffff#64 ((x &&& 0x7fffffffffffffff#64) - 1#64) ||
      BitVec.ule 0x7fefffffffffffff#64 ((y &&& 0x7fffffffffffffff#64) - 1#64)) = true := by
    rw [← Bool.not_eq_false, Bool.or_eq_false_iff]
    exact fun c => h ⟨AsIf.Math64.Fma.special_word.mp c.1, AsIf.Math64.Fma.special_word.mp c.2⟩
  unfold as_if_fma_cr
  dsimp only
  rw [k, Bool.cond_true]

theorem special_third (hx : Number (x &&& 0x7fffffffffffffff#64))
    (hy : Number (y &&& 0x7fffffffffffffff#64))
    (h : ¬ (z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000) :
    as_if_fma_cr x y z = dadd x z := by
  have k : BitVec.ule 0x7ff0000000000000#64 (z &&& 0x7fffffffffffffff#64) = true := by
    rw [BitVec.ule, decide_eq_true_iff]; exact Nat.not_lt.mp h
  unfold as_if_fma_cr
  dsimp only
  rw [AsIf.Math64.Fma.special_word.mpr hx, AsIf.Math64.Fma.special_word.mpr hy, Bool.or_self,
    Bool.cond_false, k, Bool.cond_true]

theorem special_zero (hx : Number (x &&& 0x7fffffffffffffff#64))
    (hy : Number (y &&& 0x7fffffffffffffff#64))
    (h : (z &&& 0x7fffffffffffffff#64 == 0#64) = true) : as_if_fma_cr x y z = dmul x y := by
  have k : BitVec.ule 0x7ff0000000000000#64 (z &&& 0x7fffffffffffffff#64) = false := by
    rw [eq_of_beq h]; decide
  unfold as_if_fma_cr
  dsimp only
  rw [AsIf.Math64.Fma.special_word.mpr hx, AsIf.Math64.Fma.special_word.mpr hy, Bool.or_self,
    Bool.cond_false, k, Bool.cond_false, h, Bool.cond_true]

theorem exponent_test (z : W64) : (z >>> 52 &&& 0x7ff#64).ult 0x7ff#64 = true ↔
    (z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := by
  rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_and, BitVec.toNat_and,
    show (0x7ff#64).toNat = 2^11 - 1 from rfl,
    show (0x7fffffffffffffff#64).toNat = 2^63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem number_third (h : (z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000)
    (k : (z &&& 0x7fffffffffffffff#64 == 0#64) = false) :
    Number (z &&& 0x7fffffffffffffff#64) :=
  ⟨Nat.pos_of_ne_zero fun c => beq_eq_false_iff_ne.mp k (BitVec.eq_of_toNat_eq c), h⟩

theorem Number.call {a : W64} (h : Number a) : 0 < a.toNat ∧ a.toNat < 9223372036854775808 :=
  ⟨h.1, Nat.lt_trans h.2 (by decide)⟩

end

end AsIf.Machine.Math64.Fma
