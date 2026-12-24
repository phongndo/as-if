import AsIf.Machine.Proof
import AsIf.Machine.Math64.CbrtPublic
import AsIf.Machine.Math64.Hypot
import AsIf.Math64.Hypot

/-!
What the proofs of `as_if_hypot_cr` on both machines share: the operands, the sum of the squares in
two words, and the choice between the guess and the search.
-/

namespace AsIf.Machine.Math64.Hypot

open AsIf.Machine.Sym AsIf.Math64

/-! ### The operands -/

/-- The larger and the smaller magnitude. -/
def larger (x y : W64) : W64 :=
  bif BitVec.ult (y &&& 0x7fffffffffffffff#64) (x &&& 0x7fffffffffffffff#64) then
    x &&& 0x7fffffffffffffff#64 else y &&& 0x7fffffffffffffff#64
def smaller (x y : W64) : W64 :=
  bif BitVec.ult (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64) then
    x &&& 0x7fffffffffffffff#64 else y &&& 0x7fffffffffffffff#64

/-- The significand and the exponent of a magnitude. -/
def digits (a : W64) : W64 := bif BitVec.ult a 0x10000000000000#64 then a &&& 0xfffffffffffff#64
  else (a &&& 0xfffffffffffff#64) + 0x10000000000000#64
def power (a : W64) : W64 := bif BitVec.ult a 0x10000000000000#64 then 0#64 else a >>> 52 - 1#64

theorem larger_eq (u v : W64) : cond (BitVec.ult u v) v u = cond (BitVec.ult v u) u v := by
  unfold BitVec.ult
  by_cases a : u.toNat < v.toNat
  · rw [decide_eq_true a, decide_eq_false (by omega)]; rfl
  · by_cases b : v.toNat < u.toNat
    · rw [decide_eq_false a, decide_eq_true b]; rfl
    · rw [decide_eq_false a, decide_eq_false b, Bool.cond_false, Bool.cond_false]
      exact BitVec.eq_of_toNat_eq (by omega)

theorem parts_eq (a : W64) : cond (a >>> 52 != 0#64)
    ((a &&& 0xfffffffffffff#64) + 0x10000000000000#64, a >>> 52 - 1#64)
    (a &&& 0xfffffffffffff#64, a >>> 52) = (digits a, power a) := by
  have e : (a >>> 52 != 0#64) = !BitVec.ult a 0x10000000000000#64 := by
    rw [bne, Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', beq_eq_false_iff_ne,
      BitVec.ult, decide_eq_false_iff_not, Ne, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (0x10000000000000#64).toNat = 2^52 from rfl,
      show (0#64).toNat = 0 from rfl]
    omega
  unfold digits power
  cases c : BitVec.ult a 0x10000000000000#64
  · rw [e, c]; rfl
  · have z : a >>> 52 = 0#64 := by rwa [c, Bool.not_true, bne_eq_false_iff_eq] at e
    rw [e, c, z]; rfl

theorem digits_lt (a : W64) : (digits a).toNat < 2^53 := by
  have h : (a &&& 0xfffffffffffff#64).toNat < 2^52 := by
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  unfold digits
  cases BitVec.ult a 0x10000000000000#64
  · rw [Bool.cond_false, BitVec.toNat_add, show (0x10000000000000#64).toNat = 2^52 from rfl]
    omega
  · rw [Bool.cond_true]; omega

theorem digits_pos {a : W64} (h : 0 < a.toNat) : 1 ≤ (digits a).toNat := by
  have e : (a &&& 0xfffffffffffff#64).toNat = a.toNat % 2^52 := by
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold digits
  cases c : BitVec.ult a 0x10000000000000#64
  · rw [Bool.cond_false, BitVec.toNat_add, e, show (0x10000000000000#64).toNat = 2^52 from rfl]
    omega
  · rw [BitVec.ult, decide_eq_true_iff, show (0x10000000000000#64).toNat = 2^52 from rfl] at c
    rw [Bool.cond_true, e]; omega

theorem smaller_le (x y : W64) : (smaller x y).toNat ≤ (larger x y).toNat := by
  unfold smaller larger BitVec.ult
  generalize x &&& 0x7fffffffffffffff#64 = u
  generalize y &&& 0x7fffffffffffffff#64 = v
  by_cases a : u.toNat < v.toNat
  · rw [decide_eq_true a, decide_eq_false (by omega), Bool.cond_true, Bool.cond_false]; omega
  · rw [decide_eq_false a, Bool.cond_false]
    by_cases b : v.toNat < u.toNat
    · rw [decide_eq_true b, Bool.cond_true]; omega
    · rw [decide_eq_false b, Bool.cond_false]; omega

theorem names {x y : W64} :
    cond (BitVec.ult (y &&& 0x7fffffffffffffff#64) (x &&& 0x7fffffffffffffff#64))
      (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64) = larger x y ∧
    cond (BitVec.ult (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64))
      (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64) = smaller x y := ⟨rfl, rfl⟩

/-- The function for numbers. -/
theorem hypot_number {x y : W64} (h : BitVec.ult (larger x y) 0x7ff0000000000000#64 = true) :
    as_if_hypot_cr x y = AsIf.Math64.Hypot.main (larger x y) (smaller x y) (digits (larger x y))
      (digits (smaller x y)) (power (larger x y)) (power (smaller x y)) := by
  have k : BitVec.ule 0x7ff0000000000000#64 (larger x y) = false := by
    rw [BitVec.ult, decide_eq_true_iff] at h
    rw [BitVec.ule, decide_eq_false_iff_not]
    exact Nat.not_le.mpr h
  unfold as_if_hypot_cr
  dsimp only
  rw [larger_eq, names.1, names.2, k, Bool.cond_false, parts_eq, parts_eq]
  rfl

/-- The function for an infinity or a NaN. -/
theorem hypot_special {x y : W64} (h : BitVec.ult (larger x y) 0x7ff0000000000000#64 = false) :
    as_if_hypot_cr x y = cond (larger x y == 0x7ff0000000000000#64 ||
      smaller x y == 0x7ff0000000000000#64) 0x7ff0000000000000#64 (dadd x y) := by
  have k : BitVec.ule 0x7ff0000000000000#64 (larger x y) = true := by
    rw [BitVec.ult, decide_eq_false_iff_not] at h
    rw [BitVec.ule, decide_eq_true_iff]
    exact Nat.not_lt.mp h
  unfold as_if_hypot_cr
  dsimp only
  rw [larger_eq]
  rw [names.1, names.2, k, Bool.cond_true]

/-! ### The sum of the squares -/

/-- `asif_m64_hypot_sum`, for the numbers `M = 2m`, `N = 2n` and the shift `s = 2d`. -/
def sum (M N : W64) (s : Nat) : Sradicand :=
  let l := shrLo (mulhu N N) (N * N) s
  let h := mulhu N N >>> s + mulhu M M + bit64 (carryOut l (M * M) false)
  ⟨h ++ (l + M * M), N * N &&& 1#64 <<< s - 1#64, h >>> 44⟩

theorem sum_eq {m n d : W64} (hd : d.toNat ≤ 26) :
    asif_m64_hypot_sum m n d = sum (2#64 * m) (2#64 * n) (2 * d.toNat) := by
  have top (h l : W64) : (wide h l >>> 108).setWidth 64 = h >>> 44 := by
    apply BitVec.eq_of_toNat_eq
    have := h.isLt
    have := l.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, wide_toNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have ed : (2#64 * d).toNat = 2 * d.toNat := AsIf.Math64.Hypot.twice (by omega)
  unfold asif_m64_hypot_sum sum
  dsimp only
  rw [square_wide, square_wide, ed, wide_low, wide_shr, BitVec.add_comm (wide _ _), wide_add, top]
  rfl

theorem sum_small {m n d : W64} (hm : m.toNat < 2^53) (hn : n.toNat < 2^53) (hd : d.toNat ≤ 26) :
    (asif_m64_hypot_sum m n d).g.toNat ≤ 1 := by
  obtain ⟨p, -, g⟩ := AsIf.Math64.Hypot.sum_parts hm hn hd
  have := AsIf.Math64.Hypot.square_lt hm
  have := AsIf.Math64.Hypot.square_lt hn
  have := Nat.div_le_self (2*n.toNat * (2*n.toNat)) (2^(2*d.toNat))
  omega

theorem double (x : W64) : x <<< 1 = 2#64 * x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl
theorem double' (x : W64) : x + x = 2#64 * x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64).toNat = 2 from rfl]
  omega

/-! ### The choice -/

/-- The number after the guess `y`: the guess if it passes the two tests. -/
def pick (t : Sradicand) (y : W64) : W64 :=
  cond (!((BitVec.ult y 0x40000000000000#64 && asif_m64_hypot_above t y != 0) &&
    !(asif_m64_hypot_above t (y + 1#64) != 0))) (asif_m64_hypot_search t) y

/-- The result for the exponent `i` and the significand `y`. -/
def clamp (i g y : W64) : W64 :=
  cond (BitVec.ult ((i + g) <<< 52 + y) 0x7ff0000000000000#64) ((i + g) <<< 52 + y)
    0x7ff0000000000000#64

theorem main_near {a b m n i j : W64} (h : (BitVec.ult 26#64 (i - j) || b == 0#64) = false) :
    AsIf.Math64.Hypot.main a b m n i j =
      clamp i (asif_m64_hypot_sum m n (i - j)).g (pick (asif_m64_hypot_sum m n (i - j))
        (asif_m64_hypot_guess m n (i - j) (asif_m64_hypot_sum m n (i - j)).g)) := by
  unfold AsIf.Math64.Hypot.main
  dsimp only
  rw [h, Bool.cond_false]
  rfl
theorem main_far {a b m n i j : W64} (h : (BitVec.ult 26#64 (i - j) || b == 0#64) = true) :
    AsIf.Math64.Hypot.main a b m n i j = a := by
  unfold AsIf.Math64.Hypot.main
  dsimp only
  rw [h, Bool.cond_true]

variable {t : Sradicand} {l h r g y : W64}

theorem pick_big (a : BitVec.ult y 0x40000000000000#64 = false) :
    pick t y = asif_m64_hypot_search t := by
  unfold pick
  rw [a, Bool.false_and, Bool.false_and, Bool.not_false, Bool.cond_true]
theorem pick_low (a : (asif_m64_hypot_above t y != 0) = false) :
    pick t y = asif_m64_hypot_search t := by
  unfold pick
  rw [a, Bool.and_false, Bool.false_and, Bool.not_false, Bool.cond_true]
theorem pick_next (a : (asif_m64_hypot_above t (y + 1#64) != 0) = true) :
    pick t y = asif_m64_hypot_search t := by
  unfold pick
  rw [a, Bool.not_true, Bool.and_false, Bool.not_false, Bool.cond_true]
theorem pick_good (a : BitVec.ult y 0x40000000000000#64 = true)
    (b : (asif_m64_hypot_above t y != 0) = true)
    (c : (asif_m64_hypot_above t (y + 1#64) != 0) = false) : pick t y = y := by
  unfold pick
  rw [a, b, c, Bool.true_and, Bool.not_false, Bool.true_and, Bool.not_true, Bool.cond_false]

/-! One test passes or fails on each way through the comparisons. The word `w` is the odd number. -/

theorem above_below {w : W64} (o : w = odd y g) (e : below w l h = true) :
    (asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) = true := by
  rw [above_eq, ← o, e, Bool.true_or]
theorem above_even {w : W64} (o : w = odd y g) (f : same w l h = true) (k : even r y = true) :
    (asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) = true := by
  rw [above_eq, ← o, f, k, Bool.and_true, Bool.or_true]
theorem above_apart {w : W64} (o : w = odd y g) (e : below w l h = false)
    (f : same w l h = false) : (asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) = false := by
  rw [above_eq, ← o, e, f, Bool.false_and, Bool.false_or]
theorem above_odd {w : W64} (o : w = odd y g) (e : below w l h = false) (k : even r y = false) :
    (asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) = false := by
  rw [above_eq, ← o, e, k, Bool.and_false, Bool.false_or]

/-! ### The forms of the two machines -/

theorem exponent_test (a : W64) :
    BitVec.ult (a >>> 52) 0x7ff#64 = BitVec.ult a 0x7ff0000000000000#64 := by
  unfold BitVec.ult
  rw [decide_eq_decide, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7ff#64).toNat = 0x7ff from rfl,
    show (0x7ff0000000000000#64).toNat = 0x7ff * 2^52 from rfl]
  omega

theorem far_test (d : W64) : BitVec.ult 26#64 d = !BitVec.ult d 27#64 := by
  unfold BitVec.ult
  rw [← decide_not, decide_eq_decide, show (26#64).toNat = 26 from rfl,
    show (27#64).toNat = 27 from rfl]
  omega

theorem near_le {d b : W64} (h : (BitVec.ult 26#64 d || b == 0#64) = false) :
    d.toNat ≤ 26 ∧ 0 < b.toNat := by
  rw [Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne, Ne,
    ← BitVec.toNat_inj] at h
  have h1 : ¬ 26 < d.toNat := h.1
  have h2 : ¬ b.toNat = 0 := h.2
  omega

theorem odd_low (hg : g.toNat ≤ 1) : (y <<< 1 - 1#64) <<< (g.toNat % 64) = odd y g := by
  rw [Math64.twice, Nat.mod_eq_of_lt (by omega)]; rfl
theorem odd_next (hg : g.toNat ≤ 1) :
    (y <<< 1 + 1#64) <<< (g.toNat % 64) = odd (y + 1#64) g := by
  rw [Math64.twice_next, Nat.mod_eq_of_lt (by omega)]; rfl
theorem odd_next' (hg : g.toNat ≤ 1) :
    (y + y + 1#64) <<< (g.toNat % 64) = odd (y + 1#64) g := by
  rw [Math64.twice_next', Nat.mod_eq_of_lt (by omega)]; rfl

theorem next_bit (y : W64) : (y + 1#64).getLsbD 0 = !y.getLsbD 0 := by
  rw [BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_zero, Nat.testBit_zero, BitVec.toNat_add,
    show (1#64).toNat = 1 from rfl, ← decide_not, decide_eq_decide]
  omega

theorem bit_word (c : Bool) : (bit64 c).getLsbD 0 = c := by cases c <;> rfl

/-- The product with a Boolean is a Boolean. -/
theorem bit_and (c : Bool) (x : W64) : (bit64 c &&& x == 0#64) = !(c && x.getLsbD 0) := by
  have k := and_one_beq x
  cases c
  · rw [show bit64 false = 0#64 from rfl, BitVec.zero_and]; rfl
  · rw [show bit64 true = 1#64 from rfl, BitVec.and_comm, k]; rfl

theorem even_low_x86 (r y : W64) : (bit64 (r == 0#64) &&& (y &&& 255#64) == 0#64) = even r y := by
  rw [bit_and, even_eq, BitVec.getLsbD_and, show (255#64).getLsbD 0 = true from rfl, Bool.and_true,
    Bool.not_and]
theorem even_low_arm (r y : W64) :
    (bit64 (r == 0#64) &&& up (lo y) &&& 1#64 == 0#64) = even r y := by
  rw [BitVec.and_assoc, bit_and, even_eq, BitVec.getLsbD_and, show (1#64).getLsbD 0 = true from rfl,
    Bool.and_true, Bool.not_and, show (up (lo y)).getLsbD 0 = y.getLsbD 0 from
      zext_bit 32 (by decide) y]
theorem even_next_x86 (u r y : W64) : (((u &&& 0xffffffffffffff00#64 ||| bit64 !r == 0#64) &&&
    255#64 ||| y &&& 255#64) &&& 1#64 == 0#64) = !even r (y + 1#64) := by
  rw [and_one_beq, even_eq, next_bit]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, bit_word,
    show (255#64).getLsbD 0 = true from rfl,
    show (0xffffffffffffff00#64).getLsbD 0 = false from rfl,
    Bool.and_true, Bool.and_false, Bool.false_or, Bool.not_not]
theorem even_next_arm (r y : W64) : (((bit64 !r == 0#64) ||| up (lo y)) &&& 1#64 == 0#64) =
    !even r (y + 1#64) := by
  rw [and_one_beq, even_eq, next_bit, BitVec.getLsbD_or, bit_word, Bool.not_not,
    show (up (lo y)).getLsbD 0 = y.getLsbD 0 from zext_bit 32 (by decide) y]

theorem exponent_sum (i g : W64) : up (lo i + lo g) <<< 52 = (i + g) <<< 52 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_up, BitVec.toNat_add, BitVec.toNat_add,
    lo_toNat, lo_toNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem exit_x86 {i z out : W64} (source : out = clamp i g (pick t y)) (e : pick t y = z) :
    (let x := up (lo i + lo g) <<< 52 + z
     bif BitVec.ult x 0x7ff0000000000000#64 then x else 0x7ff0000000000000#64) = out := by
  rw [source, e, exponent_sum]; rfl
theorem exit_arm {i z out : W64} (source : out = clamp i g (pick t y)) (e : pick t y = z) :
    (let x := z + up (lo i + lo g) <<< 52
     bif BitVec.ult x 0x7ff0000000000000#64 then x else 0x7ff0000000000000#64) = out := by
  rw [source, e, exponent_sum, BitVec.add_comm z]; rfl

/-! The shift counts. -/

theorem count_x86 {i j : W64} (hd : (i - j).toNat ≤ 26) :
    (lo i - lo j + (lo i - lo j)).toNat = 2 * (i - j).toNat := by
  rw [BitVec.toNat_sub] at hd ⊢
  rw [BitVec.toNat_add, BitVec.toNat_sub, lo_toNat, lo_toNat]
  omega

theorem sum_x86 {m n i j : W64} (hd : (i - j).toNat ≤ 26) :
    let w := lo i - lo j + (lo i - lo j)
    let l := shrLo (mulhu (n + n) (n + n)) ((n + n) * (n + n)) (w.toNat % 128)
    let h := mulhu (n + n) (n + n) >>> (w.toNat % 128) + mulhu (m + m) (m + m) +
      bit64 (carryOut l ((m + m) * (m + m)) false)
    asif_m64_hypot_sum m n (i - j) = ⟨h ++ (l + (m + m) * (m + m)),
      bif BitVec.ult (w &&& 255#32) 64#32 then (n + n) * (n + n) &&& 1#64 <<< (w.toNat % 64) - 1#64
        else (n + n) * (n + n), h >>> 44⟩ := by
  intro w
  have e : w.toNat = 2 * (i - j).toNat := count_x86 hd
  have small : BitVec.ult (w &&& 255#32) 64#32 = true := by
    rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_and, show (255#32).toNat = 2^8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (64#32).toNat = 64 from rfl]
    omega
  rw [sum_eq hd, small, show w.toNat % 128 = 2 * (i - j).toNat by omega,
    show w.toNat % 64 = 2 * (i - j).toNat by omega, double', double']
  rfl

theorem sum_arm {m n d : W64} (hd : d.toNat ≤ 26) :
    let x := mulhu (n <<< 1) (n <<< 1)
    let c := d <<< 1 &&& 62#64
    let l := bif decide ((d <<< 1).toNat % 128 < 64) then
        x <<< 1 <<< (63 - (lo d <<< 1).toNat % 64) ||| (n <<< 1 * n <<< 1) >>> (c.toNat % 64)
      else x >>> (c.toNat % 64)
    let h := (bif decide ((d <<< 1).toNat % 128 < 64) then x >>> (c.toNat % 64) else 0#64) +
      mulhu (m <<< 1) (m <<< 1) + bit64 (carryOut l (m <<< 1 * m <<< 1) false)
    asif_m64_hypot_sum m n d = ⟨h ++ (l + m <<< 1 * m <<< 1),
      n <<< 1 * n <<< 1 &&& ~~~(0xffffffffffffffff#64 <<< ((d <<< 1).toNat % 64)), h >>> 44⟩ := by
  intro x c
  have e : (d <<< 1).toNat = 2 * d.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e' : (lo d <<< 1).toNat = 2 * d.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, lo_toNat]; omega
  have ec : c.toNat % 64 = 2 * d.toNat := by
    have key : ∀ k ≤ 26, (BitVec.ofNat 64 k <<< 1 &&& 62#64).toNat % 64 = 2 * k := by decide
    have := key d.toNat hd
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have mask : ~~~(0xffffffffffffffff#64 <<< (2 * d.toNat)) = 1#64 <<< (2 * d.toNat) - 1#64 := by
    have key : ∀ k ≤ 26, ~~~(0xffffffffffffffff#64 <<< (2 * k)) = 1#64 <<< (2 * k) - 1#64 := by
      decide
    exact key _ hd
  have half := shrLo_of (h := x) (l := n <<< 1 * n <<< 1) (n := 2 * d.toNat)
    (m := 2 * d.toNat) (k := 63 - 2 * d.toNat) (by omega) (by omega)
  rw [sum_eq hd, e, e', ec, show 2 * d.toNat % 64 = 2 * d.toNat by omega, mask, half,
    decide_eq_true (show 2 * d.toNat % 128 < 64 by omega), Bool.cond_true,
    show 2 * d.toNat % 128 = 2 * d.toNat by omega]
  show _ = _
  rw [show x = mulhu (n <<< 1) (n <<< 1) from rfl, double, double]
  rfl

end AsIf.Machine.Math64.Hypot
