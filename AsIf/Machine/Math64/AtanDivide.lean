import AsIf.Machine.Math64.Div128
import AsIf.Machine.ArithSum

/-!
The loop that LLVM writes in place of a call when it divides a number of 128 bits. The PTX module
has it in `asif_m64_atan2_tiny`.

Each step shifts the remainder and the dividend left by one bit and subtracts the divisor where it
fits. The bit of the quotient that a step finds stays in a register of its own, and the next step
shifts it in below the dividend. `Going` is the invariant.
-/

namespace AsIf.Machine.Divide

open AsIf.Math64

/-- What holds with `n` steps to go, for the dividend `N`, the divisor `d` and the remainder `r`.
`x` has the bits of the dividend that are left, and below them the bits of the quotient without the
last one, which is `c`. -/
def Going (N d x c r n : Nat) : Prop :=
  c ≤ 1 ∧ r < d ∧ ∃ rest q, rest < 2^n ∧ 2 * q + c < 2^(128-n) ∧ x = rest * 2^(128-n) + q ∧
    ((2 * q + c) * d + r) * 2^n + rest = N

/-- The start, after the steps in which the quotient has only zeros. -/
theorem going_first {N d n : Nat} (h : N / 2^n < d) :
    Going N d (N % 2^n * 2^(128-n)) 0 (N / 2^n) n :=
  ⟨by decide, h, N % 2^n, 0, Nat.mod_lt _ (Nat.two_pow_pos n), Nat.two_pow_pos _, rfl, by
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_add, Nat.mul_comm]
    exact Nat.div_add_mod N (2^n)⟩

/-- One step. `c'` is the next bit of the quotient, and `x / 2^127` the next bit of the dividend. -/
theorem going_step {N d x c r n c' r' : Nat} (h : Going N d x c r (n+1)) (hn : n < 127)
    (hc : c' = if d ≤ 2 * r + x / 2^127 then 1 else 0) (hr : r' + c' * d = 2 * r + x / 2^127) :
    Going N d (x % 2^127 * 2 + c) c' r' n := by
  obtain ⟨c1, lt, rest, q, h1, h2, rfl, rfl⟩ := h
  have p1 : 2^(128-n) = 2 * 2^(128-(n+1)) := by
    rw [show 128 - n = 128 - (n+1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have p2 : 2^n * 2^(128-(n+1)) = 2^127 := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.pow_succ] at h1
  generalize 2^(128-(n+1)) = P at *
  have s := Nat.div_add_mod rest (2^n)
  have t : rest / 2^n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
  have u := Nat.mod_lt rest (Nat.two_pow_pos n)
  generalize rest / 2^n = top at *
  generalize rest % 2^n = left at *
  have w : left * P + q < 2^127 := by
    have : (left + 1) * P ≤ 2^n * P := Nat.mul_le_mul_right _ u
    rw [Nat.add_mul] at this
    omega
  have e : rest * P = top * 2^127 + left * P := by
    rw [← s, Nat.add_mul, Nat.mul_comm (2^n) top, Nat.mul_assoc, p2]
  have hx : (rest * P + q) / 2^127 = top := by rw [e]; omega
  have hy : (rest * P + q) % 2^127 = left * P + q := by rw [e]; omega
  rw [hx] at hc hr
  rw [hy]
  have cl : c' ≤ 1 := by rw [hc]; split <;> omega
  refine ⟨cl, ?_, left, 2 * q + c, u, by omega, ?_, ?_⟩
  · split at hc <;> subst hc <;> omega
  · rw [p1, show left * (2 * P) = 2 * (left * P) by rw [Nat.mul_left_comm]]
    omega
  · have : (2 * (2 * q + c) + c') * d + r' = 2 * ((2 * q + c) * d + r) + top := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    rw [this, Nat.pow_succ, Nat.add_mul, ← s, Nat.mul_comm (2^n) top]
    rw [show ((2 * q + c) * d + r) * (2^n * 2) = 2 * ((2 * q + c) * d + r) * 2^n by
      rw [Nat.mul_comm (2^n) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]]
    omega

/-- After the last step. -/
theorem going_done {N d x c r : Nat} (h : Going N d x c r 0) :
    2 * x + c = N / d ∧ 2 * x + c < 2^128 := by
  obtain ⟨-, lt, rest, q, h1, h2, rfl, rfl⟩ := h
  have : rest = 0 := by omega
  subst this
  simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  rw [Nat.mul_comm _ d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]
  exact ⟨rfl, h2⟩

/-! ### The words of the PTX text -/

open AsIf.Machine.Div128

/-- The words `h, l` shifted left by one bit: the upper one, from its halves. -/
def shl1 (h l : W64) : W64 :=
  up (lo h <<< 1 ||| bit (BitVec.slt l 0#64)) |||
    up (lo (h >>> 32) <<< 1 ||| bit (BitVec.slt (lo h) 0#32)) <<< 32

theorem shl1_fold (h l : W64) : up (lo h <<< 1 ||| bit (BitVec.slt l 0#64)) |||
    up (lo (h >>> 32) <<< 1 ||| bit (BitVec.slt (lo h) 0#32)) <<< 32 = shl1 h l := rfl

theorem or_low {w : Nat} {x y : BitVec w} (i : Nat) (hx : x.toNat % 2^i = 0)
    (hy : y.toNat < 2^i) : (x ||| y).toNat = x.toNat + y.toNat := by
  obtain ⟨z, e⟩ := Nat.dvd_of_mod_eq_zero hx
  rw [BitVec.toNat_or, e, ← Nat.two_pow_add_eq_or_of_lt hy]

theorem sign_toNat {w : Nat} (x : BitVec (w+1)) :
    (BitVec.slt x 0#(w+1)).toNat = x.toNat / 2^w := by
  have l := x.isLt
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, Nat.add_sub_cancel]
  rw [Nat.pow_succ] at l
  by_cases h : 2^w ≤ x.toNat
  · rw [decide_eq_true h]
    exact (Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)).symm
  · rw [decide_eq_false h, Nat.div_eq_of_lt (by omega)]; rfl

theorem shl1_half (a : W) (p : Bool) :
    (a <<< 1 ||| bit p).toNat = a.toNat % 2^31 * 2 + p.toNat := by
  have e : (a <<< 1).toNat = a.toNat % 2^31 * 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have b : (bit p).toNat = p.toNat := by cases p <;> rfl
  have := Bool.toNat_lt p
  rw [or_low 1 (by omega) (by omega), e, b]

theorem shl1_toNat (h l : W64) :
    (shl1 h l).toNat = h.toNat % 2^63 * 2 + l.toNat / 2^63 := by
  have lt := h.isLt
  have e0 : (lo h).toNat = h.toNat % 2^32 := BitVec.toNat_setWidth ..
  have e1 : (lo (h >>> 32)).toNat = h.toNat / 2^32 := by
    show (BitVec.setWidth 32 (h >>> 32)).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have s := sign_toNat (w := 31) (lo h)
  have t := sign_toNat (w := 63) l
  have a := shl1_half (lo h) (BitVec.slt l 0#64)
  have b := shl1_half (lo (h >>> 32)) (BitVec.slt (lo h) 0#32)
  rw [t, e0] at a
  rw [s, e1, e0] at b
  have ll := l.isLt
  unfold shl1
  have u : (up (lo (h >>> 32) <<< 1 ||| bit (BitVec.slt (lo h) 0#32)) <<< 32).toNat =
      (lo (h >>> 32) <<< 1 ||| bit (BitVec.slt (lo h) 0#32)).toNat * 2^32 := by
    rw [BitVec.toNat_shiftLeft, toNat_up, Nat.shiftLeft_eq]; omega
  rw [BitVec.or_comm, or_low 32 (by omega) (by rw [toNat_up]; omega), u, toNat_up, a, b]
  omega

theorem low_toNat {c x : W64} (h : c.toNat ≤ 1) :
    (c ||| x <<< 1).toNat = x.toNat % 2^63 * 2 + c.toNat := by
  have e : (x <<< 1).toNat = x.toNat % 2^63 * 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.or_comm, or_low 1 (by omega) (by omega), e]

/-- All ones where the divisor fits, from the sign of `d - 1 - s` in two words. -/
theorem mask_eq {d s0 s1 : W64} (hd : 0 < d.toNat) (h : s1.toNat ≤ 1) :
    (0#64 - s1 - bit64 (BitVec.ult (d - 1#64) s0)).sshiftRight 63 =
      bif decide (d.toNat ≤ s1.toNat * 2^64 + s0.toNat) then 0xffffffffffffffff#64 else 0#64 := by
  have l := d.isLt
  rcases (by omega : s1.toNat = 0 ∨ s1.toNat = 1) with z | z
  · obtain rfl : s1 = 0#64 := BitVec.eq_of_toNat_eq z
    rw [show BitVec.ult (d - 1#64) s0 = decide (d.toNat ≤ (0#64).toNat * 2^64 + s0.toNat) by
      refine decide_eq_decide.mpr ?_
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega]
    cases decide (d.toNat ≤ (0#64).toNat * 2^64 + s0.toNat) <;> decide
  · obtain rfl : s1 = 1#64 := BitVec.eq_of_toNat_eq z
    rw [decide_eq_true (by rw [z]; omega)]
    cases BitVec.ult (d - 1#64) s0 <;> decide

/-- **The start** for a dividend `t * 2^64 + (2^64 - 1)`, two or three steps after its
upper word. -/
theorem start {t d x0 x1 r0 r1 n : W64} (i : Nat) (hi : i = 2 ∨ i = 3) (h : t.toNat / 2^i < d.toNat)
    (h1 : x1 = t <<< (64 - i) ||| 0xffffffffffffffff#64 >>> i)
    (h0 : x0 = 0xffffffffffffffff#64 <<< (64 - i)) (g1 : r1 = 0#64) (g0 : r0 = t >>> i)
    (hn : n = BitVec.ofNat 64 (64 + i)) :
    Going (t ++ 0xffffffffffffffff#64 : W128).toNat d.toNat (x1.toNat * 2^64 + x0.toNat)
      (0#64).toNat (r1.toNat * 2^64 + r0.toNat) n.toNat := by
  subst h1 h0 g1 g0 hn
  have e : (t ++ 0xffffffffffffffff#64 : W128).toNat = t.toNat * 2^64 + 0xffffffffffffffff :=
    wide_toNat ..
  have lt := t.isLt
  rcases hi with rfl | rfl
  · have g := going_first (N := (t ++ 0xffffffffffffffff#64 : W128).toNat) (d := d.toNat) (n := 66)
      (by rw [e]; omega)
    rw [or_low 62 (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (by decide),
      show (0xffffffffffffffff#64 >>> 2).toNat = 2^62 - 1 from rfl,
      show (0xffffffffffffffff#64 <<< (64 - 2) : W64).toNat = 3 * 2^62 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have x : (t ++ 0xffffffffffffffff#64 : W128).toNat % 2^66 * 2^(128-66) =
        (t.toNat * 2^(64-2) % 2^64 + (2^62 - 1)) * 2^64 + 3 * 2^62 := by
      rw [e]; omega
    have r : (t ++ 0xffffffffffffffff#64 : W128).toNat / 2^66 =
        (0#64).toNat * 2^64 + t.toNat / 2^2 := by
      rw [e, show (0#64).toNat = 0 from rfl]; omega
    rw [x, r] at g
    exact g
  · have g := going_first (N := (t ++ 0xffffffffffffffff#64 : W128).toNat) (d := d.toNat) (n := 67)
      (by rw [e]; omega)
    rw [or_low 61 (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (by decide),
      show (0xffffffffffffffff#64 >>> 3).toNat = 2^61 - 1 from rfl,
      show (0xffffffffffffffff#64 <<< (64 - 3) : W64).toNat = 7 * 2^61 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have x : (t ++ 0xffffffffffffffff#64 : W128).toNat % 2^67 * 2^(128-67) =
        (t.toNat * 2^(64-3) % 2^64 + (2^61 - 1)) * 2^64 + 7 * 2^61 := by
      rw [e]; omega
    have r : (t ++ 0xffffffffffffffff#64 : W128).toNat / 2^67 =
        (0#64).toNat * 2^64 + t.toNat / 2^3 := by
      rw [e, show (0#64).toNat = 0 from rfl]; omega
    rw [x, r] at g
    exact g

theorem shift_pair (h l b c : Nat) (hl : l < 2^64) :
    (h % 2^63 * 2 + l / 2^63) * 2^64 + (l % 2^63 * 2 + c) = (h * 2^64 + l) % 2^127 * 2 + c ∧
      (h * 2^64 + l) / 2^127 = h / 2^63 ∧
      (h = 0 → (h % 2^63 * 2 + l / 2^63) * 2^64 + (l % 2^63 * 2 + b / 2^63) =
        2 * (h * 2^64 + l) + b / 2^63) := by omega

/-- The remainder of a step in two words. -/
theorem rest_pair {a b d : W64} (hd : 0 < d.toNat) (h : a.toNat * 2^64 + b.toNat < 2 * d.toNat)
    (f : d.toNat ≤ a.toNat * 2^64 + b.toNat) :
    (a - bit64 (BitVec.ult b d)).toNat * 2^64 + (b - d).toNat + 1 * d.toNat =
      a.toNat * 2^64 + b.toNat := by
  have ld := d.isLt
  have la := a.isLt
  have lb := b.isLt
  by_cases q : b.toNat < d.toNat
  · rw [show BitVec.ult b d = true from decide_eq_true q, BitVec.toNat_sub, BitVec.toNat_sub,
      show (bit64 true).toNat = 1 from rfl]
    omega
  · rw [show BitVec.ult b d = false from decide_eq_false q, BitVec.toNat_sub, BitVec.toNat_sub,
      show (bit64 false).toNat = 0 from rfl]
    omega

/-- **One step** in words. -/
theorem step {N : Nat} {d c n r0 r1 x0 x1 v : W64}
    (g : Going N d.toNat (x1.toNat * 2^64 + x0.toNat) c.toNat (r1.toNat * 2^64 + r0.toNat) n.toNat)
    (h0 : 0 < n.toNat) (h1 : n.toNat ≤ 127)
    (hv : v = (0#64 - shl1 r1 r0 - bit64 (BitVec.ult (d - 1#64) (shl1 r0 x1))).sshiftRight 63) :
    Going N d.toNat ((shl1 x1 x0).toNat * 2^64 + (c ||| x0 <<< 1).toNat) (v &&& 1#64).toNat
      ((shl1 r1 r0 - bit64 (BitVec.ult (shl1 r0 x1) (v &&& d))).toNat * 2^64 +
        (shl1 r0 x1 - (v &&& d)).toNat) (n - 1#64).toNat := by
  have ld := d.isLt
  have c1 := g.1
  have lt := g.2.1
  have z : r1.toNat = 0 := by omega
  obtain ⟨x, x', -⟩ := shift_pair x1.toNat x0.toNat 0 c.toNat x0.isLt
  obtain ⟨-, -, e⟩ := shift_pair r1.toNat r0.toNat x1.toNat 0 r0.isLt
  have e := e z
  rw [← shl1_toNat, ← shl1_toNat, ← x'] at e
  rw [← shl1_toNat, ← low_toNat c1] at x
  have top : (x1.toNat * 2^64 + x0.toNat) / 2^127 ≤ 1 := by
    have := x1.isLt
    omega
  have hn : (n - 1#64).toNat + 1 = n.toNat := by
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  rw [x]
  rw [← hn] at g
  have b0 := (shl1 r0 x1).isLt
  have two : (shl1 r1 r0).toNat * 2^64 + (shl1 r0 x1).toNat < 2 * d.toNat := by
    rw [e]
    generalize (x1.toNat * 2^64 + x0.toNat) / 2^127 = t at top ⊢
    omega
  have pos : 0 < d.toNat := by omega
  rw [mask_eq pos (by omega)] at hv
  refine going_step g (by omega) ?_ ?_ <;> rw [← e, hv] <;>
    by_cases f : d.toNat ≤ (shl1 r1 r0).toNat * 2^64 + (shl1 r0 x1).toNat
  · rw [decide_eq_true f, ite_eq_left f]; rfl
  · rw [decide_eq_false f, ite_eq_right f]; rfl
  · rw [decide_eq_true f, Bool.cond_true, show 0xffffffffffffffff#64 &&& d = d from
      BitVec.allOnes_and, show (0xffffffffffffffff#64 &&& 1#64).toNat = 1 from rfl]
    exact rest_pair pos two f
  · rw [decide_eq_false f, Bool.cond_false, BitVec.zero_and, BitVec.zero_and,
      show BitVec.ult (shl1 r0 x1) 0#64 = false from decide_eq_false (Nat.not_lt_zero _),
      BitVec.sub_zero, show bit64 false = 0#64 from rfl, BitVec.sub_zero,
      show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]

/-- **After the last step** the code shifts once more and adds the last bit. -/
theorem done {N : Nat} {d c r x0 x1 : W64} {k : Nat}
    (g : Going N d.toNat (x1.toNat * 2^64 + x0.toNat) c.toNat k 0) (e : r = x0 <<< 1 + c) :
    (shl1 x1 x0 ++ r).toNat = N / d.toNat := by
  obtain ⟨h, l⟩ := going_done g
  have c1 := g.1
  have k0 := x0.isLt
  rw [wide_toNat, shl1_toNat, e, BitVec.add_comm, ← or_eq_add, low_toNat c1, ← h]
  · omega
  · apply BitVec.eq_of_toNat_eq
    rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with z | z
    · rw [show c = 0#64 from BitVec.eq_of_toNat_eq z, BitVec.zero_and]
    · rw [show c = 1#64 from BitVec.eq_of_toNat_eq z, BitVec.and_comm, BitVec.toNat_and,
        show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq]
      show _ = 0
      omega

end AsIf.Machine.Divide
