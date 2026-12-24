import AsIf.Machine.Lift

/-!
The arithmetic of `__udivti3` and `__umodti3` in machine code, for x86-64 and AArch64.

The images need them only for a divisor below `2^64`. x86 divides twice. AArch64 divides the high
word, and then finds the 64 bits of the low word of the quotient one after the other. `Going` is the
invariant of that loop.
-/

namespace AsIf.Machine.Div128

open AsIf.Math64

/-- The words of the quotient of `b * 2^64 + a` by `e * 2^64 + d`. -/
def quotient : Nat → List W64 → W64
  | 0, [a, b, d, e] => (udiv (b ++ a) (e ++ d)).setWidth 64
  | 1, [a, b, d, e] => (udiv (b ++ a) (e ++ d) >>> 64).setWidth 64
  | _, _ => 0#64

/-- The words of the remainder. -/
def remainder : Nat → List W64 → W64
  | 0, [a, b, d, e] => (urem (b ++ a) (e ++ d)).setWidth 64
  | 1, [a, b, d, e] => (urem (b ++ a) (e ++ d) >>> 64).setWidth 64
  | _, _ => 0#64

/-- The divisor is below `2^64` and not zero. -/
def Small : List W64 → Prop
  | [_, _, d, e] => e = 0#64 ∧ d ≠ 0#64
  | _ => False

theorem wide_toNat (hi lo : W64) : (hi ++ lo).toNat = hi.toNat * 2^64 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt lo.isLt]

theorem word_wide {lo hi : W64} {x : W128} (h : x.toNat = hi.toNat * 2^64 + lo.toNat) :
    x.setWidth 64 = lo ∧ (x >>> 64).setWidth 64 = hi := by
  have l := lo.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_setWidth]; omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem wide_small (d : W64) : (0#64 ++ d).toNat = d.toNat := by
  rw [wide_toNat]; simp

/-- From the division of the high word to that of both. -/
theorem div_split {a b d q : Nat} (h : 0 < d) (e : q = (b % d * 2^64 + a) / d) :
    (b * 2^64 + a) / d = b / d * 2^64 + q := by
  have s := Nat.div_add_mod b d
  have r : b * 2^64 + a = (b % d * 2^64 + a) + d * (b / d * 2^64) := by
    rw [← Nat.mul_assoc]
    generalize d * (b / d) = u at *
    omega
  rw [r, Nat.add_mul_div_left _ _ h, ← e, Nat.add_comm]

theorem mod_split {a b d : Nat} : (b * 2^64 + a) % d = (b % d * 2^64 + a) % d := by
  have s := Nat.div_add_mod b d
  have r : b * 2^64 + a = (b % d * 2^64 + a) + d * (b / d * 2^64) := by
    rw [← Nat.mul_assoc]
    generalize d * (b / d) = u at *
    omega
  rw [r, Nat.add_mul_mod_self_left]

/-- The quotient of `r * 2^64 + a` by `d` is one word for `r < d`. -/
theorem div_lt {a r d : Nat} (ha : a < 2^64) (h : r < d) : (r * 2^64 + a) / d < 2^64 := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have : (r+1) * 2^64 ≤ d * 2^64 := Nat.mul_le_mul_right _ h
  rw [Nat.mul_comm (2^64) d]
  omega

/-- The two words of the quotient. -/
theorem quotient_eq {a b d q p : W64} (h : d ≠ 0#64) (hp : p.toNat = b.toNat / d.toNat)
    (hq : q.toNat = (b.toNat % d.toNat * 2^64 + a.toNat) / d.toNat) :
    quotient 0 [a, b, d, 0#64] = q ∧ quotient 1 [a, b, d, 0#64] = p := by
  have h0 : 0 < d.toNat := Nat.pos_of_ne_zero fun c => h (BitVec.eq_of_toNat_eq c)
  apply word_wide
  rw [udiv, BitVec.toNat_udiv, wide_toNat, wide_small, div_split h0 hq, hp]

/-- The two words of the remainder. -/
theorem remainder_eq {a b d r : W64}
    (hr : r.toNat = (b.toNat % d.toNat * 2^64 + a.toNat) % d.toNat) :
    remainder 0 [a, b, d, 0#64] = r ∧ remainder 1 [a, b, d, 0#64] = 0#64 := by
  apply word_wide
  rw [urem, BitVec.toNat_umod, wide_toNat, wide_small, mod_split, ← hr]
  simp

/-! ## x86-64 -/

theorem quot_toNat {r a d : W64} (h : r.toNat < d.toNat) :
    (Tr.quot.eval r a d).toNat = (r.toNat * 2^64 + a.toNat) / d.toNat := by
  simp only [Tr.eval, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (div_lt a.isLt h)

theorem rem_toNat {r a d : W64} (h : d ≠ 0#64) :
    (Tr.rem.eval r a d).toNat = (r.toNat * 2^64 + a.toNat) % d.toNat := by
  have h0 : 0 < d.toNat := Nat.pos_of_ne_zero fun c => h (BitVec.eq_of_toNat_eq c)
  have := d.isLt
  have := Nat.mod_lt (r.toNat * 2^64 + a.toNat) h0
  simp only [Tr.eval, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem below_word {a b : W64} (h : a.toNat < b.toNat) : Bi.ult.eval a b ≠ 0#64 := by
  rw [show Bi.ult.eval a b = bit64 (decide (a.toNat < b.toNat)) from rfl, decide_eq_true h]
  decide

theorem pos_word {d : W64} (h : d ≠ 0#64) : 0 < d.toNat :=
  Nat.pos_of_ne_zero fun c => h (BitVec.eq_of_toNat_eq c)

/-- The first division: a zero above the high word. -/
theorem rem_high {b d : W64} (h : d ≠ 0#64) :
    (Tr.rem.eval 0#64 b d).toNat = b.toNat % d.toNat := by
  rw [rem_toNat h]; simp

theorem quot_high {b d : W64} (h : d ≠ 0#64) :
    (Tr.quot.eval 0#64 b d).toNat = b.toNat / d.toNat := by
  rw [quot_toNat (show (0#64).toNat < d.toNat from pos_word h)]; simp

theorem rem_below {b d : W64} (h : d ≠ 0#64) : (Tr.rem.eval 0#64 b d).toNat < d.toNat := by
  rw [rem_high h]; exact Nat.mod_lt _ (pos_word h)

theorem x86_quotient {a b d : W64} (h : d ≠ 0#64) :
    quotient 0 [a, b, d, 0#64] = Tr.quot.eval (Tr.rem.eval 0#64 b d) a d ∧
      quotient 1 [a, b, d, 0#64] = Tr.quot.eval 0#64 b d :=
  quotient_eq h (quot_high h) (by rw [quot_toNat (rem_below h), rem_high h])

theorem x86_remainder {a b d : W64} (h : d ≠ 0#64) :
    remainder 0 [a, b, d, 0#64] = Tr.rem.eval (Tr.rem.eval 0#64 b d) a d ∧
      remainder 1 [a, b, d, 0#64] = 0#64 :=
  remainder_eq (by rw [rem_toNat h, rem_high h])

/-! ## The loop of AArch64 -/

/-- What holds at the head of the loop with `n` steps to go, for the dividend `N`, the divisor `d`
and the remainder `r`. The register `x` has the bits of the dividend that are left, and below them
the bits of the quotient. -/
def Going (N d x r n : Nat) : Prop :=
  r < d ∧ ∃ rest q, rest < 2^n ∧ q < 2^(64-n) ∧ x = rest * 2^(64-n) + q ∧
    (q * d + r) * 2^n + rest = N

theorem going_first {r a d : Nat} (h : r < d) (ha : a < 2^64) :
    Going (r * 2^64 + a) d a r 64 :=
  ⟨h, a, 0, ha, by decide, by simp, by simp⟩

/-- One step. `c` is the next bit of the quotient, and `x / 2^63` the next bit of the dividend. -/
theorem going_step {N d x r n c r' : Nat} (h : Going N d x r (n+1)) (hn : n < 64)
    (hc : c = if d ≤ 2 * r + x / 2^63 then 1 else 0) (hr : r' + c * d = 2 * r + x / 2^63) :
    Going N d (x % 2^63 * 2 + c) r' n := by
  obtain ⟨lt, rest, q, h1, h2, rfl, rfl⟩ := h
  have p1 : 2^(64-n) = 2 * 2^(64-(n+1)) := by
    rw [show 64 - n = 64 - (n+1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have p2 : 2^n * 2^(64-(n+1)) = 2^63 := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.pow_succ] at h1
  generalize 2^(64-(n+1)) = P at *
  have s := Nat.div_add_mod rest (2^n)
  have t : rest / 2^n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
  have u := Nat.mod_lt rest (Nat.two_pow_pos n)
  generalize rest / 2^n = top at *
  generalize rest % 2^n = left at *
  have w : left * P + q < 2^63 := by
    have : (left + 1) * P ≤ 2^n * P := Nat.mul_le_mul_right _ u
    rw [Nat.add_mul] at this
    omega
  have e : rest * P = top * 2^63 + left * P := by
    rw [← s, Nat.add_mul, Nat.mul_comm (2^n) top, Nat.mul_assoc, p2]
  have hx : (rest * P + q) / 2^63 = top := by rw [e]; omega
  have hy : (rest * P + q) % 2^63 = left * P + q := by rw [e]; omega
  rw [hx] at hc hr
  rw [hy]
  have cl : c ≤ 1 := by rw [hc]; split <;> omega
  refine ⟨?_, left, 2 * q + c, u, by omega, ?_, ?_⟩
  · split at hc <;> subst hc <;> omega
  · rw [p1, show left * (2 * P) = 2 * (left * P) by rw [Nat.mul_left_comm]]
    omega
  · have : (2 * q + c) * d + r' = 2 * (q * d + r) + top := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    rw [this, Nat.pow_succ, Nat.add_mul, ← s, Nat.mul_comm (2^n) top]
    rw [show (q * d + r) * (2^n * 2) = 2 * (q * d + r) * 2^n by
      rw [Nat.mul_comm (2^n) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]]
    omega

/-- After the last step the register has the quotient. -/
theorem going_done {N d x r : Nat} (h : Going N d x r 0) : x = N / d ∧ r = N % d := by
  obtain ⟨lt, rest, q, h1, _, rfl, rfl⟩ := h
  have : rest = 0 := by omega
  subst this
  simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  have h0 : 0 < d := by omega
  rw [Nat.mul_comm q d, Nat.mul_add_div h0, Nat.mul_add_mod, Nat.div_eq_of_lt lt,
    Nat.mod_eq_of_lt lt]
  exact ⟨rfl, rfl⟩

/-- The same for words: `x` and `r` with `n` steps to go, for `b * 2^64 + a` divided by `d`. -/
def Loop (a b d x r n : W64) : Prop := 0 < n.toNat ∧ n.toNat ≤ 64 ∧
  Going (b.toNat % d.toNat * 2^64 + a.toNat) d.toNat x.toNat r.toNat n.toNat

/-- `udiv` and `msub`. -/
theorem msub_toNat {b d : W64} (h : d ≠ 0#64) :
    (Bi.sub.eval b (Bi.mul.eval (Tr.quot.eval 0#64 b d) d)).toNat = b.toNat % d.toNat := by
  have hb := b.isLt
  have s := Nat.div_add_mod b.toNat d.toNat
  show (b - Tr.quot.eval 0#64 b d * d).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_mul, quot_high h, Nat.mul_comm]
  generalize d.toNat * (b.toNat / d.toNat) = u at *
  rw [Nat.mod_eq_of_lt (show u < 2^64 by omega)]
  omega

theorem arm_first {a b d : W64} (h : d ≠ 0#64) :
    Loop a b d a (Bi.sub.eval b (Bi.mul.eval (Tr.quot.eval 0#64 b d) d)) 64#64 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [msub_toNat h]
  exact going_first (Nat.mod_lt _ (pos_word h)) a.isLt

theorem beq_bit (c : Bool) : (bit64 c == 0#64) = !c := by cases c <;> rfl

theorem sel_bit (c : Bool) (a b : W64) : Tr.sel.eval (bit64 c) a b = cond c a b := by
  cases c <;> rfl

theorem eq_zero (x : W64) : Bi.eq.eval x 0#64 = bit64 (x == 0#64) := rfl

theorem or_toNat {x y : W64} {i : Nat} (hx : x.toNat < 2^i) {z : Nat} (hy : y.toNat = 2^i * z) :
    (Bi.or.eval x y).toNat = x.toNat + y.toNat := by
  show (x ||| y).toNat = _
  rw [BitVec.toNat_or, Nat.or_comm, hy, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

theorem shl_one (x : W64) : (Bi.shl.eval x 1#64).toNat = x.toNat % 2^63 * 2 := by
  show (x <<< ((1#64).toNat % 64)).toNat = _
  rw [show (1#64).toNat % 64 = 1 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem shr_top (x : W64) : (Bi.shr.eval x 63#64).toNat = x.toNat / 2^63 := by
  show (x >>> ((63#64).toNat % 64)).toNat = _
  rw [show (63#64).toNat % 64 = 63 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `extr`: the remainder with the next bit of the dividend, without its bit 64. -/
theorem next_toNat (x r : W64) :
    (Bi.or.eval (Bi.shr.eval x 63#64) (Bi.shl.eval r 1#64)).toNat =
      r.toNat % 2^63 * 2 + x.toNat / 2^63 := by
  have h := x.isLt
  rw [or_toNat (i := 1) (by rw [shr_top]; omega) (z := r.toNat % 2^63) (by rw [shl_one]; omega),
    shr_top, shl_one, Nat.add_comm]

/-- `cmp`, `ccmp` and `cset`: the next bit of the quotient. -/
theorem take_eq {d x r t : W64} (ht : t.toNat = r.toNat % 2^63 * 2 + x.toNat / 2^63) :
    Tr.sel.eval (Bi.eq.eval (Bi.shr.eval r 63#64) 0#64) (Bi.xor.eval (Bi.ult.eval t d) 1#64) 1#64 =
      bit64 (decide (d.toNat ≤ 2 * r.toNat + x.toNat / 2^63)) := by
  have hr := r.isLt
  have hd := d.isLt
  have b : ∀ c : Bool, bit64 c ^^^ 1#64 = bit64 !c := by decide
  rw [eq_zero, sel_bit, show Bi.xor.eval (Bi.ult.eval t d) 1#64 = _ from b _]
  have s := shr_top r
  by_cases c : r.toNat < 2^63
  · have z : Bi.shr.eval r 63#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [s, Nat.div_eq_of_lt c]; rfl
    rw [z, show ((0#64 : W64) == 0#64) = true from rfl, Bool.cond_true, BitVec.ult, ht,
      ← decide_not]
    congr 2
    exact propext (by omega)
  · have z : (Bi.shr.eval r 63#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      rw [e] at s
      have : (0#64).toNat = 0 := rfl
      omega
    rw [z, Bool.cond_false, decide_eq_true (by omega)]
    rfl

/-- One step of the loop in the machine code. -/
theorem arm_step {a b d x r n x' r' : W64} (l : Loop a b d x r n)
    (hx : x' = Bi.or.eval (Tr.sel.eval (Bi.eq.eval
        (Tr.sel.eval (Bi.eq.eval (Bi.shr.eval r 63#64) 0#64) (Bi.xor.eval (Bi.ult.eval
          (Bi.or.eval (Bi.shr.eval x 63#64) (Bi.shl.eval r 1#64)) d) 1#64) 1#64)
        0#64) 0#64 1#64) (Bi.shl.eval x 1#64))
    (hr : r' = Bi.sub.eval (Bi.or.eval (Bi.shr.eval x 63#64) (Bi.shl.eval r 1#64))
      (Tr.sel.eval (Bi.eq.eval (Bi.eq.eval (Tr.sel.eval (Bi.eq.eval
        (Tr.sel.eval (Bi.eq.eval (Bi.shr.eval r 63#64) 0#64) (Bi.xor.eval (Bi.ult.eval
          (Bi.or.eval (Bi.shr.eval x 63#64) (Bi.shl.eval r 1#64)) d) 1#64) 1#64)
        0#64) 0#64 1#64) 0#64) 0#64) d 0#64)) :
    Going (b.toNat % d.toNat * 2^64 + a.toNat) d.toNat x'.toNat r'.toNat (n.toNat - 1) := by
  obtain ⟨n0, n1, g⟩ := l
  have ht := next_toNat x r
  generalize Bi.or.eval (Bi.shr.eval x 63#64) (Bi.shl.eval r 1#64) = t at *
  rw [take_eq ht] at hx hr
  have b1 : ∀ c : Bool, Tr.sel.eval (Bi.eq.eval (bit64 c) 0#64) 0#64 1#64 = bit64 c := by decide
  have b2 : ∀ c : Bool, Bi.eq.eval (Bi.eq.eval (bit64 c) 0#64) 0#64 = bit64 c := by decide
  rw [b1] at hx hr
  rw [b2, sel_bit] at hr
  have hrd := g.1
  have hd := d.isLt
  have hxl := x.isLt
  have one : (n.toNat - 1) + 1 = n.toNat := by omega
  have key : x'.toNat = x.toNat % 2^63 * 2 +
      if d.toNat ≤ 2 * r.toNat + x.toNat / 2^63 then 1 else 0 := by
    have small : ∀ c : Bool, (bit64 c).toNat < 2^1 := by decide
    rw [hx, or_toNat (small _) (z := x.toNat % 2^63) (by rw [shl_one]; omega), shl_one,
      Nat.add_comm]
    by_cases c : d.toNat ≤ 2 * r.toNat + x.toNat / 2^63
    · rw [decide_eq_true c, ite_eq_left c]; rfl
    · rw [decide_eq_false c, ite_eq_right c]; rfl
  rw [key]
  refine going_step (one.symm ▸ g) (by omega) rfl ?_
  rw [hr]
  show (t - _).toNat + _ = _
  by_cases c : d.toNat ≤ 2 * r.toNat + x.toNat / 2^63
  · rw [decide_eq_true c, ite_eq_left c, Bool.cond_true, BitVec.toNat_sub, ht]
    omega
  · rw [decide_eq_false c, ite_eq_right c, Bool.cond_false, BitVec.sub_zero, ht]
    omega

/-- The counter is a 32-bit number. -/
theorem count_toNat {n : W64} (h : 0 < n.toNat) (h' : n.toNat ≤ 64) :
    ((Un.zext 32).eval (n + 18446744073709551615#64)).toNat = n.toNat - 1 := by
  show ((BitVec.setWidth 32 (n + 18446744073709551615#64)).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    show (18446744073709551615#64).toNat = 2^64 - 1 from rfl]
  omega

/-- `b.ne` after `subs`. -/
theorem count_one (n : W64) :
    ((Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = false → n ≠ 1#64) ∧
    ((Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = true → n = 1#64) := by
  rw [show Bi.eq.eval n 1#64 = bit64 (n == 1#64) from rfl, eq_zero, beq_bit, beq_bit, Bool.not_not,
    beq_eq_false_iff_ne, beq_iff_eq]
  exact ⟨id, id⟩

/-- The next step of the loop. -/
theorem arm_next {a b d x r n x' r' : W64} (l : Loop a b d x r n) (h : n ≠ 1#64)
    (g : Going (b.toNat % d.toNat * 2^64 + a.toNat) d.toNat x'.toNat r'.toNat (n.toNat - 1)) :
    Loop a b d x' r' ((Un.zext 32).eval (n + 18446744073709551615#64)) ∧
      ((Un.zext 32).eval (n + 18446744073709551615#64)).toNat < n.toNat := by
  have h1 : n.toNat ≠ 1 := fun c => h (BitVec.eq_of_toNat_eq c)
  have e := count_toNat l.1 l.2.1
  have n0 := l.1
  have n1 := l.2.1
  unfold Loop
  rw [e]
  exact ⟨⟨by omega, by omega, g⟩, by omega⟩

/-- The end of the loop. -/
theorem arm_last {a b d n x' r' : W64} (h : d ≠ 0#64) (e : n = 1#64)
    (g : Going (b.toNat % d.toNat * 2^64 + a.toNat) d.toNat x'.toNat r'.toNat (n.toNat - 1)) :
    remainder 0 [a, b, d, 0#64] = r' ∧ remainder 1 [a, b, d, 0#64] = 0#64 ∧
      ∀ p : W64, p.toNat = b.toNat / d.toNat →
        quotient 0 [a, b, d, 0#64] = x' ∧ quotient 1 [a, b, d, 0#64] = p := by
  subst e
  have ⟨hq, hr⟩ := going_done g
  have ⟨r0, r1⟩ := remainder_eq hr
  exact ⟨r0, r1, fun p hp => quotient_eq h hp hq⟩

end AsIf.Machine.Div128

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `__udivti3(a, d)`, with the halves of both, for `0 < d < 2^64`. -/
def udivti3 (c : Call) : Callee := ⟨c, Div128.Small, Div128.quotient⟩

/-- `__umodti3(a, d)`, with the halves of both, for `0 < d < 2^64`. -/
def umodti3 (c : Call) : Callee := ⟨c, Div128.Small, Div128.remainder⟩

end AsIf.Machine.Math64
