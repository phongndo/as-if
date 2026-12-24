import AsIf.Machine.Word
import AsIf.Math64.Source.Cbrt

/-!
The arithmetic of `asif_m64_cbrt_search` in machine code, for x86-64 and AArch64.

The function finds the 54 bits of a cube root one after the other. The source compares a cube with
`m * 2^107` through words of 128 bits. The machine code has the cube without its low 64 bits in two
words, `cubeHi` and `cubeLo`, and `m <<< 43` in two words. x86 compares them by a borrow and AArch64
by a carry. `x86_test` and `arm_test` say that both are the test of the source, and `Going` is the
invariant of the loop.
-/

namespace AsIf.Machine.CbrtSearch

open AsIf.Math64

/-- The function as `Implements` wants it. -/
def result (_ : Nat) (args : List W64) : W64 := asif_m64_cbrt_search (args.getD 0 0)

/-! ## The cube -/

/-- `t^3 / 2^64` in two words. -/
def cubeHi (t : W64) : W64 :=
  let p := Bi.mulhu.eval t t
  Bi.mulhu.eval p t + Tr.carry.eval (p * t) (Bi.mulhu.eval (t * t) t) 0#64
def cubeLo (t : W64) : W64 := Bi.mulhu.eval t t * t + Bi.mulhu.eval (t * t) t

theorem mulhu_toNat (a b : W64) : (Bi.mulhu.eval a b).toNat = a.toNat * b.toNat / 2^64 := by
  have := Nat.mul_lt_mul'' a.isLt b.isLt
  simp only [Bi.eval, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem cube_eq (t : W64) :
    (asif_m64_mul_high ((BitVec.setWidth 128 t) * (BitVec.setWidth 128 t)) t).toNat =
      (cubeHi t).toNat * 2^64 + (cubeLo t).toNat := by
  have ht := t.isLt
  have e : (BitVec.setWidth 128 t * BitVec.setWidth 128 t).toNat = t.toNat * t.toNat := by
    have := Nat.mul_lt_mul'' ht ht
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show t.toNat < 2^128 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have p1 := mulhu_toNat t t
  have p0 : (t * t).toNat = t.toNat * t.toNat % 2^64 := BitVec.toNat_mul _ _
  have sq := Nat.mul_lt_mul'' ht ht
  unfold cubeHi cubeLo asif_m64_mul_high
  generalize Bi.mulhu.eval t t = p at p1 ⊢
  generalize t * t = q at p0 ⊢
  have hp' := p.isLt
  have hq' := q.isLt
  have m1 := mulhu_toNat q t
  have m2 := mulhu_toNat p t
  have b1 := Nat.mul_lt_mul'' hq' ht
  have b2 : p.toNat * t.toNat ≤ (2^64-1) * (2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  have m0 : (p * t).toNat = p.toNat * t.toNat % 2^64 := BitVec.toNat_mul _ _
  simp only [Tr.eval, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, e, m0, m1, m2]
  rw [Nat.mod_eq_of_lt (show t.toNat < 2^128 by omega), ← p0, ← p1,
    Nat.mod_eq_of_lt (show p.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat < 2^128 by omega),
    Nat.mod_eq_of_lt (show q.toNat < 2^128 by omega)]
  generalize p.toNat * t.toNat = u at *
  generalize q.toNat * t.toNat = v at *
  omega

theorem above_eq (m y : W64) : (asif_m64_cbrt_above m y != 0) =
    decide ((cubeHi (2#64 * y - 1#64)).toNat * 2^64 + (cubeLo (2#64 * y - 1#64)).toNat <
      m.toNat * 2^43) := by
  have hm := m.isLt
  have e : (BitVec.setWidth 128 m <<< 43).toNat = m.toNat * 2^43 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    omega
  unfold asif_m64_cbrt_above
  dsimp only
  have b : ∀ c : Bool, (bit c != 0) = c := by decide
  rw [b, ← cube_eq, BitVec.ult, e]

/-- The comparison of x86: `cmp`, `sbb` and the borrow. -/
theorem above_borrow (m y : W64) {t : W64} (ht : t = 2#64 * y - 1#64) :
    (Tr.borrow.eval (cubeHi t) (m >>> 21) (Bi.ult.eval (cubeLo t) (m <<< 43)) != 0#64) =
      (asif_m64_cbrt_above m y != 0) := by
  rw [above_eq, ← ht]
  have hm := m.isLt
  have hl := (cubeLo t).isLt
  have hh := (cubeHi t).isLt
  generalize cubeLo t = l at *
  generalize cubeHi t = h at *
  have e1 : (m >>> 21).toNat = m.toNat / 2^21 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : (m <<< 43).toNat = m.toNat * 2^43 % 2^64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have b : ∀ c : Bool, (bit64 c != 0#64) = c := by decide
  have b' : ∀ c : Bool, (bit64 c).toNat = c.toNat := by decide
  simp only [Tr.eval, Bi.eval, b, b', BitVec.ult, e1, e2]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  by_cases c : l.toNat < m.toNat * 2^43 % 2^64
  · rw [decide_eq_true c]; simp only [Bool.toNat_true]; omega
  · rw [decide_eq_false c]; simp only [Bool.toNat_false]; omega

/-- The comparison of AArch64: `cmp`, `sbcs` and the carry. -/
theorem above_carry (m y : W64) {t : W64} (ht : t = 2#64 * y - 1#64) :
    (Tr.carry.eval (cubeHi t) (Bi.xor.eval (m >>> 21) 0xffffffffffffffff#64)
      (Bi.xor.eval (Bi.ult.eval (cubeLo t) (m <<< 43)) 1#64) == 0#64) =
      (asif_m64_cbrt_above m y != 0) := by
  rw [← above_borrow m y ht]
  have hh := (cubeHi t).isLt
  generalize cubeLo t = l at *
  generalize cubeHi t = h at *
  have hm := (m >>> 21).isLt
  generalize m >>> 21 = k at *
  have n : (k ^^^ 0xffffffffffffffff#64).toNat = 2^64 - 1 - k.toNat := by
    rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes,
      BitVec.toNat_not]
  have b : ∀ c : Bool, (bit64 c != 0#64) = c := by decide
  have b' : ∀ c : Bool, (bit64 c).toNat = c.toNat := by decide
  have b'' : ∀ c : Bool, (bit64 c ^^^ 1#64).toNat = 1 - c.toNat := by decide
  simp only [Tr.eval, Bi.eval, b, b', b'', n]
  generalize BitVec.ult l (m <<< 43) = c
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-! ## The loop -/

/-- The state of the search after `k` steps. -/
def search (m : W64) (k : Nat) : W64 × W64 :=
  loop (fun _ (s : W64 × W64) =>
    (cond (asif_m64_cbrt_above m (s.1 + s.2) != 0) (s.1 + s.2) s.1, s.2 >>> 1)) k
    (0#64, 0x20000000000000#64)

theorem search_done (m : W64) : (search m 54).1 = asif_m64_cbrt_search m := by
  unfold search asif_m64_cbrt_search
  generalize 54 = n
  rfl

attribute [local irreducible] search

/-- What holds at the head of the loop: `54 - n` steps are done. -/
def Going (m y b n : W64) : Prop := 0 < n.toNat ∧ n.toNat ≤ 54 ∧ search m (54 - n.toNat) = (y, b)

theorem going_first (m : W64) : Going m 0#64 0x20000000000000#64 54#64 :=
  ⟨by decide, by decide, by unfold search; rfl⟩

theorem search_next {m y b : W64} {k : Nat} (h : search m k = (y, b)) : search m (k+1) =
    (cond (asif_m64_cbrt_above m (y + b) != 0) (y + b) y, b >>> 1) := by
  unfold search at h ⊢
  rw [loop, h]

theorem pred_toNat {n : W64} (h : 0 < n.toNat) :
    (n + 0xffffffffffffffff#64).toNat = n.toNat - 1 := by
  have := n.isLt
  rw [BitVec.toNat_add, show (0xffffffffffffffff#64).toNat = 2^64 - 1 from rfl]
  omega

theorem going_next {m y b n y' : W64} (h : Going m y b n)
    (hy : y' = cond (asif_m64_cbrt_above m (y + b) != 0) (y + b) y) {k : Nat}
    (hk : 54 - n.toNat + 1 = k) : search m k = (y', b >>> 1) := by
  have e := search_next h.2.2
  rw [hk, ← hy] at e
  exact e

theorem going_less {m y b n : W64} (h : Going m y b n) :
    (n + 0xffffffffffffffff#64).toNat < n.toNat := by
  have p := pred_toNat h.1
  have h0 := h.1
  omega

/-- One step of the loop. -/
theorem going_step {m y b n y' b' : W64} (h : Going m y b n)
    (z : n + 0xffffffffffffffff#64 ≠ 0#64) (hb : b' = b >>> 1)
    (hy : y' = cond (asif_m64_cbrt_above m (y + b) != 0) (y + b) y) :
    Going m y' b' (n + 0xffffffffffffffff#64) := by
  subst hb
  have p := pred_toNat h.1
  have z' : (n + 0xffffffffffffffff#64).toNat ≠ 0 := fun c => z (BitVec.eq_of_toNat_eq c)
  have h0 := h.1
  have h1 := h.2.1
  exact ⟨by omega, by omega, going_next h hy (by omega)⟩

/-- The last step. -/
theorem going_last {m y b n y' : W64} (h : Going m y b n)
    (z : n + 0xffffffffffffffff#64 = 0#64)
    (hy : y' = cond (asif_m64_cbrt_above m (y + b) != 0) (y + b) y) :
    y' = asif_m64_cbrt_search m := by
  have p := pred_toNat h.1
  rw [z, BitVec.toNat_ofNat, Nat.zero_mod] at p
  have h0 := h.1
  have k : 54 - n.toNat + 1 = 54 := by omega
  have e := going_next h hy k
  rw [← search_done, e]

/-- The invariant at the head: the two halves of `m <<< 43` and the state of the search. -/
def Loop (m lo hi b n y : W64) : Prop := lo = m <<< 43 ∧ hi = m >>> 21 ∧ Going m y b n

/-! ## The operations of the two programs -/

theorem add_ev (a b : W64) : Bi.add.eval a b = a + b := rfl
theorem shl_ev (a b : W64) : Bi.shl.eval a b = a <<< (b.toNat % 64) := rfl
theorem shr_ev (a b : W64) : Bi.shr.eval a b = a >>> (b.toNat % 64) := rfl
theorem eq_ev (a b : W64) : Bi.eq.eval a b = bit64 (a == b) := rfl
theorem sel_ev (c a b : W64) : Tr.sel.eval c a b = cond (c == 0#64) b a := rfl

theorem shl_one (x : W64) : Bi.shl.eval x 1#64 = x <<< 1 := by
  rw [shl_ev, show (1#64).toNat % 64 = 1 from rfl]
theorem shr_one (x : W64) : Bi.shr.eval x 1#64 = x >>> 1 := by
  rw [shr_ev, show (1#64).toNat % 64 = 1 from rfl]
theorem shr_21 (x : W64) : Bi.shr.eval x 21#64 = x >>> 21 := by
  rw [shr_ev, show (21#64).toNat % 64 = 21 from rfl]
theorem shl_43 (x : W64) : Bi.shl.eval x 43#64 = x <<< 43 := by
  rw [shl_ev, show (43#64).toNat % 64 = 43 from rfl]

theorem twice_pred (y b : W64) :
    Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64 = 2#64 * (y + b) - 1#64 := by
  rw [shl_one, add_ev, BitVec.add_comm b y]
  generalize y + b = x
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (0xffffffffffffffff#64).toNat = 2^64 - 1 from rfl,
    show (1#64).toNat = 1 from rfl, show (2#64).toNat = 2 from rfl]
  omega

theorem beq_bit (c : Bool) : (bit64 c == 0#64) = !c := by cases c <;> rfl

theorem sel_zero (x a b : W64) : Tr.sel.eval (Bi.eq.eval x 0#64) a b = cond (x == 0#64) a b := by
  rw [sel_ev, eq_ev, beq_bit]
  cases x == 0#64 <;> rfl

theorem mulhu_comm (a b : W64) : Bi.mulhu.eval a b = Bi.mulhu.eval b a := by
  unfold Bi.eval
  dsimp only
  rw [Nat.mul_comm]

theorem carry_comm (a b c : W64) : Tr.carry.eval a b c = Tr.carry.eval b a c := by
  unfold Tr.eval
  dsimp only
  rw [Nat.add_comm a.toNat]

theorem carry_bit (a b : W64) :
    Tr.carry.eval a b 0#64 = bit64 (decide (2^64 ≤ a.toNat + b.toNat)) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold Tr.eval
  dsimp only
  rw [show (0#64).toNat = 0 from rfl, Nat.add_zero]
  by_cases h : 2^64 ≤ a.toNat + b.toNat
  · rw [decide_eq_true h, show (a.toNat + b.toNat) / 2^64 = 1 by omega]; rfl
  · rw [decide_eq_false h, show (a.toNat + b.toNat) / 2^64 = 0 by omega]; rfl

/-- The test of the x86 code. -/
theorem x86_test {m y b lo hi : W64} (h1 : lo = m <<< 43) (h2 : hi = m >>> 21) :
    let t := Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64
    let p := Bi.mulhu.eval t t
    let u := Bi.mulhu.eval (Bi.mul.eval t t) t
    let w := Bi.mul.eval p t
    (Tr.borrow.eval (Bi.add.eval (Bi.mulhu.eval p t) (Tr.carry.eval w u 0#64)) hi
      (Bi.ult.eval (Bi.add.eval w u) lo) != 0#64) = (asif_m64_cbrt_above m (y + b) != 0) := by
  subst h1 h2
  exact above_borrow m (y + b) (twice_pred y b)

/-- The test of the AArch64 code. -/
theorem arm_test {m y b lo hi : W64} (h1 : lo = m <<< 43) (h2 : hi = m >>> 21) :
    let t := Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64
    let p := Bi.mulhu.eval t t
    let u := Bi.mulhu.eval t (Bi.mul.eval t t)
    let w := Bi.mul.eval p t
    (Tr.carry.eval (Tr.sel.eval (Bi.eq.eval (Tr.carry.eval u w 0#64) 0#64)
        (Bi.mulhu.eval p t) (Bi.mulhu.eval p t + 1#64)) (Bi.xor.eval hi 0xffffffffffffffff#64)
      (Bi.xor.eval (Bi.ult.eval (Bi.add.eval u w) lo) 1#64) == 0#64) =
      (asif_m64_cbrt_above m (y + b) != 0) := by
  subst h1 h2
  intro t p u w
  have e := above_carry m (y + b) (twice_pred y b)
  have hu : Bi.mulhu.eval (t * t) t = u := mulhu_comm _ _
  have hw : p * t = w := rfl
  have lo' : cubeLo t = Bi.add.eval u w := by
    rw [add_ev, BitVec.add_comm, ← hu, ← hw]; rfl
  have hi' : cubeHi t = Tr.sel.eval (Bi.eq.eval (Tr.carry.eval u w 0#64) 0#64)
      (Bi.mulhu.eval p t) (Bi.mulhu.eval p t + 1#64) := by
    unfold cubeHi
    dsimp only
    rw [sel_zero, hu]
    show Bi.mulhu.eval p t + Tr.carry.eval w u 0#64 = _
    rw [carry_comm w u, carry_bit, beq_bit]
    cases decide (2^64 ≤ u.toNat + w.toNat)
    · exact BitVec.add_zero _
    · rfl
  rw [← lo', ← hi']
  exact e

/-- x86 counts down and compares the counter with zero. -/
theorem count_x86 (x : W64) : ((Bi.eq.eval x 0#64 == 0#64) = false → x = 0#64) ∧
    ((Bi.eq.eval x 0#64 == 0#64) = true → x ≠ 0#64) := by
  rw [eq_ev, beq_bit, Bool.not_eq_false', Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  exact ⟨id, id⟩

theorem one_iff (n : W64) : n = 1#64 ↔ n + 0xffffffffffffffff#64 = 0#64 := by
  have h := n.isLt
  have e : (n + 0xffffffffffffffff#64).toNat = (n.toNat + (2^64-1)) % 2^64 := BitVec.toNat_add _ _
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, e, show (1#64).toNat = 1 from rfl,
    show (0#64).toNat = 0 from rfl]
  omega

/-- AArch64 compares the counter with one. -/
theorem count_arm (n : W64) :
    ((Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = false → n + 0xffffffffffffffff#64 ≠ 0#64) ∧
    ((Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = true → n + 0xffffffffffffffff#64 = 0#64) := by
  rw [eq_ev, eq_ev, beq_bit, beq_bit, Bool.not_not, beq_eq_false_iff_ne, beq_iff_eq, Ne, one_iff]
  exact ⟨id, id⟩

end AsIf.Machine.CbrtSearch
