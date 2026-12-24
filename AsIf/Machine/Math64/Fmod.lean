import AsIf.Machine.Arith
import AsIf.Machine.Goal
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Fmodf
import AsIf.Math64.Fmod

/-!
What the proofs of `as_if_fmod_cr` on both machines share: the invariant of the loop, which calls
`__umodti3` with the significand of `y`, 64 bits at a time, and the code after it.
-/

namespace AsIf.Machine.Math64.Fmod

open AsIf.Machine.Sym AsIf.Math64
open AsIf.Dyadic (mant shift)
open AsIf.Grid AsIf.Format AsIf.Math64.Widen

/-- The significand and the exponent of a magnitude, as the source takes them. -/
def sig (a : W64) : W64 × W64 :=
  cond ((a >>> 52) != 0#64)
    ((a &&& 0xfffffffffffff#64) + 0x10000000000000#64, (a >>> 52) - 1#64)
    (a &&& 0xfffffffffffff#64, a >>> 52)

/-- `c` more steps of 64 bits. -/
def rest (n : W64) (c : Nat) (m : W64) : W64 :=
  loop (fun _ m => asif_m64_wide_mod m 64#64 n) c m

/-- The code after the last division. -/
def pack (x r j : W64) : W64 :=
  cond (r == 0#64) (x &&& 0x8000000000000000#64)
    ((x &&& 0x8000000000000000#64) + asif_m64_exact_code r j)

theorem rest_succ (n : W64) (c : Nat) (m : W64) :
    rest n (c+1) m = rest n c (asif_m64_wide_mod m 64#64 n) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    unfold rest at ih ⊢
    rw [MathCore.loop.eq_2, ih, MathCore.loop.eq_2]

/-- Before each division: the significand `m` of what is left, that of `y`, the difference `d` of
the exponents, the smaller exponent `j`, and `c` steps to go. -/
structure Loop (x y : W64) (m n d j : W64) (c : W) : Prop where
  small : m.toNat < 2^53
  pos : 0 < n.toNat
  below : n.toNat < 2^53
  low : j.toNat ≤ 2045
  few : c.toNat < 64
  out : as_if_fmod_cr x y = pack x (asif_m64_wide_mod (rest n c.toNat m) (urem d 64#64) n) j

/-- The special cases of the source. -/
def Plain (a b : W64) : Prop :=
  (BitVec.ult a b && BitVec.ule b 0x7ff0000000000000#64) = false ∧
    ((BitVec.ule 0x7ff0000000000000#64 a || BitVec.ult 0x7ff0000000000000#64 b) ||
      (b == 0#64)) = false

theorem start {x y : W64} {a b : W64} (ha : x &&& 0x7fffffffffffffff#64 = a)
    (hb : y &&& 0x7fffffffffffffff#64 = b) (h : Plain a b) :
    Loop x y (sig a).1 (sig b).1 ((sig a).2 - (sig b).2) (sig b).2
      (BitVec.setWidth 32 (((sig a).2 - (sig b).2) / 64#64)) := by
  obtain ⟨h1, h2⟩ := h
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, BitVec.ule_eq_decide, BitVec.ult_eq_decide,
    decide_eq_false_iff_not, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h2
  obtain ⟨⟨la, lb⟩, b0⟩ := h2
  rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_false_iff_not] at h1
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have e : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  rw [e] at la lb h1
  have b1 : b.toNat ≠ 0x7ff0000000000000 := by omega
  have out : as_if_fmod_cr x y = pack x (asif_m64_wide_mod (rest (sig b).1
      (steps 0#32 (BitVec.setWidth 32 (udiv ((sig a).2 - (sig b).2) 64#64))) (sig a).1)
      (urem ((sig a).2 - (sig b).2) 64#64) (sig b).1) (sig b).2 := by
    unfold as_if_fmod_cr
    dsimp only
    rw [ha, hb]
    have c1 : (BitVec.ult a b && BitVec.ule b 0x7ff0000000000000#64) = false := by
      rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact h1
    have c2 : ((BitVec.ule 0x7ff0000000000000#64 a || BitVec.ult 0x7ff0000000000000#64 b) ||
        (b == 0#64)) = false := by
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, BitVec.ule_eq_decide, BitVec.ult_eq_decide,
        decide_eq_false_iff_not, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      exact ⟨⟨la, lb⟩, b0⟩
    rw [c1, c2, Bool.cond_false, Bool.cond_false]
    rfl
  obtain ⟨m, i, em, vm, vi⟩ := Parts.parts a
  obtain ⟨n, j, en, vn, vj⟩ := Parts.parts b
  change sig a = _ at em
  change sig b = _ at en
  rw [em, en] at out ⊢
  obtain ⟨bm, bi, _⟩ := Parts.part_bounds (c := a.toNat) (by rw [inf]; omega)
  obtain ⟨bn, bj, _⟩ := Parts.part_bounds (c := b.toNat) (by rw [inf]; omega)
  have order : shift D.n b.toNat ≤ shift D.n a.toNat := by
    unfold shift
    exact Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) 1
  rw [← vi] at bi order
  rw [← vj] at bj order
  have few : (BitVec.setWidth 32 ((i - j) / 64#64)).toNat < 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_sub,
      show (64#64).toNat = 64 from rfl]
    omega
  refine ⟨by rw [vm]; exact bm, ?_, by rw [vn]; exact bn, bj, few, ?_⟩
  · rw [vn]
    have := Division.positive D.nt (Nat.pos_of_ne_zero (show b.toNat ≠ 0 from fun e =>
      b0 (BitVec.eq_of_toNat_eq e)))
    rw [Dyadic.fields] at this
    exact Nat.pos_of_mul_pos_right this
  · rw [out]
    have count : steps 0#32 (BitVec.setWidth 32 (udiv (i - j) 64#64)) =
        (BitVec.setWidth 32 ((i - j) / 64#64)).toNat := by
      unfold steps udiv
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), show (0#32).toInt = 0 from rfl, Int.sub_zero,
        Int.toNat_natCast]
    dsimp only
    rw [count]

/-- The first word of `__umodti3(l, h, n, 0)`. -/
abbrev mod128 (l h n : W64) : W64 := Div128.remainder 0 [l, h, n, 0#64]

theorem mod128_toNat (l h : W64) {n : W64} (h0 : 0 < n.toNat) :
    (mod128 l h n).toNat = (h.toNat * 2^64 + l.toNat) % n.toNat := by
  change ((urem (h ++ l) (0#64 ++ n)).setWidth 64).toNat = _
  unfold urem
  rw [BitVec.toNat_setWidth, BitVec.toNat_umod, Div128.wide_toNat, Div128.wide_small]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h0) n.isLt)

variable {x y : W64} {m n d j : W64} {c : W}

theorem Loop.ne (h : Loop x y m n d j c) : n ≠ 0#64 := by
  rintro rfl
  exact absurd h.pos (by decide)

theorem Loop.div_ok (h : Loop x y m n d j c) : bit64 (!(n == 0#64)) ≠ 0#64 := by
  rw [beq_eq_false_iff_ne.mpr h.ne]
  decide

theorem step_eq (hm : m.toNat < 2^53) (h0 : 0 < n.toNat) :
    asif_m64_wide_mod m 64#64 n = mod128 0#64 m n := by
  apply BitVec.eq_of_toNat_eq
  rw [Fmod.wide_mod hm (by decide) h0, mod128_toNat _ _ h0, show (64#64).toNat = 64 from rfl,
    show (0#64).toNat = 0 from rfl, Nat.add_zero]

/-- One step of the loop. -/
theorem Loop.next {c' : W} (h : Loop x y m n d j c) (e : c.toNat = c'.toNat + 1) :
    Loop x y (mod128 0#64 m n) n d j c' := by
  refine ⟨?_, h.pos, h.below, h.low, by have := h.few; omega, ?_⟩
  · rw [mod128_toNat _ _ h.pos]
    exact Nat.lt_trans (Nat.mod_lt _ h.pos) h.below
  · rw [h.out, e, rest_succ, step_eq h.small h.pos]

/-- After the last step, with a shift that is below 12. -/
theorem Loop.short (h : Loop x y m n d j 0#32) (l : (d % 64#64).toNat < 12) :
    as_if_fmod_cr x y = pack x ((m <<< (d % 64#64).toNat) % n) j := by
  rw [h.out]
  unfold asif_m64_wide_mod
  rw [show BitVec.ult (urem d 64#64) 12#64 = true by
    rw [BitVec.ult_eq_decide]; exact decide_eq_true l]
  rfl

/-- After the last step, with a shift of 12 or more. -/
theorem Loop.long (h : Loop x y m n d j 0#32) (l : 12 ≤ (d % 64#64).toNat) :
    as_if_fmod_cr x y =
      pack x (mod128 (m <<< (d % 64#64).toNat) (m >>> (64 - (d % 64#64).toNat)) n) j := by
  have s : (d % 64#64).toNat < 64 := by
    rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by decide)
  rw [h.out]
  congr 1
  apply BitVec.eq_of_toNat_eq
  change (asif_m64_wide_mod m (d % 64#64) n).toNat = _
  rw [Fmod.wide_mod h.small (by omega) h.pos, mod128_toNat _ _ h.pos]
  generalize (d % 64#64).toNat = t at *
  congr 1
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have p : 2^64 = 2^t * 2^(64-t) := by rw [← Nat.pow_add]; congr 1; omega
  have q : m.toNat / 2^(64-t) = m.toNat * 2^t / 2^64 := by
    rw [p, Nat.mul_comm (2^t), Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  rw [q]
  have := Nat.div_add_mod (m.toNat * 2^t) (2^64)
  omega

/-! The counter of the loop -/

theorem Loop.enter (h : Loop x y m n d j c) (l : BitVec.slt c 1#32 = false) :
    0#32 - c ≠ 0#32 ∧ Loop x y m n d j (0#32 - (0#32 - c)) := by
  have e : 0#32 - (0#32 - c) = c := by simp
  rw [e]
  refine ⟨fun z => ?_, h⟩
  have : c = 0#32 := by rw [← e, z]; rfl
  rw [this] at l
  exact absurd l (by decide)

theorem Loop.none (h : Loop x y m n d j c) (l : BitVec.slt c 1#32 = true) :
    Loop x y m n d j 0#32 := by
  have few := h.few
  have : c = 0#32 := by
    rw [BitVec.slt_eq_decide, decide_eq_true_iff, BitVec.toInt_eq_toNat_of_lt (by omega),
      show (1#32).toInt = 1 from rfl] at l
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32).toNat = 0 from rfl]
    omega
  exact this ▸ h

theorem Loop.last_step (h : Loop x y m n d j (0#32 - c)) (e : c = 0xffffffff#32) :
    Loop x y (mod128 0#64 m n) n d j 0#32 := h.next (by rw [e]; rfl)

theorem Loop.step (h : Loop x y m n d j (0#32 - c)) (c0 : c ≠ 0#32) (e : c ≠ 0xffffffff#32) :
    c + 1#32 ≠ 0#32 ∧ Loop x y (mod128 0#64 m n) n d j (0#32 - (c + 1#32)) ∧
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

/-! The magnitudes -/

theorem exp_eq (x : W64) : (x &&& 0x7fffffffffffffff#64) >>> 52 = x >>> 52 &&& 0x7ff#64 := by
  rw [BitVec.ushiftRight_and_distrib]
  rfl

theorem frac_eq (x : W64) :
    (x &&& 0x7fffffffffffffff#64) &&& 0xfffffffffffff#64 = x &&& 0xfffffffffffff#64 := by
  rw [BitVec.and_assoc]
  rfl

theorem sig_fst (x : W64) :
    (bif x >>> 52 &&& 0x7ff#64 == 0#64 then x &&& 0xfffffffffffff#64
      else (x &&& 0xfffffffffffff#64) + 0x10000000000000#64) =
      (sig (x &&& 0x7fffffffffffffff#64)).1 := by
  unfold sig bne
  rw [exp_eq, frac_eq]
  cases x >>> 52 &&& 0x7ff#64 == 0#64 <;> rfl

theorem sig_snd (x : W64) :
    (bif x >>> 52 &&& 0x7ff#64 == 0#64 then 0#64 else (x >>> 52 &&& 0x7ff#64) - 1#64) =
      (sig (x &&& 0x7fffffffffffffff#64)).2 := by
  unfold sig bne
  rw [exp_eq]
  cases e : x >>> 52 &&& 0x7ff#64 == 0#64
  · rfl
  · exact (eq_of_beq e).symm

theorem count_eq (d : W64) : BitVec.setWidth 32 (d / 64#64) = lo (d >>> 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, lo_toNat, BitVec.toNat_udiv, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (64#64).toNat = 64 from rfl]

/-! The special cases -/

theorem first_case (h : (BitVec.ult (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64) &&
    BitVec.ule (y &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64) = true) :
    as_if_fmod_cr x y = x := by
  unfold as_if_fmod_cr
  dsimp only
  rw [h, Bool.cond_true]

theorem second_case (h : (BitVec.ult (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64) &&
      BitVec.ule (y &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64) = false)
    (g : ((BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) ||
      BitVec.ult 0x7ff0000000000000#64 (y &&& 0x7fffffffffffffff#64)) ||
        (y &&& 0x7fffffffffffffff#64 == 0#64)) = true) :
    as_if_fmod_cr x y = ddiv (dmul x y) (dmul x y) := by
  unfold as_if_fmod_cr
  dsimp only
  rw [h, g, Bool.cond_false, Bool.cond_true]

theorem ule_inf (b : W64) :
    BitVec.ult b 0x7ff0000000000001#64 = BitVec.ule b 0x7ff0000000000000#64 := by
  rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.eq_iff_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  exact Nat.lt_succ_iff

theorem inf_ule (a : W64) :
    BitVec.ult a 0x7ff0000000000000#64 = !BitVec.ule 0x7ff0000000000000#64 a := by
  rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.eq_iff_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_iff]
  exact Nat.not_le.symm

/-- `y - 1` below infinity: `y` is neither a NaN nor zero. -/
theorem pred_inf (b : W64) : BitVec.ult (b - 1#64) 0x7ff0000000000000#64 =
    !(BitVec.ult 0x7ff0000000000000#64 b || b == 0#64) := by
  have l := b.isLt
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, Bool.eq_iff_iff, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_true_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
    ← BitVec.toNat_inj, BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
    show (0#64).toNat = 0 from rfl]
  omega

/-- One comparison of the AArch64 code finds a NaN and a zero. -/
theorem nan_or_zero {b : W64} (h : b.toNat < 2^63) :
    BitVec.ult ((b - 0x7ff0000000000001#64) >>> 52) 0x801#64 =
      (BitVec.ult 0x7ff0000000000000#64 b || b == 0#64) := by
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, Bool.eq_iff_iff, Bool.or_eq_true,
    decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
    show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl,
    show (0x801#64).toNat = 0x801 from rfl,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
    show (0#64).toNat = 0 from rfl]
  omega

theorem mag_lt (x : W64) : (x &&& 0x7fffffffffffffff#64).toNat < 2^63 := by
  rw [AsIf.Math64.mag_eq]; exact Nat.mod_lt _ (by decide)

theorem arm_first (x y : W64) :
    (!BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x7ff0000000000001#64 ||
        !BitVec.ult (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64)) =
      !(BitVec.ult (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64) &&
        BitVec.ule (y &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64) := by
  rw [ule_inf, Bool.not_and, Bool.or_comm]

theorem arm_second (x y : W64) {b : Bool}
    (h : b = !BitVec.ult (((y &&& 0x7fffffffffffffff#64) - 0x7ff0000000000001#64) >>> 52)
      0x801#64) :
    ((!b || !BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x7fe#64) &&
        !(b && x >>> 52 &&& 0x7ff#64 == 0x7fe#64)) =
      ((BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) ||
        BitVec.ult 0x7ff0000000000000#64 (y &&& 0x7fffffffffffffff#64)) ||
          (y &&& 0x7fffffffffffffff#64 == 0#64)) := by
  rw [h, nan_or_zero (mag_lt y), ← exp_eq, Bool.or_assoc]
  generalize x &&& 0x7fffffffffffffff#64 = a
  generalize (BitVec.ult 0x7ff0000000000000#64 (y &&& 0x7fffffffffffffff#64) ||
    y &&& 0x7fffffffffffffff#64 == 0#64) = p
  cases p
  · rw [Bool.eq_iff_iff]
    simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_and, Bool.or_false,
      Bool.and_eq_true, Bool.not_eq_true', BitVec.ult_eq_decide, BitVec.ule_eq_decide,
      decide_eq_true_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (0x7fe#64).toNat = 0x7fe from rfl,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    omega
  · simp

/-! The end -/

theorem shift_eq (d : W64) : d.toNat % 64 = (d % 64#64).toNat := by
  rw [BitVec.toNat_umod]; rfl

theorem short_iff (d : W64) :
    BitVec.ult (d &&& 63#64) 12#64 = decide ((d % 64#64).toNat < 12) := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_and, show (63#64).toNat = 2^6-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_umod]
  rfl

theorem high_shift (m d : W64) {k : W64} (hk : k = 255#64 ∨ k = 63#64) :
    m >>> 1 >>> ((d &&& 63#64 ^^^ k).toNat % 64) = m >>> (64 - (d % 64#64).toNat) := by
  have t : ∀ s : Fin 64, (BitVec.ofNat 64 s.val ^^^ 255#64).toNat % 64 = 63 - s.val ∧
      (BitVec.ofNat 64 s.val ^^^ 63#64).toNat % 64 = 63 - s.val := by decide +kernel
  have l : d.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have e : d &&& 63#64 = BitVec.ofNat 64 (d.toNat % 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (63#64).toNat = 2^6-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    omega
  have s : (d &&& 63#64 ^^^ k).toNat % 64 = 63 - d.toNat % 64 := by
    rw [e]
    rcases hk with rfl | rfl
    · exact (t ⟨_, l⟩).1
    · exact (t ⟨_, l⟩).2
  rw [s, ← shift_eq, ← BitVec.shiftRight_add]
  congr 1
  omega

theorem pack_zero {t : W64} (h : (t == 0#64) = true) :
    x &&& 0x8000000000000000#64 = pack x t j := by
  unfold pack
  rw [h, Bool.cond_true]

/-- The leading zeros of a remainder. -/
theorem zeros {t : W64} (h : (t == 0#64) = false) (l : t.toNat < 2^53) :
    BitVec.signExtend 64 (clzll t) = clz64 t ∧ (clz64 t - 11#64).toNat < 64 := by
  have h0 : t ≠ 0#64 := ne_of_beq_false h
  have b := clzll_lt t
  have e : BitVec.signExtend 64 (clzll t) = clz64 t := by rw [sext_small (by omega), clz64_up h0]
  refine ⟨e, ?_⟩
  have z := Parts.zeros_eq t
  have l3 : t.toNat.log2 < 53 := (Nat.log2_lt fun c => h0 (BitVec.eq_of_toNat_eq c)).mpr l
  rw [e] at z
  rw [BitVec.toNat_sub, z, show (11#64).toNat = 11 from rfl]
  omega

theorem pack_low {t : W64} (h : (t == 0#64) = false) (l : t.toNat < 2^53)
    (c : BitVec.ult j (clz64 t - 11#64) = true) :
    t <<< (j.toNat % 64) + (x &&& 0x8000000000000000#64) = pack x t j := by
  obtain ⟨e, b⟩ := zeros h l
  unfold pack asif_m64_exact_code
  dsimp only
  rw [h, e, c, Bool.cond_false, Bool.cond_true, BitVec.add_comm]
  rw [BitVec.ult_eq_decide, decide_eq_true_iff] at c
  rw [Nat.mod_eq_of_lt (show j.toNat < 64 by omega)]

theorem shl_lo (a : W64) : up (lo a) <<< 52 = a <<< 52 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_up, lo_toNat, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  omega

theorem lo_exponent (j z : W64) : lo j - lo z + 11#32 = lo (j - (z - 11#64)) := by
  have := j.isLt
  have := z.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, lo_toNat, lo_toNat, lo_toNat, BitVec.toNat_sub,
    BitVec.toNat_sub, show (11#32).toNat = 11 from rfl, show (11#64).toNat = 11 from rfl]
  omega

theorem pack_high {t : W64} (h : (t == 0#64) = false) (l : t.toNat < 2^53)
    (c : BitVec.ult j (clz64 t - 11#64) = false) :
    t <<< ((clz64 t - 11#64).toNat % 64) + up (lo j - lo (clz64 t) + 11#32) <<< 52 +
      (x &&& 0x8000000000000000#64) = pack x t j := by
  obtain ⟨e, b⟩ := zeros h l
  unfold pack asif_m64_exact_code
  dsimp only
  rw [h, e, c, Bool.cond_false, Bool.cond_false, Nat.mod_eq_of_lt b, lo_exponent, shl_lo,
    BitVec.add_comm (t <<< _), BitVec.add_comm _ (x &&& _)]

/-- The x86-64 code after the last division, with the remainder `t`. -/
theorem x86_end {t : W64} (h : as_if_fmod_cr x y = pack x t j) (l : t.toNat < 2^53) :
    if* t == 0#64 then x &&& 0x8000000000000000#64 = as_if_fmod_cr x y else
      if* BitVec.ult j (clz64 t - 11#64) then
        t <<< (j.toNat % 64) + (x &&& 0x8000000000000000#64) = as_if_fmod_cr x y else
        t <<< ((clz64 t - 11#64).toNat % 64) + up (lo j - lo (clz64 t) + 11#32) <<< 52 +
          (x &&& 0x8000000000000000#64) = as_if_fmod_cr x y := by
  rw [h]
  exact ⟨fun c => pack_zero c, fun c => ⟨fun e => pack_low c l e, fun e => pack_high c l e⟩⟩

theorem arm_end {t : W64} (h : as_if_fmod_cr x y = pack x t j) (l : t.toNat < 2^53) :
    if* t == 0#64 then x &&& 0x8000000000000000#64 = as_if_fmod_cr x y else
      (bif BitVec.ult j (clz64 t - 11#64) then t <<< (j.toNat % 64)
        else t <<< ((clz64 t - 11#64).toNat % 64) + up (lo j - lo (clz64 t) + 11#32) <<< 52) +
          (x &&& 0x8000000000000000#64) = as_if_fmod_cr x y := by
  rw [h]
  refine ⟨fun c => pack_zero c, fun c => ?_⟩
  cases e : BitVec.ult j (clz64 t - 11#64)
  · exact pack_high c l e
  · exact pack_low c l e

/-- The last division of one word. -/
theorem Loop.short_end (h : Loop x y m n d j 0#32) (l : BitVec.ult (d &&& 63#64) 12#64 = true) :
    as_if_fmod_cr x y = pack x ((m <<< (d.toNat % 64)) % n) j ∧
      ((m <<< (d.toNat % 64)) % n).toNat < 2^53 := by
  rw [short_iff, decide_eq_true_iff] at l
  rw [shift_eq]
  refine ⟨h.short l, ?_⟩
  rw [BitVec.toNat_umod]
  exact Nat.lt_trans (Nat.mod_lt _ h.pos) h.below

/-- The last division of two words. -/
theorem Loop.long_end (h : Loop x y m n d j 0#32) (l : BitVec.ult (d &&& 63#64) 12#64 = false)
    {k : W64} (hk : k = 255#64 ∨ k = 63#64) :
    let t := mod128 (m <<< (d.toNat % 64)) (m >>> 1 >>> ((d &&& 63#64 ^^^ k).toNat % 64)) n
    as_if_fmod_cr x y = pack x t j ∧ t.toNat < 2^53 := by
  intro t
  rw [short_iff, decide_eq_false_iff_not, Nat.not_lt] at l
  refine ⟨?_, ?_⟩
  · rw [h.long l]
    unfold t
    rw [high_shift _ _ hk, shift_eq]
  · unfold t
    rw [mod128_toNat _ _ h.pos]
    exact Nat.lt_trans (Nat.mod_lt _ h.pos) h.below

end AsIf.Machine.Math64.Fmod
