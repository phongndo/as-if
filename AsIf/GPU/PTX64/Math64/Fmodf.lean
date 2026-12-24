import AsIf.GPU.PTX64.Loop
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Fmodf
import AsIf.Machine.Math64.TrigReduce

/-!
**The PTX text of `as_if_fmodf_cr` computes the Lean definition**, for all words.

The loop divides by the significand of `y`, 40 bits at a time. Its head is after a division, so the
counter is one step behind the one of the CPUs. If the upper half of a dividend is zero, the code
divides 32 bits.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

-- The divisor, the exponent, the distance, the significand, the distance times `2^37/40`, the low
-- half of the divisor, the counter and the first argument.
ptx_lift_loops as_if_fmodf_cr [(0x38, {
    vars := [(132, .word, 24), (141, .word, 32), (145, .word, 32), (180, .word, 64),
      (237, .word, 32), (241, .word, 24), (245, .word, 32), (249, .word, 32)]
    regs := [(64, .node 64), (475, .node 65)] })]

namespace Fmodf

open Math64.Fmodf

variable {x y : W} {m n q : W64} {k j c s : W}

/-- `c` counts up to zero, and the division for its present value is done. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [n, j, k, m, q, n', c, x'] =>
    x' = up (lo x) ∧ k = up (lo k) ∧ j = up (lo j) ∧ n' = n ∧
      q = (up (lo k) * 0xcccccccd#64) >>> 32 ∧
      Loop (lo x) (lo y) m n (lo k) (lo j) (0#32 - (lo c + 1#32))
  | _, _ => False

def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := match vs with
  | [_, _, _, _, _, _, c, _] => (0#32 - (lo c + 1#32)).toNat
  | _ => 0

theorem quot (hq : q = (up k * 0xcccccccd#64) >>> 32) : q >>> 5 = up (k / 40#32) := by
  rw [hq, ← BitVec.shiftRight_add, div40]

/-- The upper half of a dividend is zero, so 32 bits are enough. -/
theorem rem_low {a : W64} (hn : n ≠ 0#64) (l : a.toNat < 2^63)
    (z : (a &&& 0x7fffffff00000000#64 == 0#64) = true) :
    up (lo (Tr.rem.eval 0#64 (up (lo a)) n)) = a % n := by
  have small : a.toNat < 2^32 := by
    have e : a &&& 0xffffffff00000000#64 = 0#64 := by
      have t : a.getLsbD 63 = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow l]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have b := congrArg (BitVec.getLsbD · i) (eq_of_beq z)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at b ⊢
      by_cases h : i = 63
      · rw [h, t, Bool.false_and]
      · have key : ∀ i < 64, i ≠ 63 → (0xffffffff00000000#64).getLsbD i =
            (0x7fffffff00000000#64).getLsbD i := by decide
        rw [key i hi h]; exact b
    have s : a >>> 32 = 0#64 := by
      have f : (a &&& 0xffffffff00000000#64) >>> 32 = 0#64 >>> 32 := by rw [e]
      simp only [BitVec.ushiftRight_and_distrib, BitVec.zero_ushiftRight] at f
      rw [← f]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show ((0xffffffff00000000#64) >>> 32).toNat = 2^32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    have f := congrArg BitVec.toNat s
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl] at f
    omega
  have same {b : W64} (h : b.toNat < 2^32) : up (lo b) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_up, lo_toNat, Nat.mod_eq_of_lt h]
  rw [same small, rem_eq _ hn]
  refine same (Nat.lt_of_le_of_lt ?_ small)
  rw [BitVec.toNat_umod]
  exact Nat.mod_le _ _

/-- The step of the loop if all bits of the dividend are zero. -/
theorem rem_zero {a : W64} {b : W} (hn : n ≠ 0#64) (z : (a <<< 40 == 0#64) = true) :
    up (lo (Tr.rem.eval 0#64 (up (b <<< 40)) n)) = (a <<< 40) % n := by
  have e : b <<< 40 = 0#32 := BitVec.shiftLeft_eq_zero (by decide)
  rw [e, show up 0#32 = 0#64 from rfl, rem_eq _ hn, eq_of_beq z, BitVec.zero_umod]
  rfl

/-- The last division and the result, after the loop and without it. -/
theorem ends (h : Loop x y m n k j 0#32) (hq : q = (up k * 0xcccccccd#64) >>> 32)
    (hs : s = k - lo (q >>> 5) * 40#32) :
    let a := bif BitVec.ult s 64#32 then m <<< (s.toNat % 64) else 0#64
    let r (t : W64) := d2f (dmul (up (j + 874#32) <<< 52) ((Un.u2d 64).eval t))
    Branch (a &&& 0x7fffffff00000000#64 == 0#64)
      (n ≠ 0#64 ∧ ∀ u : W64, Tag.s.Same u (up (r (up (lo (Tr.rem.eval 0#64 (up (lo a)) n))))) →
        x &&& 0x80000000#32 ||| lo u = as_if_fmodf_cr x y ∧
          (up (as_if_fmodf_cr x y)).toNat < 4294967296)
      (n ≠ 0#64 ∧ ∀ u : W64, Tag.s.Same u (up (r (Tr.rem.eval 0#64 a n))) →
        x &&& 0x80000000#32 ||| lo u = as_if_fmodf_cr x y ∧
          (up (as_if_fmodf_cr x y)).toNat < 4294967296) := by
  intro a r
  have lt : (k % 40#32).toNat < 40 := by
    rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by decide)
  have es : s.toNat = (k % 40#32).toNat := by
    have e := shift_arm k
    have l := k.isLt
    rw [hs, quot hq, AsIf.Machine.lo_up]
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
      show (40#32).toNat = 40 from rfl]
    omega
  have ea : a = m <<< (k % 40#32).toNat := by
    show (bif _ then _ else _) = _
    rw [ult64, es, decide_eq_true (by omega), Bool.cond_true, Nat.mod_eq_of_lt (by omega)]
  have la : a.toNat < 2^63 := by
    have hm := h.small
    rw [ea, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ lt)) (by decide)) (by decide)
  have fin {t u : W64} (ht : t = a % n) (g : Tag.s.Same u (up (r t))) :
      x &&& 0x80000000#32 ||| lo u = as_if_fmodf_cr x y ∧
        (up (as_if_fmodf_cr x y)).toNat < 4294967296 := by
    obtain ⟨nn, e⟩ := h.last (s := (k % 40#32).toNat) (t := t) rfl (by rw [ht, ea])
    have er : r t = d2f (dmul (up (j + 874#32) <<< 52) (u64d t)) := by
      show d2f (dmul _ ((Un.u2d 64).eval t)) = _
      rw [Math64.Trig.u2d_eq]
    rw [er] at g
    rw [same_s g nn, BitVec.or_comm]
    exact ⟨e, word_lt _⟩
  exact ⟨fun z => ⟨h.ne, fun u g => fin (rem_low h.ne la z) g⟩,
    fun _ => ⟨h.ne, fun u g => fin (rem_eq _ h.ne) g⟩⟩

/-- The two tests of the special cases. -/
theorem first (x y : W64) : (BitVec.ult (x &&& 0x7fffffff#64) (y &&& 0x7fffffff#64) &&
      BitVec.ult (y &&& 0x7fffffff#64) 0x7f800001#64) =
    (BitVec.ult (lo x &&& 0x7fffffff#32) (lo y &&& 0x7fffffff#32) &&
      BitVec.ule (lo y &&& 0x7fffffff#32) 0x7f800000#32) := by
  rw [mag_up x, mag_up y, ult_mag, ule_inf]

theorem second (x : W64) (b : W) : (BitVec.ult (x &&& 0x7fffffff#64) 0x7f800000#64 &&
      BitVec.ult (b - 1#32) 0x7f800000#32) =
    !((BitVec.ule 0x7f800000#32 (lo x &&& 0x7fffffff#32) || BitVec.ult 0x7f800000#32 b) ||
      (b == 0#32)) := by
  have e : BitVec.ult (b - 1#32) 0x7f800000#32 = !(BitVec.ult 0x7f800000#32 b || b == 0#32) := by
    have l := b.isLt
    rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, Bool.eq_iff_iff, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_true_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      ← BitVec.toNat_inj, BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
      show (0x7f800000#32).toNat = 0x7f800000 from rfl, show (0#32).toNat = 0 from rfl]
    omega
  rw [e, ← inf_ule, mag_up x, Bool.or_assoc]
  generalize BitVec.ult (up _) _ = p, (BitVec.ult _ b || b == 0#32) = q
  cases p <;> cases q <;> rfl

/-- The exponent of a number, from the maximum with one. -/
theorem exponent (a : W64) (b : W) : (bif a == 0#64 then 1#32 else b) - 1#32 =
    bif a == 0#64 then 0#32 else b - 1#32 := by
  cases a == 0#64
  · rfl
  · exact BitVec.sub_self 1#32

theorem apart {i j e : W} (h : e - 1#32 = i) : ~~~j + e = i - j := by
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The number of the steps. -/
theorem count (h : BitVec.ult k 40#32 = false) (hq : q = (up k * 0xcccccccd#64) >>> 32) :
    (bif BitVec.ult q 32#64 then 1#32 else lo (q >>> 5)) = k / 40#32 := by
  have e := quot hq
  have big : ¬ q.toNat < 32 := by
    intro l
    have f := congrArg BitVec.toNat e
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, show (40#32).toNat = 40 from rfl] at h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_up, BitVec.toNat_udiv,
      show (40#32).toNat = 40 from rfl] at f
    omega
  rw [BitVec.ult_eq_decide, show (32#64).toNat = 32 from rfl, decide_eq_false big, Bool.cond_false,
    e, AsIf.Machine.lo_up]

theorem next (h : Loop x y m n k j (0#32 - (c + 1#32))) (e : (c == 0xffffffff#32) = false) :
    Loop x y ((m <<< 40) % n) n k j (0#32 - (c + 1#32 + 1#32)) ∧
      (0#32 - (c + 1#32 + 1#32)).toNat < (0#32 - (c + 1#32)).toNat := by
  have l := c.isLt
  have n0 : c.toNat ≠ 0xffffffff := fun z => by
    rw [show c = 0xffffffff#32 from BitVec.eq_of_toNat_eq z] at e; cases e
  have t : (0#32 - (c + 1#32)).toNat = (0#32 - (c + 1#32 + 1#32)).toNat + 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨h.next t, by omega⟩

/-- The first step, which is before the head. -/
theorem enter (h : Loop x y m n k j (k / 40#32)) (l : BitVec.ult k 40#32 = false) :
    Loop x y ((m <<< 40) % n) n k j (0#32 - (0#32 - k / 40#32 + 1#32)) := by
  have := k.isLt
  have t : (k / 40#32).toNat = k.toNat / 40 := BitVec.toNat_udiv ..
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, show (40#32).toNat = 40 from rfl] at l
  generalize k / 40#32 = c at t h ⊢
  refine h.next ?_
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Fmodf

open Math64.Fmodf in
theorem fmodf {W : World} : Fulfils W Lib.as_if_fmodf_cr Specs.as_if_fmodf_cr := by
  ptx_start_loops as_if_fmodf_cr [] Fmodf.Inv Fmodf.left
  · machine_goal [x, y]
    ptx_contract
    have lt := word_lt (as_if_fmodf_cr (lo x) (lo y))
    rw [Fmodf.first, Fmodf.second]
    refine ⟨fun h1 => ⟨(first_case h1).symm, lt⟩, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
    · rw [Bool.not_eq_true'] at h2
      have g := start (x := lo x) (y := lo y) ⟨h1, h2⟩
      rw [← sig_fst x, ← sig_fst y, ← sig_snd x, ← sig_snd y] at g
      intro x1 x2 m w4 n k q
      have e4 : w4 = _ := Fmodf.exponent x2 (lo x2)
      have e6 : k = _ - w4 := Fmodf.apart (Fmodf.exponent x1 (lo x1))
      have hq : q = (up k * 0xcccccccd#64) >>> 32 := rfl
      have g : Loop (lo x) (lo y) m n k w4 (k / 40#32) := by rw [e6, e4]; exact g
      clear_value m w4 n k q
      refine ⟨fun h3 => Fmodf.ends (g.none h3) hq rfl, fun h3 => ?_⟩
      intro w8
      have e8 : w8 = 0#32 - k / 40#32 := congrArg (0#32 - ·) (Fmodf.count h3 hq)
      have g' := Fmodf.enter g h3
      rw [← e8] at g'
      refine ⟨fun z => ⟨g.ne, trivial, trivial, trivial, trivial, hq, ?_⟩,
        fun _ => ⟨g.ne, trivial, trivial, trivial, trivial, hq, ?_⟩⟩
      · rw [Fmodf.rem_zero g.ne z]; exact g'
      · rw [rem_eq _ g.ne]; exact g'
    · rw [Bool.not_eq_false'] at h2
      exact ⟨(second_case h1 h2).symm, lt⟩
  loop_pieces
  machine_goal [x, y] [n, j, k, m, q, n', c, x']
  ptx_contract
  obtain ⟨rfl, hk, hj, rfl, hq, g⟩ := inv
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [eq_of_beq e] at g
    rw [AsIf.Machine.lo_up]
    exact Fmodf.ends g hq rfl
  · obtain ⟨g', l⟩ := Fmodf.next g e
    refine ⟨fun z => ⟨g.ne, ⟨rfl, hk, hj, rfl, hq, ?_⟩, l⟩,
      fun _ => ⟨g.ne, ⟨rfl, hk, hj, rfl, hq, ?_⟩, l⟩⟩
    · rw [Fmodf.rem_zero g.ne z]; exact g'
    · rw [rem_eq _ g.ne]; exact g'

end AsIf.GPU.PTX64.Machine64
