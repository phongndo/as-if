import AsIf.Machine.Step
import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbLoops
import AsIf.Optimizations.QuantScale

/-!
The contract of the two checks of scales in `kernels/quant_image`, for the proofs about their
bytes. A row is an array of blocks, and each block begins with a binary32 scale. The function
returns 1 if every scale passes the test and 0 otherwise, and it changes nothing in memory. For
`as_if_q4_scales_ok` the test is `Activation`, and for `as_if_q4_weights_ok` it is `Weight`, the two
conditions of `QuantScale.guarded_row`.
-/

namespace AsIf.Machine.Quant

open AsIf.Math64 AsIf.Machine.Sym AsIf.QuantScale

/-- The scale of block `i`, for blocks of `k` bytes from `p` on. -/
def scale (h : Heap) (k p i : Nat) : Nat := h.mem.read (p + k*i) 4

/-- `v` is 1 if the first `n` scales pass the test, and 0 if one of them does not. -/
def Checked (ok : Nat → Prop) (h : Heap) (k p n : Nat) (v : W64) : Prop :=
  (v = 1#64 ∧ ∀ i < n, ok (scale h k p i)) ∨ (v = 0#64 ∧ ∃ i < n, ¬ ok (scale h k p i))

/-- The row can be read, and it does not reach over the end of the address space. -/
def pre (k : Nat) : List W64 → Heap → Prop
  | [p, n], h => h.Array k p.toNat n.toNat false
  | _, _ => False

def post (k : Nat) (ok : Nat → Prop) : List W64 → Heap → List W64 → Heap → Prop
  | [p, n], h, [v], K => Checked ok h k p.toNat n.toNat v ∧ K = h
  | _, _, _, _ => False

def callee (call : Call) (k : Nat) (ok : Nat → Prop) : HCallee :=
  ⟨{ call with heap := true }, pre k, post k ok⟩

/-- The caller sees 1 exactly if all scales pass. -/
theorem Checked.one_iff {ok : Nat → Prop} {h : Heap} {k p n : Nat} {v : W64}
    (c : Checked ok h k p n v) : v = 1#64 ↔ ∀ i < n, ok (scale h k p i) := by
  rcases c with ⟨e, a⟩ | ⟨rfl, i, l, b⟩
  · exact ⟨fun _ => a, fun _ => e⟩
  · exact ⟨fun g => absurd g (by decide), fun a => absurd (a i l) b⟩

/-! ## The loop -/

variable {ok : Nat → Prop} {h : Heap} {k : Nat} {p n i v x : W64}

theorem Checked.start : Checked ok h k q 0 1#64 := .inl ⟨rfl, fun _ l => nomatch l⟩

theorem Checked.pass {i : Nat} (c : Checked ok h k q i v) (s : ok (scale h k q i)) :
    Checked ok h k q (i+1) v := by
  rcases c with ⟨e, a⟩ | ⟨e, j, l, b⟩
  · refine .inl ⟨e, fun j l => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact a j l
    · exact s
  · exact .inr ⟨e, j, by omega, b⟩

theorem Checked.stop {i m : Nat} (s : ¬ ok (scale h k q i)) (l : i < m) :
    Checked ok h k q m 0#64 := .inr ⟨rfl, i, l, s⟩

/-- The address of block `i`, for code that moves a pointer. -/
theorem block_at {c : W64} (a : h.Array c.toNat p.toNat n.toNat false) (pos : 4 ≤ c.toNat)
    (l : i.toNat < n.toNat) :
    (p + c * i).toNat = p.toNat + c.toNat*i.toNat ∧
      allowed h.rd (p.toNat + c.toNat*i.toNat) 4 = true := by
  have r := a.room
  have m : c.toNat*(i.toNat+1) ≤ c.toNat*n.toNat := Nat.mul_le_mul_left _ l
  rw [Nat.mul_add, Nat.mul_one] at m
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  · exact allowed_iff.2 ⟨by omega, fun j g => a.ok _ (span_iff.2 (by omega))⟩

theorem block_next (p c i : W64) : p + c * i + c = p + c * (i + 1#64) := by
  rw [BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

/-! ## The tests on a word -/

/-- What a load of 4 bytes gives. -/
theorem load {a : Nat} (e : x = BitVec.ofNat 64 (h.mem.read a 4)) :
    x.toNat = h.mem.read a 4 ∧ x.toNat < 2^32 := by
  have l : h.mem.read a 4 < 256^4 := Mem.read_lt ..
  subst e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem bit_zero (m k : Nat) : m &&& 2^k = 0 ↔ m / 2^k % 2 = 0 := by
  have e : m.testBit k = decide (m / 2^k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro z
    have b : (m &&& 2^k).testBit k = false := by rw [z, Nat.zero_testBit]
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, e, decide_eq_false_iff_not] at b
    omega
  · intro z
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases c : k = j
    · subst c
      rw [e, decide_eq_false (by omega), Bool.false_and]
    · rw [Nat.testBit_two_pow_of_ne c, Bool.and_false]

/-- `testl $0x4000ffff`: the two conditions on a weight in one test. -/
theorem weight_iff (l : x.toNat < 2^32) : x &&& 0x4000ffff#64 = 0#64 ↔ Weight x.toNat := by
  unfold Weight
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  show x.toNat &&& (0xffff ||| 2^30) = 0 ↔ _
  rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff, bit_zero,
    show 0x7fffffff = 2^31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro ⟨a, b⟩
    exact ⟨l, a, by omega⟩
  · intro ⟨_, a, b⟩
    exact ⟨a, by omega⟩

/-! ## The state at the loop -/

/-- The counter after a step is 0 exactly after the last block. -/
theorem count_zero : n - i + 18446744073709551615#64 = 0#64 ↔ n = i + 1#64 := by
  rw [Limb.sub_next]
  constructor
  · intro e
    have e := congrArg (· + (i + 1#64)) e
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using e
  · intro e
    rw [← e, BitVec.sub_self]

/-- `subs` by 1 and `b.eq` or `cbz`: this was the last block. -/
theorem arm_end : (Bi.eq.eval (n - i) 1#64 == 0#64) = false ↔ n = i + 1#64 := by
  have e : (n - i == 1#64) = (n == i + 1#64) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor <;> intro h
    · rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
    · rw [h, BitVec.add_comm, BitVec.add_sub_cancel]
  show ((cond (n - i == 1#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [e, ← beq_iff_eq (a := n)]
  cases n == i + 1#64 <;> decide

theorem arm_on : (Bi.eq.eval (n - i) 1#64 == 0#64) = true ↔ n ≠ i + 1#64 := by
  rw [← Bool.not_eq_false, arm_end]

/-- The first `i` of `n` blocks of `c` bytes are done, with the result `v` so far. The address of the
next block is `d`, and there are `m` blocks to do. -/
structure At (ok : Nat → Prop) (c : W64) (h : Heap) (p n v d m i : W64) (K : Heap) : Prop where
  lt : i.toNat < n.toNat
  done : Checked ok h c.toNat p.toNat i.toNat v
  addr : d = p + c * i
  count : m = n - i
  heap : K = h

namespace At

variable {K : Heap} {c d m : W64}

theorem first (ne : 0 < n.toNat) : At ok c h p n 1#64 p n 0#64 h :=
  ⟨ne, Checked.start, by rw [BitVec.mul_zero, BitVec.add_zero], (BitVec.sub_zero n).symm, rfl⟩

/-- After a step that is not the last one. -/
theorem next (s : At ok c h p n v d m i K) (ne : n ≠ i + 1#64) {w : W64}
    (f : Checked ok h c.toNat p.toNat (i.toNat+1) w) :
    At ok c h p n w (d + c) (m + 18446744073709551615#64) (i + 1#64) K ∧
      (m + 18446744073709551615#64).toNat < m.toNat := by
  obtain ⟨lt, -, rfl, rfl, rfl⟩ := s
  exact ⟨⟨LimbLoops.more lt ne, by rw [Limb.succ (n := n) lt]; exact f, block_next .., Limb.sub_next ..,
    rfl⟩, LimbLoops.left_down lt⟩

/-- After the last step. -/
theorem last (s : At ok c h p n v d m i K) (e : n = i + 1#64) {w : W64}
    (f : Checked ok h c.toNat p.toNat (i.toNat+1) w) :
    Checked ok h c.toNat p.toNat n.toNat w := by
  rw [LimbLoops.last s.lt e]; exact f

end At

theorem Checked.small {q i : Nat} (f : Checked ok h k q i v) : v.toNat < 2^32 := by
  rcases f with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

theorem Checked.zext {q i : Nat} (f : Checked ok h k q i v) : (Un.zext 32).eval v = v := by
  rcases f with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-! ## The weight test -/

theorem test_bool (b : Bool) : ((cond b 1#64 0#64 : W64) == 0#64) = !b := by cases b <;> decide

theorem Checked.weight {q i : Nat} (f : Checked Weight h k q i v)
    (e : x.toNat = scale h k q i) (l : x.toNat < 2^32) :
    Checked Weight h k q (i+1) (cond (x &&& 0x4000ffff#64 == 0#64) v 0#64) := by
  cases b : x &&& 0x4000ffff#64 == 0#64
  · exact Checked.stop (i := i) (fun a => by
      rw [← e, ← weight_iff l, ← beq_iff_eq, b] at a
      cases a) (Nat.lt_succ_self i)
  · exact f.pass (by rw [← e, ← weight_iff l, ← beq_iff_eq, b])

/-- `testl`, `cmovne`. -/
theorem x86_weight {q i : Nat} (f : Checked Weight h k q i v)
    (e : x.toNat = scale h k q i) (l : x.toNat < 2^32) :
    Checked Weight h k q (i+1) (Tr.sel.eval (Bi.xor.eval (Bi.eq.eval (Bi.and.eval x 0x4000ffff#64)
      0#64) 1#64) 0#64 ((Un.zext 32).eval v)) := by
  rw [f.zext]
  have c := f.weight e l
  revert c
  show _ → Checked _ _ _ _ _ (cond ((cond (x &&& 0x4000ffff#64 == 0#64) 1#64 0#64 : W64) ^^^ 1#64 ==
    0#64) v 0#64)
  cases x &&& 0x4000ffff#64 == 0#64 <;> exact id

/-- `tst`, `csel`. -/
theorem arm_weight {q i : Nat} (f : Checked Weight h k q i v)
    (e : x.toNat = scale h k q i) (l : x.toNat < 2^32) :
    Checked Weight h k q (i+1) (Tr.sel.eval (Bi.eq.eval (Bi.and.eval x 0x4000ffff#64) 0#64)
      ((Un.zext 32).eval v) 0#64) := by
  rw [f.zext]
  have c := f.weight e l
  revert c
  show _ → Checked _ _ _ _ _ (cond ((cond (x &&& 0x4000ffff#64 == 0#64) 1#64 0#64 : W64) ==
    0#64) 0#64 v)
  cases x &&& 0x4000ffff#64 == 0#64 <;> exact id

/-! ## The test of an activation -/

theorem low_iff : (x &&& 0x7fffff#64 == 0#64) = true ↔ x.toNat &&& 0x007fffff = 0 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and]; rfl

/-- `k` is a variable here: the kernel must not unfold the sum of a word and `2^64-1`. -/
theorem pred32 {k : W64} (hk : k.toNat = 18446744073709551615) (l : x.toNat < 2^32)
    (pos : x.toNat ≠ 0) : ((Un.zext 32).eval (x + k)).toNat = x.toNat - 1 := by
  rw [Sym.zext_toNat, BitVec.toNat_add, hk]
  omega

theorem and_toNat (a b : W64) : (Bi.and.eval a b).toNat = a.toNat &&& b.toNat := BitVec.toNat_and ..

/-- `x & (x - 1)` on 32 bits. -/
theorem power_iff (l : x.toNat < 2^32) (pos : x.toNat ≠ 0) :
    Bi.and.eval x ((Un.zext 32).eval (x + 18446744073709551615#64)) = 0#64 ↔
      x.toNat &&& (x.toNat - 1) = 0 := by
  rw [← BitVec.toNat_inj, and_toNat, pred32 (BitVec.toNat_ofNat ..) l pos, BitVec.toNat_ofNat,
    Nat.zero_mod]

/-- The same with the operands in the other order. -/
theorem power_iff' (l : x.toNat < 2^32) (pos : x.toNat ≠ 0) :
    Bi.and.eval ((Un.zext 32).eval (x + 18446744073709551615#64)) x = 0#64 ↔
      x.toNat &&& (x.toNat - 1) = 0 := by
  rw [← power_iff l pos]
  show _ &&& _ = _ ↔ _ &&& _ = _
  rw [BitVec.and_comm]

/-- `negl` and `jo`: only the word of `-0` overflows. -/
theorem x86_minus_zero (l : x.toNat < 2^32) :
    (Bi.shr.eval (Bi.and.eval x ((Un.zext 32).eval (Bi.sub.eval 0#64 x))) 31#64 == 0#64) = false ↔
      x.toNat = 0x80000000 := by
  have e : ((Un.zext 32).eval (Bi.sub.eval 0#64 x)).toNat = (2^32 - x.toNat) % 2^32 := by
    rw [Sym.zext_toNat, show Bi.sub.eval 0#64 x = 0#64 - x from rfl, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [← Bool.not_eq_true, beq_iff_eq, ← BitVec.toNat_inj]
  show ¬ ((x &&& _) >>> (31 % 64)).toNat = 0 ↔ _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, e, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow]
  have a : x.toNat / 2^31 = 0 ∨ x.toNat / 2^31 = 1 := by omega
  have b : (2^32 - x.toNat) % 2^32 / 2^31 = 0 ∨ (2^32 - x.toNat) % 2^32 / 2^31 = 1 := by omega
  rcases a with a | a <;> rcases b with b | b <;> simp only [Nat.reduceMod, a, b] <;>
    (constructor <;> intro h <;> first | omega | exact absurd rfl h | decide)

theorem byte_bit (y : W64) (b : Bool) :
    (Un.zext 8).eval (Bi.or.eval (Bi.and.eval y 18446744073709551360#64) (cond b 1#64 0#64)) =
      cond b 1#64 0#64 := by
  show ((y &&& 18446744073709551360#64 ||| cond b 1#64 0#64).setWidth 8).setWidth 64 = _
  have z : (y &&& 18446744073709551360#64).setWidth 8 = 0#8 := by
    rw [BitVec.setWidth_and]
    exact BitVec.and_zero
  rw [BitVec.setWidth_or, z, BitVec.zero_or]
  cases b <;> rfl

theorem limit_iff : x.toNat ≤ 0x77800000 ↔ BitVec.ult x 2004877313#64 = true := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

theorem minus_zero_iff : x.toNat = 0x80000000 ↔ (x == 2147483648#64) = true := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]

/-- `setb`, `sete` and `andb` for a power of two below the limit, or 0. -/
theorem x86_normal (y z : W64) :
    (Bi.xor.eval (Bi.eq.eval (Bi.and.eval
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval y 18446744073709551360#64)
        (Bi.ult.eval x 2004877313#64)))
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval z 18446744073709551360#64)
        (Bi.eq.eval (Bi.and.eval x 8388607#64) 0#64)))) 0#64) 1#64 == 0#64) = false ↔
      x.toNat ≤ 0x77800000 ∧ x.toNat &&& 0x007fffff = 0 := by
  rw [show Bi.ult.eval x 2004877313#64 = cond (BitVec.ult x 2004877313#64) 1#64 0#64 from rfl,
    show Bi.eq.eval (Bi.and.eval x 8388607#64) 0#64 = cond (x &&& 0x7fffff#64 == 0#64) 1#64 0#64
      from rfl, byte_bit, byte_bit, ← low_iff, limit_iff]
  cases BitVec.ult x 2004877313#64 <;> cases x &&& 0x7fffff#64 == 0#64 <;> decide

/-- `cmpl $0x7fffff` and `ja`. -/
theorem x86_above :
    (Bi.xor.eval (Bi.or.eval (Bi.ult.eval x 8388607#64) (Bi.eq.eval x 8388607#64)) 1#64 == 0#64) =
      false ↔ 0x7fffff < x.toNat := by
  rw [show Bi.ult.eval x 8388607#64 = cond (BitVec.ult x 8388607#64) 1#64 0#64 from rfl,
    show Bi.eq.eval x 8388607#64 = cond (x == 8388607#64) 1#64 0#64 from rfl]
  have a : BitVec.ult x 8388607#64 = true ↔ x.toNat < 0x7fffff := by
    rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
  have b : (x == 8388607#64) = true ↔ x.toNat = 0x7fffff := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  revert a b
  cases BitVec.ult x 8388607#64 <;> cases x == 8388607#64 <;> intro a b <;>
    simp only [Bool.false_eq_true, false_iff, true_iff] at a b <;>
    (constructor <;> intro h <;> first | omega | exact absurd h (by decide) | rfl)

/-- What the branches say together. -/
theorem activation_iff : Activation x.toNat ↔
    (x.toNat ≤ 0x77800000 ∧ x.toNat &&& 0x007fffff = 0) ∨ x.toNat = 0x80000000 ∨
      (x.toNat ≤ 0x7fffff ∧ x.toNat &&& (x.toNat - 1) = 0) := by
  unfold Activation
  rw [show x.toNat < 0x00800000 ↔ x.toNat ≤ 0x7fffff by omega]

/-- `tst`, `ccmp`, `ccmp` and `b.eq` for the first two cases of `Activation`. -/
theorem arm_normal :
    (Tr.sel.eval (Tr.sel.eval (Bi.eq.eval (Bi.and.eval x 8388607#64) 0#64)
      (Bi.xor.eval (Bi.ult.eval x 2004877313#64) 1#64) 1#64) (Bi.eq.eval x 2147483648#64) 1#64 ==
        0#64) = false ↔
      (x.toNat ≤ 0x77800000 ∧ x.toNat &&& 0x007fffff = 0) ∨ x.toNat = 0x80000000 := by
  rw [show Bi.ult.eval x 2004877313#64 = cond (BitVec.ult x 2004877313#64) 1#64 0#64 from rfl,
    show Bi.eq.eval (Bi.and.eval x 8388607#64) 0#64 = cond (x &&& 0x7fffff#64 == 0#64) 1#64 0#64
      from rfl, show Bi.eq.eval x 2147483648#64 = cond (x == 2147483648#64) 1#64 0#64 from rfl,
    ← low_iff, limit_iff, minus_zero_iff]
  cases BitVec.ult x 2004877313#64 <;> cases x &&& 0x7fffff#64 == 0#64 <;>
    cases x == 2147483648#64 <;> decide

/-- `lsr` by 23 and `cbnz`. -/
theorem arm_above : (Bi.shr.eval x 23#64 == 0#64) = false ↔ 0x7fffff < x.toNat := by
  rw [← Bool.not_eq_true, beq_iff_eq, ← BitVec.toNat_inj]
  show ¬ (x >>> (23 % 64)).toNat = 0 ↔ _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reduceMod, Nat.reducePow]
  omega

end AsIf.Machine.Quant
