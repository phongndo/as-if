import AsIf.Machine.Math64.LnSide

/-!
`asif_m64_ln_try` for both architectures: the calls that it makes, in a heap with several arrays,
and the state of its loop.

The function has five own arrays: the two totals, `ln 2`, and the logarithms of the two mantissas.
At the end it subtracts the second total from the first, and looks at the upper limbs of the
difference: if they all are 0, or all bits of them are 1, the difference is too small to tell its
sign with `n` limbs, and the answer is 0.
-/

namespace AsIf.Machine

open AsIf.Math64

section
variable {h K : Heap} {bs : List Block} {l m w : List W64} {o p : Bool}
  {r c n x y s minus pos neg a : W64}

theorem LnRatio.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (n7 : 7 ≤ n.toNat) (lt : n.toNat < 2^55) (c1 : 32 ≤ c.toNat)
    (c2 : c.toNat ≤ 64) : LnRatio.pre [r, c, n] K ∧ ∀ K', LnRatio.post [r, c, n] K [] K' →
      Blocks h (bs.set i ⟨r.toNat, asif_m64_ln_ratio l c n.toNat, o⟩) K' := by
  have ⟨d, e'⟩ := v.dest i g e
  refine ⟨⟨d, n7, lt, c1, c2⟩, fun K' k => ?_⟩
  have k := k.2
  rw [e'] at k
  exact v.wrote i g (Defined.ln_ratio_length ..) k

theorem LnMantissa.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (n7 : 7 ≤ n.toNat) (lt : n.toNat < 2^55) (hx : Mantissa x) :
    LnMantissa.pre [r, x, n] K ∧ ∀ K', LnMantissa.post [r, x, n] K [] K' →
      Blocks h (bs.set i ⟨r.toNat, asif_m64_ln_mantissa l x n.toNat, o⟩) K' := by
  have ⟨d, e'⟩ := v.dest i g e
  refine ⟨⟨d, n7, lt, hx⟩, fun K' k => ?_⟩
  have k := k.2
  rw [e'] at k
  exact v.wrote i g (Defined.ln_mantissa_length ..) k

/-- The totals are at the places `i` and `j`, and the term at `k`. -/
theorem LnTerm.on (v : Blocks h bs K) (i j k : Nat) (g : bs[i]? = .some ⟨pos.toNat, l, o⟩)
    (g' : bs[j]? = .some ⟨neg.toNat, m, p⟩) (ne : i ≠ j) (e : l.length = n.toNat)
    (e' : m.length = n.toNat) (t : Source K bs k a.toNat n.toNat w) (n0 : 0 < n.toNat) :
    LnTerm.pre [pos, neg, a, x, y, s, minus, n] K ∧
      ∀ K', LnTerm.post [pos, neg, a, x, y, s, minus, n] K [] K' → Blocks h ((bs.set i
        ⟨pos.toNat, (asif_m64_ln_term l m w x y (lo s) (lo minus) n.toNat).1, o⟩).set j
        ⟨neg.toNat, (asif_m64_ln_term l m w x y (lo s) (lo minus) n.toNat).2, p⟩) K' := by
  have ⟨d, z⟩ := v.dest i g e
  have ⟨d', z'⟩ := v.dest j g' e'
  have off := v.off i j g g' ne (Nat.le_of_eq e.symm) (Nat.le_of_eq e'.symm)
  refine ⟨⟨d, d', t.array, off, n0⟩, fun K' q => ?_⟩
  have q := q.2
  unfold LnTerm.totals at q
  rw [z, z', t.words] at q
  exact (v.wrote i g (Defined.ln_term_length ..) rfl).wrote j
    ((List.getElem?_set_ne ne).trans g') (Defined.ln_term_length_2 ..) q

end

namespace LnTry

/-- The two totals after the logarithm of `z`. -/
def common (mz : W64) (ez : W) (n : Nat) : List W64 × List W64 :=
  let p := asif_m64_ln_term (limbs n) (limbs n) (asif_m64_ln_mantissa (limbs n) mz n) 1#64 1#64
    0#32 1#32 n
  asif_m64_ln_term p.1 p.2 (asif_m64_ln_ratio (limbs n) 64#64 n) (asif_m64_ln_abs ez) 1#64 0#32
    (cond (BitVec.sle 0#32 ez) 1#32 0#32) n

/-- The two totals at the end, if `mb = 0`: the base is `e`. -/
def natural (minus : W) (y : W64) (s : W) (mz : W64) (ez : W) (n : Nat) : List W64 × List W64 :=
  let p := common mz ez n
  asif_m64_ln_term p.1 p.2 (setNth (limbs n) (n-2) 1#64) 1#64 y s minus n

/-- The two totals at the end, with the logarithm of the base. -/
def based (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) (n : Nat) :
    List W64 × List W64 :=
  let p := common mz ez n
  let p := asif_m64_ln_term p.1 p.2 (asif_m64_ln_mantissa (limbs n) mb n) 1#64 y s minus n
  asif_m64_ln_term p.1 p.2 (asif_m64_ln_ratio (limbs n) 64#64 n) (asif_m64_ln_abs eb) y s
    (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) n

/-- What `i` limbs of the difference from the limb `n/3` on have besides copies of the sign. -/
def seen (P : List W64) (same : W64) (n i : Nat) : W64 :=
  loop (fun k high => high ||| (nth P (n/3 + k) ^^^ same)) i 0#64

/-- The answer from the borrow of the difference, and from what the loop saw. -/
def answer (below high : W64) : W64 := cond (high == 0#64) 0#64 (1#64 + below)

def verdict (p : List W64 × List W64) (n : Nat) : W64 :=
  let d := asif_m64_sub p.1 p.2 n
  answer d.1 (seen d.2 (0#64 - d.1) n (n - n/3))

variable {minus s eb ez : W} {y mb mz : W64} {n : Nat}

theorem try_natural : asif_m64_ln_try minus y s 0#64 eb mz ez n =
    verdict (natural minus y s mz ez n) n := rfl

theorem try_based (h : mb ≠ 0#64) : asif_m64_ln_try minus y s mb eb mz ez n =
    verdict (based minus y s mb eb mz ez n) n := by
  have e : (mb == 0#64) = false := beq_eq_false_iff_ne.2 h
  unfold asif_m64_ln_try
  rw [e]
  rfl

/-- The own arrays: the totals, `ln 2`, the logarithm of the base, and that of `z`. -/
def arrays (pos neg two b z : W64) (P N T B Z : List W64) : List Block :=
  [⟨pos.toNat, P, true⟩, ⟨neg.toNat, N, true⟩, ⟨two.toNat, T, true⟩, ⟨b.toNat, B, true⟩,
    ⟨z.toNat, Z, true⟩]

/-- They do not have the address 0. -/
def Some (pos neg two b z : W64) : Prop :=
  pos ≠ 0#64 ∧ neg ≠ 0#64 ∧ two ≠ 0#64 ∧ b ≠ 0#64 ∧ z ≠ 0#64

theorem common_length : (common mz ez n).1.length = n ∧ (common mz ez n).2.length = n := by
  unfold common
  exact ⟨by ln_len, by ln_len⟩

theorem natural_length : (natural minus y s mz ez n).1.length = n ∧
    (natural minus y s mz ez n).2.length = n := by
  unfold natural
  exact ⟨(Defined.ln_term_length ..).trans common_length.1,
    (Defined.ln_term_length_2 ..).trans common_length.2⟩

theorem based_length : (based minus y s mb eb mz ez n).1.length = n ∧
    (based minus y s mb eb mz ez n).2.length = n := by
  unfold based
  exact ⟨((Defined.ln_term_length ..).trans (Defined.ln_term_length ..)).trans common_length.1,
    ((Defined.ln_term_length_2 ..).trans (Defined.ln_term_length_2 ..)).trans common_length.2⟩

/-- Before the limb `i` of the difference. `a` is the answer of the function. -/
def Loop (h : Heap) (a n : W64) (pos neg two b z i high same below : W64) (K : Heap) : Prop :=
  Some pos neg two b z ∧ n.toNat/3 ≤ i.toNat ∧ i.toNat < n.toNat ∧ ∃ p : List W64 × List W64,
    a = verdict p n.toNat ∧ p.1.length = n.toNat ∧ below = (asif_m64_sub p.1 p.2 n.toNat).1 ∧
    same = 0#64 - below ∧
    high = seen (asif_m64_sub p.1 p.2 n.toNat).2 same n.toNat (i.toNat - n.toNat/3) ∧
    ∃ N T B Z, Blocks h (arrays pos neg two b z (asif_m64_sub p.1 p.2 n.toNat).2 N T B Z) K

section
variable {h K : Heap} {a n pos neg two b z i high same below : W64} {N T B Z : List W64}

theorem Loop.start {p : List W64 × List W64} (o : Some pos neg two b z) (e : a = verdict p n.toNat)
    (l : p.1.length = n.toNat) (n0 : 0 < n.toNat) (hi : i.toNat = n.toNat/3)
    (v : Blocks h (arrays pos neg two b z (asif_m64_sub p.1 p.2 n.toNat).2 N T B Z) K) :
    Loop h a n pos neg two b z i 0#64 (0#64 - (asif_m64_sub p.1 p.2 n.toNat).1)
      (asif_m64_sub p.1 p.2 n.toNat).1 K := by
  refine ⟨o, Nat.le_of_eq hi.symm, by omega, p, e, l, rfl, rfl, ?_, N, T, B, Z, v⟩
  rw [hi, Nat.sub_self]
  rfl

/-- One limb: what the code reads, and what follows. -/
theorem Loop.step (g : Loop h a n pos neg two b z i high same below K) :
    ∃ x, (allowed K.rd (pos.toNat + 8*i.toNat) 8 = true ∧
        BitVec.ofNat 64 (K.mem.read (pos.toNat + 8*i.toNat) 8) = x) ∧
      pos.toNat + 8*i.toNat < 2^64 ∧
      (i.toNat + 1 < n.toNat →
        Loop h a n pos neg two b z (i + 1#64) (high ||| (x ^^^ same)) same below K) ∧
      (n.toNat ≤ i.toNat + 1 → a = answer below (high ||| (x ^^^ same))) := by
  obtain ⟨o, hi, lt, p, e, l, rfl, rfl, eh, N, T, B, Z, v⟩ := g
  have ld : (asif_m64_sub p.1 p.2 n.toNat).2.length = n.toNat := (Defined.sub_length ..).trans l
  have rd := v.read 0 rfl (j := i.toNat) (by
    show _ < List.length _
    rw [ld]; exact lt)
  have room := (v.array ⟨pos.toNat, _, true⟩ (List.mem_of_getElem? (i := 0) rfl)).room
  dsimp only at room
  rw [ld] at room
  have next : seen (asif_m64_sub p.1 p.2 n.toNat).2 (0#64 - (asif_m64_sub p.1 p.2 n.toNat).1)
      n.toNat (i.toNat + 1 - n.toNat/3) = high ||| (nth (asif_m64_sub p.1 p.2 n.toNat).2 i.toNat ^^^
        (0#64 - (asif_m64_sub p.1 p.2 n.toNat).1)) := by
    rw [show i.toNat + 1 - n.toNat/3 = i.toNat - n.toNat/3 + 1 by omega, eh]
    show _ ||| (nth _ (n.toNat/3 + (i.toNat - n.toNat/3)) ^^^ _) = _
    rw [show n.toNat/3 + (i.toNat - n.toNat/3) = i.toNat by omega]
    rfl
  refine ⟨_, rd, by omega, fun more => ?_, fun last => ?_⟩
  · have s : (i + 1#64).toNat = i.toNat + 1 := Limb.succ lt
    refine ⟨o, by omega, by omega, p, e, l, rfl, rfl, ?_, N, T, B, Z, v⟩
    rw [s]
    exact next.symm
  · rw [e]
    unfold verdict
    dsimp only
    rw [← next, show i.toNat + 1 = n.toNat by omega]

end

/-! The absolute value and the signs of the exponents, which are 32-bit numbers. -/

open Sym in
theorem zext_low (e : W64) : ((Un.zext 32).eval e).toNat = (lo e).toNat := by
  show (up (lo e)).toNat = _
  exact BitVec.toNat_setWidth_of_le (by decide)

theorem slt_zero (e : W) : BitVec.slt e 0#32 = decide (2^31 ≤ e.toNat) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]

open Sym in
/-- The sign bit. -/
theorem sign_bit (e : W64) : Bi.shr.eval ((Un.zext 32).eval e) 31#64 =
    up (cond (BitVec.slt (lo e) 0#32) 1#32 0#32) := by
  rw [slt_zero]
  show up (lo e) >>> (31 % 64) = _
  rw [up_shr, up_inj]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (lo e).isLt
  simp only [Nat.reduceMod, Nat.reducePow] at this ⊢
  by_cases p : 2147483648 ≤ (lo e).toNat
  · rw [decide_eq_true p]
    show _ = 1
    omega
  · rw [decide_eq_false p]
    show _ = 0
    omega

open Sym in
theorem is_zero (m : W64) : Bi.eq.eval ((Un.zext 32).eval m) 0#64 =
    up (cond (lo m == 0#32) 1#32 0#32) := by
  show (cond (up (lo m) == up 0#32) 1#64 0#64 : W64) = _
  rw [up_beq]
  cases lo m == 0#32 <;> rfl

open Sym in
/-- `not` and `shr`. -/
theorem natural_sign (e : W64) : Bi.shr.eval (Bi.xor.eval ((Un.zext 32).eval e) 0xffffffff#64)
    31#64 = up (cond (BitVec.sle 0#32 (lo e)) 1#32 0#32) := by
  have f : Bi.xor.eval ((Un.zext 32).eval e) 0xffffffff#64 = up (~~~ lo e) := by
    show up (lo e) ^^^ up (BitVec.allOnes 32) = _
    unfold up
    rw [← BitVec.setWidth_xor, BitVec.xor_allOnes]
  rw [f]
  show up (~~~ lo e) >>> (31 % 64) = _
  rw [up_shr, up_inj]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.sle_eq_not_slt, slt_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_not]
  have := (lo e).isLt
  simp only [Nat.reduceMod, Nat.reducePow] at this ⊢
  by_cases p : 2147483648 ≤ (lo e).toNat
  · rw [decide_eq_true p]
    show _ = 0
    omega
  · rw [decide_eq_false p]
    show _ = 1
    omega

open Sym in
/-- The 32-bit negation. -/
theorem neg_low (e : W64) : (Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval e)) =
    up (0#32 - lo e) := by
  refine congrArg up ?_
  apply BitVec.eq_of_toNat_eq
  show ((0#64 - (Un.zext 32).eval e).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub, zext_low]
  simp only [BitVec.toNat_ofNat]
  omega

open Sym in
/-- `n/3` with a multiplication. -/
theorem third (n : W64) :
    (Bi.shr.eval (Bi.mulhu.eval n 0xaaaaaaaaaaaaaaab#64) 1#64).toNat = n.toNat/3 := by
  show (BitVec.ofNat 64 (n.toNat * (0xaaaaaaaaaaaaaaab#64 : W64).toNat / 2^64) >>>
    (1 % 64)).toNat = _
  have c : (0xaaaaaaaaaaaaaaab#64 : W64).toNat = 0xaaaaaaaaaaaaaaab := by decide
  have := n.isLt
  rw [c, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Nat.reduceMod] at this ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul]
  omega

end LnTry

end AsIf.Machine
