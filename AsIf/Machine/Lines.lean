import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Forget
import AsIf.Machine.Proof
import AsIf.Machine.Math64.Limb
import AsIf.Optimizations.LineBatch

/-!
Arrays of doubles in a heap, as `LineBatch` sees them: a function from places to words.

`view h p` has the double at `p + 8*i` for the place `i`, which may be negative. `Out h p N m K`
says that the heap `K` is `h` apart from the `N` doubles at `p`, and that these are those of `m`,
where a NaN counts as any other one: the processors do not say which NaN an operation returns. A
load from another array gives what was there at the start (`Out.load`), and a store is
`LineBatch.set` (`Out.put`).
-/

namespace AsIf.Machine.Lines

open AsIf.Math64 AsIf.Optimizations Sym

variable {h K : Heap} {p N : Nat} {m : LineBatch.Mem W64}

/-- The doubles around `p`, by place. -/
def view (h : Heap) (p : Nat) : LineBatch.Mem W64 := fun i =>
  BitVec.ofNat 64 (h.mem.read (p + 8*i).toNat 8)

theorem view_at {x : Nat} {i : Int} (e : (x : Int) = p + 8*i) :
    BitVec.ofNat 64 (h.mem.read x 8) = view h p i := by
  unfold view; rw [← e, Int.toNat_natCast]

/-- Two doubles are equal, or both are NaN. -/
abbrev Like (v w : W64) : Prop := Tag.d.Same v w

theorem Like.refl (v : W64) : Like v v := .inl rfl

theorem Like.symm {v w : W64} : Like v w → Like w v
  | .inl e => .inl e.symm
  | .inr e => .inr ⟨e.2, e.1⟩

theorem Like.trans {u v w : W64} : Like u v → Like v w → Like u w
  | .inl e, h => e ▸ h
  | h, .inl e => e ▸ h
  | .inr e, .inr f => .inr ⟨e.1, f.2⟩

/-- The heap is `h` with the doubles `m` at `p`. -/
structure Out (h : Heap) (p N : Nat) (m : LineBatch.Mem W64) (K : Heap) : Prop where
  rest : ∃ l, l.length = N ∧ K = h.fill 8 p l
  like : ∀ i : Nat, i < N → Like (view K p i) (m i)

theorem Out.start : Out h p N (view h p) h :=
  ⟨⟨_, Heap.words_length, (Heap.fill_words (Nat.le_refl 8)).symm⟩, fun _ _ => .refl _⟩

/-- Only the places of the array matter. -/
theorem Out.congr {m' : LineBatch.Mem W64} (o : Out h p N m K) (e : ∀ i : Nat, i < N → m i = m' i) :
    Out h p N m' K := ⟨o.rest, fun i lt => e i lt ▸ o.like i lt⟩

/-- Everything apart from the array is as it was. -/
theorem Out.mem (o : Out h p N m K) {a : Nat} (i : span p (8*N) a = false) :
    K.mem a = h.mem a := by
  obtain ⟨⟨l, rfl, rfl⟩, -⟩ := o
  show cond (h.wr a && span p (8*l.length) a) _ _ = _
  rw [i, Bool.and_false, Bool.cond_false]

theorem Out.rd (o : Out h p N m K) : K.rd = h.rd := by obtain ⟨⟨l, -, rfl⟩, -⟩ := o; rfl
theorem Out.wr (o : Out h p N m K) : K.wr = h.wr := by obtain ⟨⟨l, -, rfl⟩, -⟩ := o; rfl

/-- A load from another array. `c` is any place in it. -/
theorem Out.load (o : Out h p N m K) {q M c : Nat} {w : Bool} (a : h.Array 8 q M w)
    (ap : Apart q (8*M) p (8*N)) {x : Nat} {i : Int} (e : (x : Int) = c + 8*i) (lo : q ≤ x)
    (hi : x + 8 ≤ q + 8*M) :
    allowed K.rd x 8 = true ∧ BitVec.ofNat 64 (K.mem.read x 8) = view h c i := by
  have r := a.room
  have s {j : Nat} (lt : j < 8) : span q (8*M) (x+j) = true := span_iff.2 (by omega)
  refine ⟨allowed_iff.2 ⟨by omega, fun j lt => ?_⟩, ?_⟩
  · rw [o.rd]; exact a.rd (s lt)
  · rw [← view_at e]
    exact congrArg _ (Mem.read_congr fun j lt => o.mem (ap.not (s lt)))

/-- A load from the array itself. -/
theorem Out.back (o : Out h p N m K) (a : h.Array 8 p N true) {x n : Nat} (e : x = p + 8*n)
    (lt : n < N) :
    allowed K.rd x 8 = true ∧ Like (BitVec.ofNat 64 (K.mem.read x 8)) (m n) := by
  have r := a.room
  refine ⟨allowed_iff.2 ⟨by omega, fun j g => ?_⟩, ?_⟩
  · rw [o.rd]; exact a.rd (span_iff.2 (by omega))
  · rw [view_at (p := p) (i := n) (by omega)]; exact o.like n lt

/-- A store to the array. -/
theorem Out.put (o : Out h p N m K) (a : h.Array 8 p N true) {x n : Nat} {v w : W64}
    (e : x = p + 8*n) (lt : n < N) (s : Like v w) :
    allowed K.wr x 8 = true ∧ Out h p N (LineBatch.set m n w) (K.store x 8 v.toNat) := by
  subst e
  have al : allowed h.wr (p + 8*n) 8 = true := a.get (k := 8) lt
  refine ⟨o.wr ▸ al, ?_, fun i li => ?_⟩
  · obtain ⟨⟨l, hl, rfl⟩, -⟩ := o
    exact ⟨l.set n v, by rw [List.length_set, hl], Heap.store_fill (hl ▸ lt) v⟩
  · have wr {j : Nat} (g : j < 8) : K.wr (p + 8*i + j) = true := by
      rw [o.wr]; exact a.ok _ (span_iff.2 (by omega))
    rw [← view_at (x := p + 8*i) (by omega)]
    have rd : (K.store (p + 8*n) 8 v.toNat).mem.read (p + 8*i) 8 =
        (K.mem.write (p + 8*n) 8 v.toNat).read (p + 8*i) 8 := Mem.read_congr fun j g => by
      show cond (K.wr _) _ _ = _
      rw [wr g]; rfl
    rw [rd]
    by_cases c : i = n
    · subst c
      rw [LineBatch.set_same, Mem.read_write_prefix _ _ _ (Nat.le_refl 8),
        Nat.mod_eq_of_lt (by rw [pow256]; exact v.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact s
    · rw [LineBatch.set_other (by omega)]
      have far : (K.mem.write (p + 8*n) 8 v.toNat).read (p + 8*i) 8 = K.mem.read (p + 8*i) 8 :=
        Mem.read_congr fun j g => Mem.write_out _ _ (by omega)
      rw [far, view_at (p := p) (i := i) (by omega)]
      exact o.like i li

/-! ## Rows

A group writes the numbers of one row in any order. `D` has the places in the row that are done. -/

/-- The heap has the doubles `m`, but for the places `b + k` with `k` in `D`, which have `w k`. -/
def Row (h : Heap) (p N : Nat) (m : LineBatch.Mem W64) (b : Nat) (w : Nat → W64) (D : List Nat)
    (K : Heap) : Prop :=
  Out h p N (fun e => cond (D.any fun k => decide (e = (b + k : Nat))) (w (e - b).toNat) (m e)) K

theorem Out.row (o : Out h p N m K) (b : Nat) (w : Nat → W64) : Row h p N m b w [] K := o

theorem Row.put {b : Nat} {w : Nat → W64} {D : List Nat} (o : Row h p N m b w D K)
    (a : h.Array 8 p N true) {x : Nat} (k : Nat) {v : W64} (e : x = p + 8*(b + k)) (lt : b + k < N)
    (s : Like v (w k)) :
    allowed K.wr x 8 = true ∧ Row h p N m b w (k::D) (K.store x 8 v.toNat) := by
  have t := Out.put o a e lt s
  refine ⟨t.1, t.2.congr fun i _ => ?_⟩
  by_cases c : i = b + k
  · subst c
    rw [LineBatch.set_same, List.any_cons, decide_eq_true rfl, Bool.true_or, Bool.cond_true]
    exact congrArg w (by omega)
  · rw [LineBatch.set_other (by omega), List.any_cons, decide_eq_false (by omega), Bool.false_or]

/-- All `W` places of the row are done. -/
theorem Row.out {b W : Nat} {w : Nat → W64} {D : List Nat} (o : Row h p N m b w D K)
    (all : (List.range W).all (D.contains ·) = true) (le : D.all (Nat.blt · W) = true)
    {m' : LineBatch.Mem W64} (new : ∀ k < W, m' (b + k : Nat) = w k)
    (old : ∀ i : Nat, i < b ∨ b + W ≤ i → m' i = m i) : Out h p N m' K := by
  refine Out.congr o fun i _ => ?_
  by_cases c : b ≤ i ∧ i < b + W
  · obtain ⟨k, rfl⟩ : ∃ k, i = b + k := ⟨i - b, by omega⟩
    have mem := List.all_eq_true.1 all k (List.mem_range.2 (by omega))
    rw [List.contains_iff_mem] at mem
    rw [List.any_eq_true.2 ⟨k, mem, decide_eq_true rfl⟩, Bool.cond_true, new k (by omega)]
    exact congrArg w (by omega)
  · rw [old i (by omega), List.any_eq_false.2 fun k m => ?_, Bool.cond_false]
    have := List.all_eq_true.1 le k m
    rw [Nat.blt_eq] at this
    rw [decide_eq_true_eq]
    omega

/-! ## Tests and addresses -/

theorem less_one (x : W64) : x + 18446744073709551615#64 = x - 1#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem less_two (x : W64) : x + 18446744073709551614#64 = x - 2#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem slt_nat {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    BitVec.slt x k = decide (x.toNat < k.toNat) := by
  unfold BitVec.slt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  exact decide_eq_decide.2 Int.ofNat_lt

/-- `cmp x, k` and `b.lt`, for two numbers below `2^63`. -/
theorem arm_ge {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.eq.eval (Bi.eq.eval (Bi.shr.eval (x - k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (x - k))) 63#64)) 0#64 == 0#64) = decide (k.toNat ≤ x.toNat) := by
  have e : (Bi.eq.eval (Bi.shr.eval (x - k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (x - k))) 63#64)) = bit64 (!BitVec.slt x k) := by
    show bit64 ((x - k) >>> 63 == ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63) = _
    rw [sub_over, top64, ← slt_arm x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  by_cases c : x.toNat < k.toNat
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl

/-- `cmp x, k` and `b.ge`, for two numbers below `2^63`. -/
theorem arm_lt {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.eq.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (Bi.sub.eval x k))) 63#64) == 0#64) = decide (x.toNat < k.toNat) := by
  have e : (Bi.eq.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64)) = bit64 (!BitVec.slt x k) := by
    show bit64 ((x - k) >>> 63 == ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63) = _
    rw [sub_over, top64, ← slt_arm x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  cases decide (x.toNat < k.toNat) <;> rfl

/-- `adds x, x, 1` and `b.lo`: the sum is not zero. -/
theorem arm_up {x : W64} : (Bi.eq.eval (Tr.carry.eval x 1#64 0#64) 0#64 == 0#64) =
    decide (x.toInt = -1) := by
  have e : (x.toInt = -1) = (x.toNat = 2^64 - 1) := by
    have := x.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [eq_iff_iff]
    split <;> omega
  have c := carryOut_toNat x 1#64 false
  rw [carry_zero]
  have o : (carryOut x 1#64 false).toNat = if x.toNat = 2^64 - 1 then 1 else 0 := by
    have l := (x + 1#64 + bit64 false).isLt
    have m := x.isLt
    have z : (1#64 : W64).toNat = 1 := rfl
    have w : false.toNat = 0 := rfl
    have b := Bool.toNat_le (carryOut x 1#64 false)
    split <;> omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq, e]
  cases k : carryOut x 1#64 false <;> rw [k] at o
  · split at o
    · cases o
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h ‹_›⟩
  · split at o
    · exact ⟨fun _ => ‹_›, fun _ => by decide⟩
    · cases o

/-- `cmp x, k` and `jge`, for two numbers below `2^63`. -/
theorem x86_lt {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.xor.eval (Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64)) 1#64 == 0#64) =
      decide (x.toNat < k.toNat) := by
  have e : Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64) = bit64 (BitVec.slt x k) := by
    show (x - k) >>> 63 ^^^ ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63 = _
    rw [sub_over, top64, ← slt_x86 x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  cases decide (x.toNat < k.toNat) <;> rfl

/-- `cmp x, k` and `b.le`, for numbers with a sign. -/
theorem arm_gt {x k : W64} : (Bi.eq.eval (Bi.and.eval (Bi.eq.eval (Bi.eq.eval x k) 0#64)
    (Bi.eq.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (Bi.sub.eval x k))) 63#64))) 0#64 == 0#64) = decide (k.toInt < x.toInt) := by
  have e : (Bi.eq.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64)) = bit64 (!BitVec.slt x k) := by
    show bit64 ((x - k) >>> 63 == ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63) = _
    rw [sub_over, top64, ← slt_arm x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e]
  unfold BitVec.slt
  by_cases c : x = k
  · subst c
    rw [decide_eq_false (Int.lt_irrefl _), show Bi.eq.eval x x = 1#64 from by
      show bit64 (x == x) = _; rw [beq_self_eq_true]; rfl]
    rfl
  · have d : x.toInt ≠ k.toInt := fun h => c (BitVec.eq_of_toInt_eq h)
    rw [show Bi.eq.eval x k = 0#64 from by
      show bit64 (x == k) = _; rw [beq_eq_false_iff_ne.2 c]; rfl]
    by_cases l : x.toInt < k.toInt
    · rw [decide_eq_true l, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_true (by omega)]; rfl

/-- `cmp x, k` and `jle`, for numbers with a sign. -/
theorem x86_gt {x k : W64} : (Bi.or.eval (Bi.eq.eval x k) (Bi.xor.eval (Bi.shr.eval
    (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (Bi.sub.eval x k))) 63#64)) == 0#64) = decide (k.toInt < x.toInt) := by
  have e : Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64) = bit64 (BitVec.slt x k) := by
    show (x - k) >>> 63 ^^^ ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63 = _
    rw [sub_over, top64, ← slt_x86 x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e]
  unfold BitVec.slt
  by_cases c : x = k
  · subst c
    rw [decide_eq_false (Int.lt_irrefl _), show Bi.eq.eval x x = 1#64 from by
      show bit64 (x == x) = _; rw [beq_self_eq_true]; rfl]
    rfl
  · have d : x.toInt ≠ k.toInt := fun h => c (BitVec.eq_of_toInt_eq h)
    rw [show Bi.eq.eval x k = 0#64 from by
      show bit64 (x == k) = _; rw [beq_eq_false_iff_ne.2 c]; rfl]
    by_cases l : x.toInt < k.toInt
    · rw [decide_eq_true l, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_true (by omega)]; rfl

/-- `cmp a, b` and a jump if both are equal. -/
theorem jump_eq {a b : W64} : (Bi.eq.eval a b == 0#64) = decide (a.toNat ≠ b.toNat) := by
  show (bit64 (a == b) == 0#64) = _
  by_cases c : a = b
  · subst c; rw [beq_self_eq_true, decide_eq_false (fun h => h rfl)]; rfl
  · have d : a.toNat ≠ b.toNat := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.2 c, decide_eq_true d]; rfl

/-- `subs c, 1` and `b.ne`. -/
theorem arm_done {c : W64} :
    (Bi.eq.eval (Bi.eq.eval c 1#64) 0#64 == 0#64) = decide (c.toNat = 1) := by
  rw [Bool.eq_iff_iff, Limb.arm_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; rfl

theorem arm_two {x : W64} (hx : x.toNat < 2^63) :
    (Bi.eq.eval (Bi.eq.eval (Bi.shr.eval (x + 18446744073709551614#64) 63#64) (Bi.shr.eval
      (Bi.and.eval (Bi.xor.eval x 2#64) (Bi.xor.eval x (x + 18446744073709551614#64))) 63#64)) 0#64
      == 0#64) = decide (2 ≤ x.toNat) := by
  rw [less_two, arm_ge hx (by decide)]; rfl

theorem arm_one {x : W64} (hx : x.toNat < 2^63) :
    (Bi.eq.eval (Bi.eq.eval (Bi.shr.eval (x + 18446744073709551615#64) 63#64) (Bi.shr.eval
      (Bi.and.eval (Bi.xor.eval x 1#64) (Bi.xor.eval x (x + 18446744073709551615#64))) 63#64)) 0#64
      == 0#64) = decide (1 ≤ x.toNat) := by
  rw [less_one, arm_ge hx (by decide)]; rfl

/-- `dec c` and `jne`. -/
theorem x86_done {c : W64} : (Bi.xor.eval (Bi.eq.eval (c + 18446744073709551615#64) 0#64) 1#64
    == 0#64) = decide (c.toNat = 1) := by
  rw [less_one, Bool.eq_iff_iff, Limb.x86_last, decide_eq_true_eq, ← BitVec.toNat_inj]
  show (c - 1#64).toNat = 0 ↔ _
  rw [BitVec.toNat_sub]
  have := c.isLt
  show (2^64 - 1 + c.toNat) % 2^64 = 0 ↔ _
  omega

/-- `test x, x` and `jle`. -/
theorem x86_pos {x : W64} (hx : x.toNat < 2^63) :
    (Bi.or.eval (Bi.eq.eval x 0#64) (Bi.shr.eval x 63#64) == 0#64) = decide (1 ≤ x.toNat) := by
  show (bit64 (x == 0#64) ||| x >>> 63 == 0#64) = _
  have g : ¬ x.toNat < (0#64 : W64).toNat := Nat.not_lt_zero _
  rw [top64, slt_nat hx (by decide), decide_eq_false g]
  by_cases c : x = 0#64
  · subst c; rfl
  · rw [beq_eq_false_iff_ne.2 c, decide_eq_true (Nat.one_le_iff_ne_zero.2 fun e =>
      c (BitVec.eq_of_toNat_eq e))]
    rfl

/-- `cmp x, k` and `jl`, for two numbers below `2^63`. -/
theorem x86_ge {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.xor.eval (Bi.shr.eval (x - k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (x - k))) 63#64) == 0#64) = decide (k.toNat ≤ x.toNat) := by
  have e : Bi.xor.eval (Bi.shr.eval (x - k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
      (Bi.xor.eval x (x - k))) 63#64) = bit64 (BitVec.slt x k) := by
    show (x - k) >>> 63 ^^^ ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63 = _
    rw [sub_over, top64, ← slt_x86 x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  by_cases c : x.toNat < k.toNat
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl

theorem x86_two {x : W64} (hx : x.toNat < 2^63) :
    (Bi.xor.eval (Bi.shr.eval (x + 18446744073709551614#64) 63#64) (Bi.shr.eval
      (Bi.and.eval (Bi.xor.eval x 2#64) (Bi.xor.eval x (x + 18446744073709551614#64))) 63#64)
      == 0#64) = decide (2 ≤ x.toNat) := by
  rw [less_two, x86_ge hx (by decide)]; rfl

/-- `inc n`. -/
theorem up1 {a : W64} (r : a.toNat + 1 < 2^64) : (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : W64).toNat = 1 from rfl]; omega

theorem down {c : W64} (h : c.toNat ≠ 0) : (c - 1#64).toNat = c.toNat - 1 := by
  rw [BitVec.toNat_sub, show (1#64 : W64).toNat = 1 from rfl]; omega

theorem up8 {a : W64} {n : Nat} (h : a.toNat = n) (r : n + 8 < 2^64) : (a + 8#64).toNat = n
  + 8 := by
  rw [BitVec.toNat_add, show (8#64 : W64).toNat = 8 from rfl]; omega

/-- `a + 8*i` from a shift. -/
theorem indexed {a i : W64} {n : Nat} (h : a.toNat = n) (r : n + 8*i.toNat < 2^64) :
    (Bi.add.eval a (Bi.shl.eval i 3#64)).toNat = n + 8*i.toNat := by
  subst h; exact Limb.shl_at r

/-! ## Steps -/

/-- A word that nothing is known about. -/
theorem any_none {X : HCtx} {Q : Post} {K : Heap} {ρ : Defs} {i : Nat} {k : Prog}
    (h : ∀ b, k.wpH X Q K (ρ.set i b)) : (Prog.any i none k).wpH X Q K ρ := fun b _ => h b

/-- A register that holds any NaN if it holds one. -/
theorem any_nan {X : HCtx} {Q : Post} {K : Heap} {ρ : Defs} {i : Nat} {a : Val} {k : Prog}
    (h : ∀ v, Like v (a.eval X.base ρ) → k.wpH X Q K (ρ.set i v)) :
    (Prog.any i (some (.d, a)) k).wpH X Q K ρ := h

/-- All definitions up to the next load, store, test, end or register that holds any NaN. -/
macro "wp_run" : tactic => `(tactic| repeat (first
  | wp_step
  | with_reducible refine any_none fun _ => ?_))

/-- All definitions up to the next load, store, test or end. -/
macro "wp_go" : tactic => `(tactic| repeat (first
  | wp_step
  | with_reducible refine any_none fun _ => ?_
  | with_reducible refine any_nan fun _ _ => ?_))

/-- A pointer and a distance with a sign. -/
theorem along {a d : W64} {k : Int} (e : (a.toNat : Int) + d.toInt = k) (lo : 0 ≤ k)
    (hi : k < 2^64) : ((a + d).toNat : Int) = k := by
  have := BitVec.toInt_eq_toNat_bmod d
  rw [BitVec.toNat_add]
  have c : ((2:Int)^64) = 18446744073709551616 := by decide
  rw [Int.bmod_def] at this
  omega

/-- The same for a distance in doubles. -/
theorem along8 {a d : W64} {k : Int} (e : (a.toNat : Int) + 8*d.toInt = k) (lo : 0 ≤ k)
    (hi : k < 2^64) : ((Bi.add.eval a (Bi.shl.eval d 3#64)).toNat : Int) = k := by
  show ((a + d <<< (3#64 % 64#64 : W64)).toNat : Int) = k
  rw [show (3#64 % 64#64 : W64) = 3#64 from rfl, BitVec.shiftLeft_eq', BitVec.toNat_add,
    BitVec.toNat_shiftLeft, show (3#64 : W64).toNat = 3 from rfl, Nat.shiftLeft_eq]
  have := BitVec.toInt_eq_toNat_bmod d
  have c : ((2:Int)^64) = 18446744073709551616 := by decide
  rw [Int.bmod_def] at this
  omega

/-- A distance with a sign that grows. -/
theorem further {a d : W64} {k : Int} (e : a.toInt + d.toInt = k) (lo : -2^63 ≤ k)
    (hi : k < 2^63) : (a + d).toInt = k := by
  rw [BitVec.toInt_add, e]
  have c : ((2:Int)^63) = 9223372036854775808 := by decide
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The address of row `n` in an array with 16 numbers in each row. -/
theorem rows {a n : W64} (r : a.toNat + 128*n.toNat < 2^64) :
    (Bi.add.eval (Bi.shl.eval n 7#64) a).toNat = a.toNat + 8*(16*n.toNat) := by
  show (n <<< (7#64 % 64#64) + a).toNat = _
  rw [show (7#64 % 64#64 : W64) = 7#64 from rfl, BitVec.shiftLeft_eq']
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, show (7#64 : W64).toNat = 7 from rfl,
    Nat.shiftLeft_eq]
  omega

/-- A pointer and a distance. -/
theorem apart {a c : W64} {n m : Nat} (h : a.toNat = n) (hc : c.toNat = m) (lt : n + m < 2^64) :
    (Bi.add.eval a c).toNat = n + m := by
  show (a + c).toNat = _
  rw [BitVec.toNat_add, h, hc]; exact Nat.mod_eq_of_lt lt

/-- A pointer and a constant distance. -/
theorem shift {a d : W64} {n m : Nat} (h : a.toNat = n) (lt : m < 2^64)
    (e : (n : Int) + d.toInt = m) : (a + d).toNat = m := by
  have := BitVec.toInt_eq_toNat_bmod d
  rw [BitVec.toNat_add, h]
  have c : ((2:Int)^64) = 18446744073709551616 := by decide
  rw [Int.bmod_def] at this
  omega

/-- The address of an access, from the value `h` of the pointer. -/
macro "wp_addr " h:term : tactic => `(tactic| (
  wp_vals
  first
    | with_reducible exact Eq.trans $h (by omega)
    | (with_reducible refine shift $h (by omega) ?_
       simp only [BitVec.reduceToInt]
       omega)))

/-- The same for an address that is written as an integer. -/
macro "wp_near" : tactic => `(tactic| (
  wp_vals
  first
    | (with_reducible refine along ?_ (by omega) (by omega)
       simp only [BitVec.reduceToInt]
       omega)
    | omega))

section
variable {X : HCtx} {Q : Post} {ρ : Defs} {a b : Val} {k : Prog}

/-- A load of the place `i` before or behind `c`, from another array. -/
theorem load_at (o : Out h p N m K) {q M : Nat} {w : Bool} (ar : h.Array 8 q M w)
    (ap : Apart q (8*M) p (8*N)) {j : Nat} (c : Nat) (i : Int)
    (e : ((a.eval X.base ρ).toNat : Int) = c + 8*i)
    (lt : (q : Int) ≤ c + 8*i ∧ (c + 8*i + 8 : Int) ≤ q + 8*M)
    (next : ∀ v, v = view h c i → k.wpH X Q K (ρ.set j v)) :
    (Prog.peek j 8 a k).wpH X Q K ρ := by
  have l := Out.load o ar ap e (by omega) (by omega)
  exact Prog.peek_at _ rfl l.1 fun v hv => next v (hv.trans l.2)

/-- A store to the place `n`. -/
theorem store_at (o : Out h p N m K) (ar : h.Array 8 p N true) (n : Nat) {w : W64}
    (e : (a.eval X.base ρ).toNat = p + 8*n) (lt : n < N) (s : Like (b.eval X.base ρ) w)
    (next : ∀ K', Out h p N (LineBatch.set m n w) K' → k.wpH X Q K' ρ) :
    (Prog.put 8 a b k).wpH X Q K ρ := by
  have t := Out.put o ar rfl lt s
  exact Prog.put_at _ _ e rfl t.1 (next _ t.2)

/-- A load of the place `r*16 + c` of another array. -/
theorem load_row (o : Out h p N m K) {q M : Nat} {w : Bool} (ar : h.Array 8 q M w)
    (ap : Apart q (8*M) p (8*N)) {j : Nat} (r c : Nat)
    (e : (a.eval X.base ρ).toNat = q + 8*(16*r + c)) (lt : 16*r + c < M)
    (next : ∀ v, v = view h q ((r : Int) * 16 + c) → k.wpH X Q K (ρ.set j v)) :
    (Prog.peek j 8 a k).wpH X Q K ρ := by
  have l := Out.load o ar ap (x := q + 8*(16*r + c)) (c := q) (i := (r : Int) * 16 + c) (by omega)
    (by omega) (by omega)
  exact Prog.peek_at _ e l.1 fun v hv => next v (hv.trans l.2)

/-- A store to the place `c` of the row at `n`. -/
theorem store_row {n : Nat} {w : Nat → W64} {D : List Nat} (o : Row h p N m n w D K)
    (ar : h.Array 8 p N true) (c : Nat) (e : (a.eval X.base ρ).toNat = p + 8*(n + c))
    (lt : n + c < N) (s : Like (b.eval X.base ρ) (w c))
    (next : ∀ K', Row h p N m n w (c::D) K' → k.wpH X Q K' ρ) :
    (Prog.put 8 a b k).wpH X Q K ρ := by
  have t := o.put ar c rfl lt s
  exact Prog.put_at _ _ e rfl t.1 (next _ t.2)

end

/-! ## The arithmetic -/

/-- The steps of the filters of SciPy in doubles, as the C code writes them. -/
structure Doubles (A : LineBatch.Steps W64) : Prop where
  first : A.first = fun a w => dmul a w
  even : A.even = fun s a b w => dadd s (dmul (dadd a b) w)
  odd : A.odd = fun s a b w => dadd s (dmul (dsub a b) w)
  plain : A.plain = fun s a w => dadd s (dmul a w)
  zero : A.zero = 0#64
  add : A.add = dadd
  slide : A.slide = fun t b a => dadd t (dsub b a)
  mean : A.mean = fun t n => ddiv t (i64d (BitVec.ofNat 64 n))

/-- Such steps. The other fields do not matter. -/
def steps : LineBatch.Steps W64 where
  first a w := dmul a w
  even s a b w := dadd s (dmul (dadd a b) w)
  odd s a b w := dadd s (dmul (dsub a b) w)
  plain s a w := dadd s (dmul a w)
  zero := 0#64
  add := dadd
  slide t b a := dadd t (dsub b a)
  mean t n := ddiv t (i64d (BitVec.ofNat 64 n))
  scale a _ := a
  pow a _ := a
  next a _ := a
  start a _ _ := a
  pair a _ _ _ _ := a
  step a _ _ := a
  mirrorEnd a _ := a
  mirrorLast a _ _ := a
  wrapEnd a _ := a
  wrapLast a _ _ := a
  reflectEnd a _ _ _ := a
  reflectLast a _ := a
  back a _ _ := a

theorem steps_doubles : Doubles steps := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AsIf.Machine.Lines
