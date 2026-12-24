import AsIf.Machine.ArithTables
import AsIf.Machine.Math64.DivLimb
import AsIf.Machine.Math64.HyperSide
import AsIf.Machine.Math64.TanSide

/-!
The loops of `asif_m64_ln_two_sum` and `asif_m64_exp_limbs`, without an architecture, and the calls
of `ln_two_sum`, `ln_two`, `ln_split` and `exp_limbs` in a heap with several arrays.

Both codes call the same functions in the same order as the C source, so the arrays at the head of a
loop are what the loop of the source makes in the same number of steps. The code has no function
`div_size`: it calls `div_limb`, which does the same for a divisor below 2^64.
-/

namespace AsIf.Machine

open AsIf.Math64 AsIf.Machine.Sym

/-- Two loops with the same steps, for states with `P`. -/
theorem loop_congr {σ : Type} {F G : Nat → σ → σ} {P : σ → Prop} {n : Nat} {s : σ} (h0 : P s)
    (h : ∀ k, k < n → ∀ s, P s → F k s = G k s ∧ P (G k s)) :
    ∀ m, m ≤ n → loop F m s = loop G m s ∧ P (loop G m s)
  | 0, _ => ⟨rfl, h0⟩
  | m+1, le => by
    obtain ⟨e, p⟩ := loop_congr h0 h m (Nat.le_of_succ_le le)
    show F m (loop F m s) = G m (loop G m s) ∧ P (G m (loop G m s))
    rw [e]
    exact h m le _ p

/-- The length of an array after some calls, where `e` has the lengths of the arrays before them. -/
macro "own_len " e:ident : tactic => `(tactic| (simp only [Defined.copy_length,
  Defined.whole_length, Defined.shr_length, Defined.mul_limb_length, Defined.div_limb_length,
  Defined.add_length, Defined.sub_length, Defined.part_length, Defined.mul_length,
  Defined.ln_two_length, Blocks.limbs_len, $e:ident] <;> rfl))

/-- A call of a function that returns a carry, which the code does not use. -/
macro "carry_call " e:ident v:ident " := " t:term : tactic => `(tactic| (
  refine Prog.call1 (S := ?S) $e rfl ?args ?ha ?ht ?hk
  case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
  case ht => exact $t
  clear $v
  intro u K' p
  have $v := p.2
  clear p
  blocks_list $v
  repeat wp_step))

namespace LnTwoSum

variable {l : List W64} {n k : Nat}

/-- One term of the series: the array of the term and the sum. -/
def step (n k : Nat) (s : List W64 × List W64) : List W64 × List W64 :=
  let t := (asif_m64_div_limb (asif_m64_whole s.1 1#64 n) n
    (BitVec.ofNat 64 (2*(21*n - 1 - k) + 1))).2
  (t, (asif_m64_add (asif_m64_div_limb s.2 n 9#64).2 t n).2)

/-- The two arrays after `k` terms. -/
def sums (l : List W64) (n k : Nat) : List W64 × List W64 :=
  loop (step n) k (limbs n, asif_m64_whole l 0#64 n)

theorem sums_all (e : l.length = n) (hn : n < 2^57) : ∀ m, m ≤ 21*n →
    loop (fun k (t, p) =>
      let t := asif_m64_whole t 1#64 n
      let t := divSize t n (2 * (21 * n - 1 - k) + 1)
      let p := (asif_m64_div_limb p n 9#64).2
      (t, (asif_m64_add p t n).2)) m (limbs n, asif_m64_whole l 0#64 n) = sums l n m ∧
      (sums l n m).1.length = n ∧ (sums l n m).2.length = n := by
  refine loop_congr (P := fun s : List W64 × List W64 => s.1.length = n ∧ s.2.length = n)
    ⟨Blocks.limbs_len, by rw [Defined.whole_length, e]⟩ ?_
  rintro k lt ⟨t, p⟩ ⟨lt', lp⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [step]
    rw [divSize_eq_div_limb (by omega) (by omega)
      (Nat.le_of_eq (by rw [Defined.whole_length, lt']))]
  · simp only [step, Defined.div_limb_length, Defined.whole_length]; exact lt'
  · simp only [step, Defined.add_length, Defined.div_limb_length]; exact lp

/-- The result of the function, from the sum of all terms. -/
theorem sum_eq (e : l.length = n) (hn : n < 2^57) : asif_m64_ln_two_sum l n =
    (asif_m64_div_limb (asif_m64_mul_limb (sums l n (21*n)).2 n 2#64).2 n 3#64).2 := by
  rw [← (sums_all e hn _ (Nat.le_refl _)).1]
  rfl

/-- The heap after `k` terms: the array of the caller at `p`, and the own one at `t`. -/
def Heaps (h : Heap) (p n : W64) (k : Nat) (t : W64) (K : Heap) : Prop :=
  t ≠ 0#64 ∧ Blocks h [⟨p.toNat, (sums (h.words 8 p.toNat n.toNat) n.toNat k).2, false⟩,
    ⟨t.toNat, (sums (h.words 8 p.toNat n.toNat) n.toNat k).1, true⟩] K

/-- What holds at the loop: `c` terms are left, and `d` is the next divisor. -/
def Going (h : Heap) (p n t c d : W64) (K : Heap) : Prop :=
  ∃ k, k < 21*n.toNat ∧ c.toNat = 21*n.toNat - k ∧
    d = BitVec.ofNat 64 (2*(21*n.toNat - 1 - k) + 1) ∧ Heaps h p n k t K

variable {h K K' : Heap} {p t c d m : W64}

/-- The first term, for the numbers `c` and `d` as a code computes them. -/
theorem Going.first (hn : HyperSize m) (w : Heaps h p m 0 t K) (hc : c = m * 21#64)
    (hd : d = m * 42#64 - 1#64) : Going h p m t c d K := by
  obtain ⟨n0, n1⟩ := hn
  subst hc hd
  refine ⟨0, by omega, ?_, ?_, w⟩
  · rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega

/-- After a term there is another one, or this was the last. -/
theorem next {k : Nat} (hn : HyperSize m) (lt : k < 21*m.toNat) (hc : c.toNat = 21*m.toNat - k) :
    (c - 1#64 = 0#64 → k + 1 = 21*m.toNat) ∧ (c - 1#64 ≠ 0#64 →
      Heaps h p m (k+1) t K → Going h p m t (c - 1#64)
        (BitVec.ofNat 64 (2*(21*m.toNat - 1 - k) + 1) - 2#64) K) := by
  obtain ⟨n0, n1⟩ := hn
  have e : (c - 1#64).toNat = 21*m.toNat - k - 1 := by
    rw [BitVec.toNat_sub, hc, show (1#64).toNat = 1 from rfl]; omega
  refine ⟨fun z => ?_, fun z w => ⟨k+1, ?_, ?_, ?_, w⟩⟩
  · rw [z] at e
    have : (0#64 : W64).toNat = 0 := rfl
    omega
  · have : (c - 1#64).toNat ≠ 0 := fun g => z (BitVec.eq_of_toNat_eq g)
    omega
  · rw [e]; omega
  · have : (c - 1#64).toNat ≠ 0 := fun g => z (BitVec.eq_of_toNat_eq g)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- What the code finds at the loop: two arrays `a` and `b` of `n` limbs, and `k` terms are done. -/
theorem Going.found (g : Going h p m t c d K) (hn : HyperSize m) : ∃ k a b, k < 21*m.toNat ∧
    c.toNat = 21*m.toNat - k ∧ d = BitVec.ofNat 64 (2*(21*m.toNat - 1 - k) + 1) ∧ d ≠ 0#64 ∧
    t ≠ 0#64 ∧ (a.length = m.toNat ∧ b.length = m.toNat) ∧
    sums (h.words 8 p.toNat m.toNat) m.toNat k = (a, b) ∧
    Blocks h [⟨p.toNat, b, false⟩, ⟨t.toNat, a, true⟩] K := by
  obtain ⟨k, lt, hc, rfl, t0, v⟩ := g
  have ⟨_, la, lb⟩ := sums_all (l := h.words 8 p.toNat m.toNat) (Heap.words_length ..) hn.2 k
    (Nat.le_of_lt lt)
  refine ⟨k, _, _, lt, hc, rfl, fun z => ?_, t0, ⟨la, lb⟩, rfl, v⟩
  have := congrArg BitVec.toNat z
  have := hn.2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at *
  omega

/-- The arrays after the next term. -/
theorem Heaps.succ {k : Nat} {a b : List W64}
    (e : sums (h.words 8 p.toNat m.toNat) m.toNat k = (a, b)) (t0 : t ≠ 0#64)
    (v : Blocks h [⟨p.toNat, (step m.toNat k (a, b)).2, false⟩,
      ⟨t.toNat, (step m.toNat k (a, b)).1, true⟩] K) : Heaps h p m (k+1) t K := by
  rw [← e] at v
  exact ⟨t0, v⟩

/-- The heap at the end. -/
theorem Heaps.done {k : Nat} {b : List W64} (hn : HyperSize m) (e : k + 1 = 21*m.toNat)
    (w : (sums (h.words 8 p.toNat m.toNat) m.toNat (k+1)).2 = b)
    (v : Blocks h [⟨p.toNat, (asif_m64_div_limb (asif_m64_mul_limb b m.toNat 2#64).2
      m.toNat 3#64).2, false⟩] K) :
    K = h.fill 8 p.toNat (asif_m64_ln_two_sum (h.words 8 p.toNat m.toNat) m.toNat) := by
  rw [sum_eq (Heap.words_length ..) hn.2, ← e, w]
  exact v.back

/-- `2^64 - 2` in a sum. -/
theorem pred_two (x : W64) : x + 18446744073709551614#64 = x - 2#64 := by
  rw [BitVec.sub_eq_add_neg, show -(2#64) = (18446744073709551614#64 : W64) from by decide]

/-- The measure of the loop. -/
theorem less (z : c ≠ 0#64) : (c - 1#64).toNat < c.toNat := by
  have : c.toNat ≠ 0 := fun g => z (BitVec.eq_of_toNat_eq g)
  rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]
  omega

end LnTwoSum

/-! ### Calls of the four functions -/

section Calls

open Defined

variable {h K : Heap} {bs : List Block} {l m : List W64} {o : Bool} {r a n minus : W64}

theorem LnTwoSum.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (n0 : 0 < n.toNat) (n1 : n.toNat < 2^57) : LnTwoSum.pre [r, n] K ∧
      ∀ K', LnTwoSum.post [r, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_ln_two_sum l n.toNat, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, n0, n1⟩, fun K' k => ?_⟩
  have k := k.2
  rw [x] at k
  exact v.wrote i g (ln_two_sum_length ..) k

theorem LnTwo.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (n0 : 0 < n.toNat) (n1 : n.toNat < 2^57) : LnTwo.pre [r, n] K ∧
      ∀ K', LnTwo.post [r, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_ln_two l n.toNat, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, n0, n1⟩, fun K' k => ?_⟩
  have k := k.2
  rw [x] at k
  exact v.wrote i g (ln_two_length ..) k

theorem LnSplit.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (n0 : 0 < n.toNat) (n1 : n.toNat < 2^57) : LnSplit.pre [r, n] K ∧
      ∀ u K', LnSplit.post [r, n] K [u] K' → u = up (asif_m64_ln_split l n.toNat).1 ∧
        Blocks h (bs.set i ⟨r.toNat, (asif_m64_ln_split l n.toNat).2, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, n0, n1⟩, fun u K' k => ?_⟩
  unfold LnSplit.post at k
  dsimp only at k
  rw [x] at k
  exact ⟨(List.cons.inj k.1).1, v.wrote i g (ln_split_length ..) k.2⟩

theorem ExpLimbs.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (t : Source K bs i a.toNat n.toNat m) (n0 : 0 < n.toNat)
    (n1 : n.toNat < 2^57) : ExpLimbs.pre [r, a, minus, n] K ∧
      ∀ K', ExpLimbs.post [r, a, minus, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_exp_limbs l m (lo minus) n.toNat, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, t.array, t.apart g e, n0, n1⟩, fun K' k => ?_⟩
  have k := k.2
  rw [x, t.words] at k
  exact v.wrote i g (exp_limbs_length ..) k

end Calls

/-! ### `ln 2` from the table

The code of `part` runs as a piece of `ln_two`, since its array is a table of the program and not a
part of the heap. For at most 8 limbs its loop ends after at most 8 steps. -/

namespace LnTwo

variable {h K : Heap} {l : List W64} {n p : W64} {k : Nat} {R : Chunk} {off : Nat}

/-- The array after `k` limbs of the table. -/
def filled (l : List W64) (n k : Nat) : List W64 :=
  loop (fun i r => setNth r i (nth ASIF_M64_LN2 (8 - n + i))) k l

theorem filled_length : (filled l n.toNat k).length = l.length := by
  unfold filled
  induction k with
  | zero => rfl
  | succ k e => exact List.length_set.trans e

/-- The distance of the first limb from the start of the table. -/
def first (n : W64) : W64 := Bi.shl.eval (Bi.sub.eval 8#64 n) 3#64

/-- Limb `k` in the table. -/
theorem entry (T : Flat R off 8 ASIF_M64_LN2) (small : off < 2^32) (le : n.toNat ≤ 8)
    (lt : k < n.toNat) : (R.off ≤ (BitVec.ofNat 64 (off + 8*k) + first n).toNat ∧
      (BitVec.ofNat 64 (off + 8*k) + first n).toNat + 8 ≤ R.off + R.size) ∧
    R.get 8 (BitVec.ofNat 64 (off + 8*k) + first n) = nth ASIF_M64_LN2 (8 - n.toNat + k) := by
  have e : (BitVec.ofNat 64 (off + 8*k) + first n).toNat = off + 8*(8 - n.toNat + k) := by
    have f : first n = (8#64 - n) <<< (3 % 64) := rfl
    rw [f]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
    omega
  have ⟨g, i⟩ := T.word (i := 8 - n.toNat + k) (by omega) e
  exact ⟨i, g⟩

/-- The address where limb `k` goes. -/
theorem place (a : p.toNat + 8*n.toNat ≤ 2^64) (lt : k < n.toNat) :
    (p + BitVec.ofNat 64 (8*k)).toNat = p.toNat + 8*k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The heap after the last limb. -/
theorem done (le : n.toNat ≤ 8) (e : n.toNat = k)
    (v : Blocks h [⟨p.toNat, filled (h.words 8 p.toNat n.toNat) n.toNat k, false⟩] K) :
    K = h.fill 8 p.toNat (asif_m64_ln_two (h.words 8 p.toNat n.toNat) n.toNat) := by
  rw [← e] at v
  unfold asif_m64_ln_two
  rw [Nat.ble_eq_true_of_le le]
  exact v.back

/-- `cmp n, k + 1` on x86-64. -/
theorem x86_more (lt : k < n.toNat)
    (z : (Bi.xor.eval (Bi.eq.eval n (BitVec.ofNat 64 (k+1))) 1#64 == 0#64) = false) :
    k + 1 < n.toNat := by
  refine Nat.lt_of_le_of_ne lt fun e => Limb.x86_more.1 z ?_
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem x86_last (z : (Bi.xor.eval (Bi.eq.eval n (BitVec.ofNat 64 (k+1))) 1#64 == 0#64) = true)
    (small : k < 8) : n.toNat = k + 1 := by
  rw [Limb.x86_last.1 z, BitVec.toNat_ofNat]
  omega

/-- `subs m, 1` on AArch64, where `m = n - k` is left. -/
theorem arm_iff {c : W64} (hc : c = 0#64 - BitVec.ofNat 64 k) (small : k < 8) :
    (Bi.eq.eval (Bi.eq.eval (n + c) 1#64) 0#64 == 0#64) = true ↔ n.toNat = k + 1 := by
  rw [Limb.arm_eq, hc, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem arm_more {c : W64} (hc : c = 0#64 - BitVec.ofNat 64 k) (small : k < 8)
    (lt : k < n.toNat) (z : (Bi.eq.eval (Bi.eq.eval (n + c) 1#64) 0#64 == 0#64) = false) :
    k + 1 < n.toNat := by
  refine Nat.lt_of_le_of_ne lt fun e => ?_
  rw [(arm_iff hc small).2 e.symm] at z
  cases z

theorem arm_last {c : W64} (hc : c = 0#64 - BitVec.ofNat 64 k) (small : k < 8)
    (z : (Bi.eq.eval (Bi.eq.eval (n + c) 1#64) 0#64 == 0#64) = true) : n.toNat = k + 1 :=
  (arm_iff hc small).1 z

theorem arm_more0 (lt : 0 < n.toNat)
    (z : (Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = false) : 0 + 1 < n.toNat :=
  Nat.lt_of_le_of_ne lt fun e => Limb.arm_ne.1 z (BitVec.eq_of_toNat_eq e.symm)

theorem arm_last0 (z : (Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = true) :
    n.toNat = 0 + 1 := by
  rw [Limb.arm_eq.1 z]
  rfl

/-- `cmp n, 8` and `ja`. -/
theorem x86_le : (Bi.xor.eval (Bi.or.eval (Bi.ult.eval n 8#64) (Bi.eq.eval n 8#64)) 1#64 == 0#64) =
    true ↔ n.toNat ≤ 8 := by
  have e : (n == 8#64) = decide (n.toNat = 8) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    rfl
  show (((cond (BitVec.ult n 8#64) 1#64 0#64 : W64) ||| cond (n == 8#64) 1#64 0#64) ^^^ 1#64 ==
    0#64) = true ↔ _
  rw [e, BitVec.ult, show (8#64 : W64).toNat = 8 from rfl]
  by_cases a : n.toNat < 8 <;> by_cases b : n.toNat = 8 <;> simp only [a, b, decide_true,
    decide_false, Bool.cond_true, Bool.cond_false] <;> simp <;> omega

/-- `cmp n, 8` and `b.hi`. -/
theorem arm_le : (Bi.and.eval (Bi.xor.eval (Bi.ult.eval n 8#64) 1#64)
    (Bi.eq.eval (Bi.eq.eval n 8#64) 0#64) == 0#64) = true ↔ n.toNat ≤ 8 := by
  have e : (n == 8#64) = decide (n.toNat = 8) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    rfl
  show ((((cond (BitVec.ult n 8#64) 1#64 0#64 : W64) ^^^ 1#64) &&&
    cond ((cond (n == 8#64) 1#64 0#64 : W64) == 0#64) 1#64 0#64) == 0#64) = true ↔ _
  rw [e, BitVec.ult, show (8#64 : W64).toNat = 8 from rfl]
  by_cases a : n.toNat < 8 <;> by_cases b : n.toNat = 8 <;> simp only [a, b, decide_true,
    decide_false, Bool.cond_true, Bool.cond_false] <;> simp <;> omega

/-- Limb `k` goes from the table `t` to the array of the caller, at `p` in the heap `h`. The array
is in `v`, `rom` says where the constants are, `room` that the array has a place, `le` that there
are at most 8 limbs and `lt` that `k` is one of them. -/
macro "ln_limb " k:num t:ident h:ident p:ident n:ident v:ident rom:ident room:ident le:ident
    lt:ident : tactic => `(tactic| (
  have t := LnTwo.entry (k := $k) $t (by decide) $le $lt
  refine Prog.rom_atH $rom (LnTwo.first $n) _ ?_ t.1 t.2 ?_
  · wp_vals
    exact rfl
  clear t
  repeat wp_step
  have s := Blocks.store $v 0 rfl (j := $k)
    (by rw [LnTwo.filled_length, Heap.words_length]; exact $lt)
    (nth ASIF_M64_LN2 (8 - BitVec.toNat $n + $k))
  refine Prog.put_at (BitVec.toNat $p + 8*$k) _ ?_ rfl s.1 ?_
  · wp_vals
    first
      | exact LnTwo.place (k := $k) $room $lt
      | exact rfl
  replace $v : Blocks $h [⟨BitVec.toNat $p, LnTwo.filled (Heap.words 8 $h (BitVec.toNat $p)
    (BitVec.toNat $n)) (BitVec.toNat $n) ($k+1), false⟩] _ := s.2
  clear s
  repeat wp_step))

/-- More than 8 limbs come from the series. -/
theorem long (gt : 8 < n.toNat) :
    asif_m64_ln_two l n.toNat = asif_m64_ln_two_sum l n.toNat := by
  unfold asif_m64_ln_two
  rw [show Nat.ble n.toNat 8 = false from by
    rw [← Bool.not_eq_true, Nat.ble_eq]
    omega]
  rfl

end LnTwo

/-! ### The multiple of `ln 2` -/

namespace LnSplit

variable {h K : Heap} {l : List W64} {r n : W64}

/-- Bits 12 to 23 of a limb. -/
def bits (x : W64) : W64 := (x >>> 12) &&& 0xfff#64

theorem bits_lt (x : W64) : (bits x).toNat < 4096 := by
  unfold bits
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem up_bits (x : W64) : up (BitVec.setWidth 32 (bits x)) = bits x := by
  have := bits_lt x
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.setWidth 32 (bits x)).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem bits_toNat (x : W64) : (bits x).toNat = x.toNat / 4096 % 4096 := by
  unfold bits
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 12

/-- The bits as the AArch64 code computes them, with `ubfx`. -/
theorem arm_bits (x : W64) : (Un.zext 12).eval (Bi.shr.eval x 12#64) = bits x := by
  apply BitVec.eq_of_toNat_eq
  rw [bits_toNat]
  show (((x >>> (12 % 64)).setWidth 12).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show 2^(12 % 64) = 4096 from rfl]
  omega

/-- The bits as the x86-64 code computes them, from the low four bytes of the limb. -/
theorem x86_bits (x : W64) :
    Bi.and.eval (Bi.shr.eval (BitVec.ofNat 64 (x.toNat % 2^32)) 12#64) 4095#64 = bits x := by
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ y : W64, Bi.and.eval (Bi.shr.eval y 12#64) 4095#64 = bits y from fun _ => rfl,
    bits_toNat, bits_toNat, BitVec.toNat_ofNat]
  omega

/-- The low four bytes of a word in memory. -/
theorem read_low (m : Mem) (p : Nat) : m.read p 4 = m.read p 8 % 2^32 := by
  have lt := Mem.read_lt m p 4
  have e := Mem.read_add m p 4 4
  rw [show 4 + 4 = 8 from rfl] at e
  rw [e]
  omega

theorem word_eq {m : Mem} {p : Nat} {x : W64} (e : BitVec.ofNat 64 (m.read p 8) = x) :
    m.read p 8 = x.toNat := by
  rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mem.read_lt_word m p (Nat.le_refl 8))]

/-- The address of the last limb, as both codes compute it. -/
theorem last_at {p : W64} (a : p.toNat + 8*n.toNat ≤ 2^64) (n0 : 0 < n.toNat) :
    (Bi.add.eval p (Bi.shl.eval n 3#64) + 18446744073709551608#64).toNat =
      p.toNat + 8*(n.toNat - 1) := by
  have := p.isLt
  have e : Bi.add.eval p (Bi.shl.eval n 3#64) = p + n <<< (3 % 64) := rfl
  rw [DivLimb.back, e]
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  omega

/-- The steps of the function, with the arrays of the calls. -/
theorem split_eq (l : List W64) (n : Nat) : asif_m64_ln_split l n =
    let w := (asif_m64_mul_limb (asif_m64_copy (limbs n) l n) n 0x1715#64).2
    let q := bits (nth w (n - 1))
    (BitVec.setWidth 32 q, (asif_m64_sub l (asif_m64_mul_limb (asif_m64_ln_two w n) n q).2 n).2) :=
  rfl

end LnSplit

/-! ### The exponential function -/

namespace ExpLimbs

abbrev Three := List W64 × List W64 × List W64

variable {a r w x : List W64} {minus : W} {n : Nat}

/-- One step of the series, for the term, the product of `2 n` limbs and the sum. -/
def term (x : List W64) (minus : W) (n k : Nat) (s : Three) : Three :=
  let v := asif_m64_mul s.2.1 s.2.2 x n
  let t := (asif_m64_div_limb (asif_m64_part s.1 v (n - 1) n) n (BitVec.ofNat 64 (6*n - k))).2
  let w := asif_m64_whole s.2.2 1#64 n
  (t, v, cond (minus != 0#32) (asif_m64_sub w t n).2 (asif_m64_add w t n).2)

/-- One square, for the same arrays. -/
def square (n : Nat) (s : Three) : Three :=
  let t := asif_m64_copy s.1 s.2.2 n
  let v := asif_m64_mul s.2.1 t t n
  (t, v, asif_m64_part s.2.2 v (n - 1) n)

/-- The argument divided by 256. -/
def small (r : List W64) (n : Nat) : List W64 := asif_m64_shr (asif_m64_copy (limbs n) r n) n 8#32

/-- The arrays after `k` steps of the series. -/
def series (w r : List W64) (minus : W) (n k : Nat) : Three :=
  loop (term (small r n) minus n) k (limbs n, limbs (2*n), asif_m64_whole w 1#64 n)

/-- The arrays after `k` squares. -/
def powers (w r : List W64) (minus : W) (n k : Nat) : Three :=
  loop (fun _ => square n) k (series w r minus n (6*n))

/-- The lengths of the three arrays. -/
def Long (n : Nat) (s : Three) : Prop := s.1.length = n ∧ s.2.1.length = 2*n ∧ s.2.2.length = n

theorem small_length : (small r n).length = n := by
  unfold small
  rw [Defined.shr_length, Defined.copy_length, Blocks.limbs_len]

theorem term_long {k : Nat} {s : Three} (l : Long n s) : Long n (term x minus n k s) := by
  obtain ⟨lt, lv, lw⟩ := l
  refine ⟨?_, ?_, ?_⟩
  · simp only [term, Defined.div_limb_length, Defined.part_length]; exact lt
  · simp only [term, Defined.mul_length]; exact lv
  · unfold term
    dsimp only
    cases minus != 0#32
    · simp only [Bool.cond_false, Defined.add_length, Defined.whole_length]; exact lw
    · simp only [Bool.cond_true, Defined.sub_length, Defined.whole_length]; exact lw

theorem square_long {s : Three} (l : Long n s) : Long n (square n s) := by
  obtain ⟨lt, lv, lw⟩ := l
  refine ⟨?_, ?_, ?_⟩
  · simp only [square, Defined.copy_length]; exact lt
  · simp only [square, Defined.mul_length]; exact lv
  · simp only [square, Defined.part_length]; exact lw

/-- The loop of the source does the steps of `series`. -/
theorem series_all (e : w.length = n) (hn : n < 2^57) : ∀ m, m ≤ 6*n →
    loop (fun k (t, v, w) =>
      let i : Nat := k
      let (t, v) := asif_m64_fixed_mul t v w (small r n) n
      let t := divSize t n (6*n - i)
      let w := asif_m64_whole w 1#64 n
      let w := cond (minus != 0#32)
        (let (_, w) := asif_m64_sub w t n
        w)
        (let (_, w) := asif_m64_add w t n
        w)
      (t, v, w)) m (limbs n, limbs (2*n), asif_m64_whole w 1#64 n) = series w r minus n m ∧
      Long n (series w r minus n m) := by
  refine loop_congr (P := Long n)
    ⟨Blocks.limbs_len, Blocks.limbs_len, by rw [Defined.whole_length, e]⟩ ?_
  rintro k lt ⟨t, v, w⟩ l
  refine ⟨?_, term_long l⟩
  dsimp only [asif_m64_fixed_mul, term]
  rw [divSize_eq_div_limb (by omega) (by omega)
    (Nat.le_of_eq (by rw [Defined.part_length]; exact l.1.symm))]

theorem powers_long (e : w.length = n) (hn : n < 2^57) : ∀ k, Long n (powers w r minus n k)
  | 0 => (series_all e hn _ (Nat.le_refl _)).2
  | k+1 => square_long (powers_long e hn k)

/-- The loop of the source has its arrays in another order. -/
theorem powers_swap (s : Three) : ∀ k, loop (fun _ (t, w, v) =>
      let t := asif_m64_copy t w n
      let (w, v) := asif_m64_fixed_mul w v t t n
      (t, w, v)) k (s.1, s.2.2, s.2.1) =
    ((loop (fun _ => square n) k s).1, (loop (fun _ => square n) k s).2.2,
      (loop (fun _ => square n) k s).2.1)
  | 0 => rfl
  | k+1 => by
    show (fun (t, w, v) =>
      let t := asif_m64_copy t w n
      let (w, v) := asif_m64_fixed_mul w v t t n
      (t, w, v)) (loop _ k _) = _
    rw [powers_swap s k]
    rfl

theorem exp_eq (e : w.length = n) (hn : n < 2^57) :
    asif_m64_exp_limbs w r minus n = (powers w r minus n 8).2.2 := by
  have h := (series_all (r := r) (minus := minus) e hn _ (Nat.le_refl _)).1
  unfold powers
  rw [← h]
  exact congrArg (·.2.1) (powers_swap (n := n) _ 8)

/-- The arrays of the function in the heap: the caller's at `w`, and the own ones at `x`, `t` and
`v`. -/
def Heaps (h : Heap) (w r n x t v : W64) (s : Three) (K : Heap) : Prop :=
  (x ≠ 0#64 ∧ t ≠ 0#64 ∧ v ≠ 0#64) ∧ Blocks h [⟨w.toNat, s.2.2, false⟩,
    ⟨x.toNat, small (h.words 8 r.toNat n.toNat) n.toNat, true⟩, ⟨t.toNat, s.1, true⟩,
    ⟨v.toNat, s.2.1, true⟩] K

/-- What holds at the first loop: `c` steps are left. -/
def Adding (h : Heap) (w r minus n x t v c : W64) (K : Heap) : Prop :=
  ∃ k, k < 6*n.toNat ∧ c = BitVec.ofNat 64 (6*n.toNat - k) ∧ Heaps h w r n x t v
    (series (h.words 8 w.toNat n.toNat) (h.words 8 r.toNat n.toNat) (lo minus) n.toNat k) K

/-- What holds at the second loop: `c` squares are left. -/
def Squaring (h : Heap) (w r minus n x t v c : W64) (K : Heap) : Prop :=
  ∃ k, k < 8 ∧ c = BitVec.ofNat 64 (8 - k) ∧ Heaps h w r n x t v
    (powers (h.words 8 w.toNat n.toNat) (h.words 8 r.toNat n.toNat) (lo minus) n.toNat k) K

variable {h K : Heap} {p q m n' x' t' v' c : W64}

/-- What the code finds at the first loop. -/
theorem Adding.found (g : Adding h p q m n' x' t' v' c K) (hn : HyperSize n') :
    ∃ k a b d, k < 6*n'.toNat ∧ c = BitVec.ofNat 64 (6*n'.toNat - k) ∧ c ≠ 0#64 ∧
      (x' ≠ 0#64 ∧ t' ≠ 0#64 ∧ v' ≠ 0#64) ∧ (a.length = n'.toNat ∧ b.length = 2*n'.toNat ∧
        d.length = n'.toNat ∧ (small (h.words 8 q.toNat n'.toNat) n'.toNat).length = n'.toNat) ∧
      series (h.words 8 p.toNat n'.toNat) (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat k =
        (a, b, d) ∧
      Blocks h [⟨p.toNat, d, false⟩, ⟨x'.toNat, small (h.words 8 q.toNat n'.toNat) n'.toNat, true⟩,
        ⟨t'.toNat, a, true⟩, ⟨v'.toNat, b, true⟩] K := by
  obtain ⟨k, lt, rfl, ne, v⟩ := g
  have ⟨_, la, lb, ld⟩ := series_all (w := h.words 8 p.toNat n'.toNat)
    (r := h.words 8 q.toNat n'.toNat) (minus := lo m) (Heap.words_length ..) hn.2 k
    (Nat.le_of_lt lt)
  refine ⟨k, _, _, _, lt, rfl, fun z => ?_, ne, ⟨la, lb, ld, small_length⟩, rfl, v⟩
  have := congrArg BitVec.toNat z
  have := hn.2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at *
  omega

/-- What the code finds at the second loop. -/
theorem Squaring.found (g : Squaring h p q m n' x' t' v' c K) (hn : HyperSize n') :
    ∃ k a b d, k < 8 ∧ c = BitVec.ofNat 64 (8 - k) ∧
      (x' ≠ 0#64 ∧ t' ≠ 0#64 ∧ v' ≠ 0#64) ∧ (a.length = n'.toNat ∧ b.length = 2*n'.toNat ∧
        d.length = n'.toNat ∧ (small (h.words 8 q.toNat n'.toNat) n'.toNat).length = n'.toNat) ∧
      powers (h.words 8 p.toNat n'.toNat) (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat k =
        (a, b, d) ∧
      Blocks h [⟨p.toNat, d, false⟩, ⟨x'.toNat, small (h.words 8 q.toNat n'.toNat) n'.toNat, true⟩,
        ⟨t'.toNat, a, true⟩, ⟨v'.toNat, b, true⟩] K := by
  obtain ⟨k, lt, rfl, ne, v⟩ := g
  have ⟨la, lb, ld⟩ := powers_long (w := h.words 8 p.toNat n'.toNat)
    (r := h.words 8 q.toNat n'.toNat) (minus := lo m) (Heap.words_length ..) hn.2 k
  exact ⟨k, _, _, _, lt, rfl, ne, ⟨la, lb, ld, small_length⟩, rfl, v⟩

/-- A counter `N - k` goes down by one: it is 0 after the last step. -/
theorem count {N k : Nat} (lt : k < N) (hN : N < 2^64) :
    (BitVec.ofNat 64 (N - k) - 1#64 = 0#64 ↔ k + 1 = N) ∧
      BitVec.ofNat 64 (N - k) - 1#64 = BitVec.ofNat 64 (N - (k+1)) ∧
      (BitVec.ofNat 64 (N - (k+1))).toNat < (BitVec.ofNat 64 (N - k)).toNat := by
  have e : BitVec.ofNat 64 (N - k) - 1#64 = BitVec.ofNat 64 (N - (k+1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, e, ?_⟩
  · rw [e, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The index of the first limb that `part` takes, as both codes compute it. -/
theorem low (n0 : 0 < n'.toNat) : (n' + 18446744073709551615#64).toNat = n'.toNat - 1 := by
  rw [DivLimb.pred, BitVec.toNat_sub_of_le (show 1 ≤ n'.toNat from n0)]
  rfl

/-- An array that the function only reads, which does not meet the one that it writes. -/
theorem kept {bs : List Block} {q p k : Nat} {l : List W64} (v : Blocks h (⟨p, l, false⟩ :: bs) K)
    (own : bs.all (·.own) = true) (a : h.Array 8 q k false) (k0 : 0 < k)
    (o : Apart p (8*l.length) q (8*k)) {i : Nat} :
    Source K (⟨p, l, false⟩ :: bs) i q k (h.words 8 q k) :=
  v.kept a k0 fun b m w => by
    cases m with
    | head => exact o
    | tail _ m => rw [List.all_eq_true.1 own b m] at w; cases w

/-- The arrays before the first step. -/
theorem Adding.start (hn : HyperSize n') (ne : x' ≠ 0#64 ∧ t' ≠ 0#64 ∧ v' ≠ 0#64)
    (hc : c.toNat = 6*n'.toNat)
    (v : Blocks h [⟨p.toNat, asif_m64_whole (h.words 8 p.toNat n'.toNat) 1#64 n'.toNat, false⟩,
      ⟨x'.toNat, small (h.words 8 q.toNat n'.toNat) n'.toNat, true⟩,
      ⟨t'.toNat, limbs n'.toNat, true⟩, ⟨v'.toNat, limbs (2*n'.toNat), true⟩] K) :
    Adding h p q m n' x' t' v' c K := by
  have := hn.1
  refine ⟨0, by omega, ?_, ne, v⟩
  rw [Nat.sub_zero, ← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section Steps

variable {k : Nat} {a' b' d' : List W64} {u : Three}

theorem series_succ (s : series w r minus n k = u)
    (e : term (small r n) minus n k u = (a', b', d')) :
    series w r minus n (k+1) = (a', b', d') := by
  rw [← e, ← s]
  rfl

theorem powers_succ (s : powers w r minus n k = u) (e : square n u = (a', b', d')) :
    powers w r minus n (k+1) = (a', b', d') := by
  rw [← e, ← s]
  rfl

theorem term_add (z : minus = 0#32) : term x minus n k u =
    ((asif_m64_div_limb (asif_m64_part u.1 (asif_m64_mul u.2.1 u.2.2 x n) (n - 1) n) n
      (BitVec.ofNat 64 (6*n - k))).2, asif_m64_mul u.2.1 u.2.2 x n,
      (asif_m64_add (asif_m64_whole u.2.2 1#64 n) (asif_m64_div_limb (asif_m64_part u.1
        (asif_m64_mul u.2.1 u.2.2 x n) (n - 1) n) n (BitVec.ofNat 64 (6*n - k))).2 n).2) := by
  subst z
  rfl

theorem term_sub (z : minus ≠ 0#32) : term x minus n k u =
    ((asif_m64_div_limb (asif_m64_part u.1 (asif_m64_mul u.2.1 u.2.2 x n) (n - 1) n) n
      (BitVec.ofNat 64 (6*n - k))).2, asif_m64_mul u.2.1 u.2.2 x n,
      (asif_m64_sub (asif_m64_whole u.2.2 1#64 n) (asif_m64_div_limb (asif_m64_part u.1
        (asif_m64_mul u.2.1 u.2.2 x n) (n - 1) n) n (BitVec.ofNat 64 (6*n - k))).2 n).2) := by
  unfold term
  dsimp only
  rw [bne_iff_ne.2 z]
  rfl

variable (ne : x' ≠ 0#64 ∧ t' ≠ 0#64 ∧ v' ≠ 0#64)
  (v : Blocks h [⟨p.toNat, d', false⟩, ⟨x'.toNat, small (h.words 8 q.toNat n'.toNat) n'.toNat,
    true⟩, ⟨t'.toNat, a', true⟩, ⟨v'.toNat, b', true⟩] K)
include ne v

/-- After a step of the series there is another one. -/
theorem Adding.next (hn : HyperSize n') (lt : k < 6*n'.toNat)
    (z : BitVec.ofNat 64 (6*n'.toNat - k) - 1#64 ≠ 0#64)
    (s : series (h.words 8 p.toNat n'.toNat) (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat (k+1) =
      (a', b', d')) :
    Adding h p q m n' x' t' v' (BitVec.ofNat 64 (6*n'.toNat - k) - 1#64) K := by
  have := hn.2
  have ⟨e, f, _⟩ := count lt (by omega)
  exact ⟨k+1, Nat.lt_of_le_of_ne lt fun g => z (e.2 g), f, ne, s ▸ v⟩

/-- After the last step of the series the squares come. -/
theorem Adding.last (hn : HyperSize n') (lt : k < 6*n'.toNat)
    (z : BitVec.ofNat 64 (6*n'.toNat - k) - 1#64 = 0#64)
    (s : series (h.words 8 p.toNat n'.toNat) (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat (k+1) =
      (a', b', d')) : Squaring h p q m n' x' t' v' 8#64 K := by
  have := hn.2
  have e := (count lt (by omega)).1.1 z
  refine ⟨0, by decide, rfl, ne, ?_⟩
  rw [e] at s
  show Blocks h [⟨_, (series _ _ _ _ _).2.2, _⟩, _, ⟨_, (series _ _ _ _ _).1, _⟩,
    ⟨_, (series _ _ _ _ _).2.1, _⟩] K
  rw [s]
  exact v

/-- After a square there is another one. -/
theorem Squaring.next (lt : k < 8) (z : BitVec.ofNat 64 (8 - k) - 1#64 ≠ 0#64)
    (s : powers (h.words 8 p.toNat n'.toNat) (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat (k+1) =
      (a', b', d')) :
    Squaring h p q m n' x' t' v' (BitVec.ofNat 64 (8 - k) - 1#64) K := by
  have ⟨e, f, _⟩ := count lt (by decide)
  exact ⟨k+1, Nat.lt_of_le_of_ne lt fun g => z (e.2 g), f, ne, s ▸ v⟩

omit ne v in
/-- The heap at the end. -/
theorem Squaring.done (hn : HyperSize n') (lt : k < 8)
    (z : BitVec.ofNat 64 (8 - k) - 1#64 = 0#64)
    (s : powers (h.words 8 p.toNat n'.toNat) (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat (k+1) =
      (a', b', d')) (v : Blocks h [⟨p.toNat, d', false⟩] K) :
    K = h.fill 8 p.toNat (asif_m64_exp_limbs (h.words 8 p.toNat n'.toNat)
      (h.words 8 q.toNat n'.toNat) (lo m) n'.toNat) := by
  rw [(count lt (by decide)).1.1 z] at s
  rw [exp_eq (Heap.words_length ..) hn.2, s]
  exact v.back

end Steps

/-- The low half of `minus` is all that counts. -/
theorem lo_zext (m : W64) : lo ((Un.zext 32).eval m) = lo m := by
  apply BitVec.eq_of_toNat_eq
  show (((m.setWidth 32).setWidth 64).setWidth 32).toNat = (m.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth]
  omega

theorem zext_zero {m : W64} : (Un.zext 32).eval m = 0#64 ↔ lo m = 0#32 := by
  constructor
  · intro h
    rw [← lo_zext, h]
    rfl
  · intro h
    show (lo m).setWidth 64 = _
    rw [h]
    rfl

/-- `cmp c, 1`, and what is left after the step. -/
theorem one_iff {c : W64} : (Bi.eq.eval c 1#64 == 0#64) = false ↔ c - 1#64 = 0#64 := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  show ((cond (c == 1#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [← beq_iff_eq (a := c)]
  cases c == 1#64 <;> decide

theorem one_not {c : W64} : (Bi.eq.eval c 1#64 == 0#64) = true ↔ c - 1#64 ≠ 0#64 := by
  rw [← Bool.not_eq_false, one_iff]

theorem less_count {N k : Nat} (lt : k < N) (hN : N < 2^64) (l : Nat) :
    (BitVec.ofNat 64 (N - k) - 1#64).toNat + l < (BitVec.ofNat 64 (N - k)).toNat + l := by
  have ⟨_, e, g⟩ := count lt hN
  rw [e]
  exact Nat.add_lt_add_right g l

/-- The squares come after the series. -/
theorem less_last (c : W64) : (8#64 : W64).toNat + 0 < c.toNat + 9 := by
  rw [show (8#64 : W64).toNat = 8 from rfl]
  omega

end ExpLimbs

end AsIf.Machine
