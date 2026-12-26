import AsIfReal.ReductionBounds

/-!
Pointwise semantics of the two forward loops. Both write values determined
by the iteration index, and neither reads its own destination array.
-/

namespace AsIfReal.ReductionBounds

open AsIf.MathCore

private def filled (f : Nat → W) (len count : Nat) : List W :=
  loop (fun i w => put w (forward i) (f i)) count (List.replicate len 0)

private theorem get_filled (f : Nat → W) {len k : Nat} (small : len ≤ 2^32)
    (hk : k < len) : (filled f len len).getD k 0 = f k := by
  have done (count : Nat) (bound : count ≤ len) :
      (filled f len count).length = len ∧
      ∀ j < count, (filled f len count).getD j 0 = f j := by
    induction count with
    | zero =>
      refine ⟨List.length_replicate, ?_⟩
      intro j hj
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have step : filled f len (i+1) = (filled f len i).set i (f i) := by
        change (filled f len i).set (forward i).toNat (f i) = _
        rw [forward, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by rw [step, List.length_set, prev.1], ?_⟩
      intro j hj
      rw [step, List.getD_eq_getElem?_getD]
      by_cases last : i = j
      · subst j
        have inside : i < (filled f len i).length := by rw [prev.1]; omega
        rw [List.getElem?_set_self inside, Option.getD_some]
      · rw [List.getElem?_set_ne last, ← List.getD_eq_getElem?_getD]
        exact prev.2 j (by omega)
  exact (done len (Nat.le_refl len)).2 k hk

private theorem loaded {n E k : Nat} (table : List W) (h : Entry n E) (hk : k ≤ n) :
    (load n (index E) table).getD k 0 = table.getD ((E-120)/32+k) 0 := by
  let fetch (i : Nat) :=
    let j := (index E).sshiftRight 5 + forward i
    cond (BitVec.slt j 10#32) (at1 table j) 0#32
  have small : n+1 ≤ 2^32 := by unfold Entry at h; omega
  change (filled fetch (n+1) (n+1)).getD k 0 = _
  rw [get_filled fetch small (show k < n+1 by omega)]
  obtain ⟨address, _, guard⟩ := table_read h hk
  dsimp only [fetch]
  rw [guard, Bool.cond_true, at1, address]

/-- The final lookahead is the word at index (E-120)/32+n. For a short
model table the same default zero is used on both sides. -/
theorem limb {n E k : Nat} (table : List W) (h : Entry n E) (hk : k < n) :
    (pieces splice n (index E) table).getD k 0 =
      splice (offset E) (table.getD ((E-120)/32+k) 0) (table.getD ((E-120)/32+k+1) 0) := by
  let w := load n (index E) table
  let digit (i : Nat) :=
    splice (offset E) (at1 w (forward i)) (at1 w (forward i + 1#32))
  have hn : n ≤ 5 := by unfold Entry at h; omega
  change (filled digit n n).getD k 0 = _
  rw [get_filled digit (by omega) hk]
  obtain ⟨left, right, _⟩ := splice_reads hn hk
  dsimp only [digit, w, at1]
  rw [left, right, loaded table h (Nat.le_of_lt hk), loaded (k := k+1) table h hk, Nat.add_assoc]

end AsIfReal.ReductionBounds
