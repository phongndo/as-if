import AsIf.X86.BF16MaskedAccess

/-!
The complete masked converter. Each 64-word iteration rejoins the
same stores after no extra loads or a minimal set of active dword reads.
Both cases leave the remaining source intact, even when packing in
place. Fewer than 64 words go straight to the checked short-row path.
-/

namespace AsIf.X86.BF16Masked

open Packed BF16Lanes
open BF16Row (Args Within Advance Effect Executes permissions src dst count
  setupProbe probeOps commitOps probeSafe commitSafe prepend advance_of_stores)

private abbrev From := Executes bytes

variable {p : Permissions} {s : State} {n : Nat}

set_option maxRecDepth 4096 in
private theorem finish (w : Within p s n) : From p 0x68 s n := by
  obtain ⟨t, run, out⟩ := BF16Row.repairRun w
  have shifted := run.relocate (new := bytes) (move := (· + 4))
    (region := [0x64, 0x6d, 0x94, 0xe4, 0xe9, 0x138]) suffix (.head _)
  exact ⟨t, shifted, out⟩

private theorem repaired (r : s.z 0 = Zmm.bcW 0x7fff) :
    let t := eval (eval s probeOps) repair
    t.z 3 = masked s.mem (src s) ∧ t.z 4 = masked s.mem (src s+128) := by
  let pack := fun a : Nat =>
    let y := direct s.mem a
    let k := Zmm.testNW y (s.z 0)
    let lo := loadD s.mem a k
    let hi := loadD s.mem (a+64) (Mask.shrD k 16)
    Zmm.subW y (Zmm.cvt2 (Zmm.addD hi hi (Zmm.bcD 0x800000) Mask.all)
      (Zmm.addD lo lo (Zmm.bcD 0x800000) Mask.all)) (Zmm.bcW 128) k
  change pack (src s) = masked s.mem (src s) ∧ pack (src s+128) = masked s.mem (src s+128)
  unfold pack
  rw [r]
  exact ⟨rfl, rfl⟩

private theorem repaired_advance (w : Within p s n) (hn : 64 ≤ n)
    (r : s.z 0 = Zmm.bcW 0x7fff) :
    let t := eval (eval s probeOps) repair
    Advance t (eval t commitOps) 64 := by
  let t := eval (eval s probeOps) repair
  have a : Advance s t 0 := .same rfl rfl rfl rfl rfl
  apply advance_of_stores (a.within w (Nat.zero_le n)) hn
  change Writes s.mem
    (storeW (storeW s.mem (dst s) Mask.all (t.z 3)) (dst s+64) Mask.all (t.z 4))
    (dst s) 64 (output s.mem (src s))
  rw [(repaired r).1, (repaired r).2]
  exact store_masked_pair ..

/-- Iterate the decoded full groups from the probe to return. The probe
needs all 64 words. Only the active rereads between probe and stores
have the minimal permission set characterized by 'minimal'. -/
theorem loop (w : Within p s n) (hn : 64 ≤ n) (r : s.z 0 = Zmm.bcW 0x7fff) :
    Executes bytes p 0x11 s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    -- Both paths arrive at the same stores with a valid 64-word advance.
    have stores (v : State) (wv : Within p v n) (rv : v.z 0 = Zmm.bcW 0x7fff)
        (b : Advance v (eval v commitOps) 64) : From p 0x43 v n := by
      have rem := b.within wv hn
      apply prepend commit (commitSafe wv hn) wv hn b
      have flag : taken (eval v commitOps) .aboveEq = true ↔ 64 ≤ n-64 := by
        change (!decide (count (eval v commitOps) < 64)) = true ↔ _
        simp [rem.eq]
      simp only [flag]
      split
      · exact ih (n-64) (by omega) rem (by assumption) rv
      · exact finish rem
    let t := eval s probeOps
    have a : Advance s t 0 := .same rfl rfl rfl rfl rfl
    have wt := a.within w (Nat.zero_le n)
    have extra : Safe p t (beforeStore t) := by
      apply (permission_iff p r).mpr
      intro i _
      exact w.read _ _ (by omega) (by omega)
    apply prepend again (probeSafe w hn) w (Nat.zero_le n) a
    change From p (if taken t .nonzero then 0x140 else 0x43) t n
    split
    · rename_i hit
      rw [beforeStore, ite_eq_left hit] at extra
      have retryStep : Advance t (eval t repair) 0 := .same rfl rfl rfl rfl rfl
      apply prepend retry extra wt (Nat.zero_le n) retryStep
      exact stores _ (retryStep.within wt (Nat.zero_le n)) r (repaired_advance w hn r)
    · rename_i ok
      exact stores t wt r (BF16Row.commitAdvance w hn r (by simpa [taken, t] using ok))

private theorem start (w : Within p s n) (hn : 64 ≤ n) : From p 6 s n := by
  have a : Advance s (eval s setupProbe) 0 := .same rfl rfl rfl rfl rfl
  obtain ⟨t, ht, post⟩ := loop (a.within w (Nat.zero_le n)) hn rfl
  refine ⟨t, ?_, a.thenEffect w (Nat.zero_le n) post⟩
  cases ht with
  | jump dec safe more =>
    rw [again] at dec
    cases dec
    exact .jump first ⟨trivial, trivial, safe⟩ more
  | done dec _ _ => rw [again] at dec; cases dec

theorem runFromEntry (w : Within p s n) : Executes bytes p 0 s n := by
  have a : Advance s (eval s [.cmp rdx 64]) 0 := .same rfl rfl rfl rfl rfl
  have rem := a.within w (Nat.zero_le n)
  apply prepend entry ⟨trivial, trivial⟩ w (Nat.zero_le n) a
  change From p (if decide (count s < 64) then 0x68 else 6) _ n
  simp only [w.eq, decide_eq_true_eq]
  split
  · exact finish rem
  · exact start rem (by omega)

/-- The decoded System V routine terminates and returns the gradual
BF16 word for every original input. Includes in-place and empty rows. -/
theorem correct (s : State) (h : Args s) :
    ∃ t, Run (permissions s) bytes s t ∧ Returns s.toCore t.toCore ∧
      Writes s.mem t.mem (dst s) (count s)
        (fun i => BF16.spec (readD s.mem (src s + 4*i))) := by
  obtain ⟨u, reach, effect⟩ := runFromEntry h.within
  exact ⟨{ u with toCore := u.ret }, ⟨u, reach, rfl⟩, effect.returns h, effect.writes⟩

theorem result {s t : State} (h : Args s) (run : Run (permissions s) bytes s t) :
    Returns s.toCore t.toCore ∧ Writes s.mem t.mem (dst s) (count s)
      (fun i => BF16.spec (readD s.mem (src s + 4*i))) := by
  obtain ⟨_, exec, out⟩ := correct s h
  rw [run.unique exec]
  exact out

end AsIf.X86.BF16Masked
