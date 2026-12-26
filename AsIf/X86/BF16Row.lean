import AsIf.X86.BF16Repair

namespace AsIf.X86.BF16Row

open Packed BF16Lanes

variable {p : Permissions} {s : State} {n : Nat}

theorem probeSafe (w : Within p s n) (hn : 64 ≤ n) : Safe p s probeOps := by
  simp only [probeOps, Safe, Allowed, true_and, and_true]
  exact ⟨fun i _ _ => w.read (src s + 64 + 4*i) 4 (by omega) (by omega),
    w.read (src s) 64 (by omega) (by omega),
    fun i _ _ => w.read (src s + 192 + 4*i) 4 (by omega) (by omega),
    w.read (src s + 128) 64 (by omega) (by omega)⟩

theorem commitSafe (w : Within p s n) (hn : 64 ≤ n) : Safe p s commitOps := by
  simp only [commitOps, Safe, Allowed, and_true]
  exact ⟨fun i _ _ => w.write (dst s + 2*i) 2 (by omega) (by omega),
    fun i _ _ => w.write (dst s + 64 + 2*i) 2 (by omega) (by omega)⟩

/-- Both row implementations use these stores and pointer updates.
The proof of the values in zmm3 and zmm4 depends on the path. -/
theorem advance_of_stores (w : Within p s n) (hn : 64 ≤ n)
    (out : Writes s.mem (eval s commitOps).mem (dst s) 64 (output s.mem (src s))) :
    Advance s (eval s commitOps) 64 := by
  have := w.inputEnd
  have := w.outputEnd
  have := w.eq
  refine ⟨⟨rfl, out⟩, ?_, ?_, ?_⟩
  · change (s.reg rdi + 256).toNat = src s + 256
    exact BitVec.toNat_add_of_lt (show src s + 256 < 2^64 by omega)
  · change (s.reg rsi + 128).toNat = dst s + 128
    exact BitVec.toNat_add_of_lt (show dst s + 128 < 2^64 by omega)
  · change (s.reg rdx - 64).toNat = count s - 64
    apply BitVec.toNat_sub_of_le
    rw [BitVec.le_def]
    change 64 ≤ count s
    omega

/-- Only commit the two converted registers when neither signed zero
was seen. All four source vectors have already been read. -/
theorem commitAdvance (w : Within p s n) (hn : 64 ≤ n)
    (r : s.z 0 = Zmm.bcW 0x7fff) (hz : (eval s probeOps).zf = true) :
    Advance (eval s probeOps) (eval (eval s probeOps) commitOps) 64 := by
  have a : Advance s (eval s probeOps) 0 := .same rfl rfl rfl rfl rfl
  apply advance_of_stores (a.within w (Nat.zero_le n)) hn
  change Mask.orZeroD (Zmm.testNW (direct s.mem (src s+128)) (s.z 0))
      (Zmm.testNW (direct s.mem (src s)) (s.z 0)) = true at hz
  rw [r] at hz
  have ok := (Mask.orZero_iff ..).mp hz
  exact store_pair s.mem (src s) (dst s) ((Mask.orZero_iff ..).mpr
    (fun i hi => ⟨(ok i hi).2, (ok i hi).1⟩))

theorem probeRun (w : Within p s n) (hn : 64 ≤ n) (r : s.z 0 = Zmm.bcW 0x7fff) :
    From p 0x11 s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    let t := eval s probeOps
    have a : Advance s t 0 := .same rfl rfl rfl rfl rfl
    have wt : Within p t n := a.within w (Nat.zero_le n)
    apply prepend again (probeSafe w hn) w (Nat.zero_le n) a
    change From p (if !t.zf then 0x64 else 0x3f) t n
    split
    · exact repairRun wt
    · rename_i good
      have hz : t.zf = true := by simpa using good
      have b : Advance t (eval t commitOps) 64 := commitAdvance w hn r hz
      have rem := b.within wt hn
      apply prepend commit (commitSafe wt hn) wt hn b
      have flag : taken (eval t commitOps) .aboveEq = true ↔ 64 ≤ n-64 := by
        change (!decide (count (eval t commitOps) < 64)) = true ↔ _
        simp [rem.eq]
      simp only [flag]
      split
      · exact ih (n-64) (by omega) rem (by assumption) r
      · exact repairRun rem

theorem startProbe (w : Within p s n) (hn : 64 ≤ n) : From p 6 s n := by
  have a : Advance s (eval s setupProbe) 0 := .same rfl rfl rfl rfl rfl
  obtain ⟨t, ht, post⟩ := probeRun (a.within w (Nat.zero_le n)) hn rfl
  refine ⟨t, ?_, a.thenEffect w (Nat.zero_le n) post⟩
  cases ht with
  | jump dec safe more =>
    rw [again] at dec
    cases dec
    exact .jump first ⟨trivial, trivial, safe⟩ more
  | done dec _ _ => rw [again] at dec; cases dec

theorem runFromEntry (w : Within p s n) : From p 0 s n := by
  have a : Advance s (eval s [.cmp rdx 64]) 0 := .same rfl rfl rfl rfl rfl
  have rem := a.within w (Nat.zero_le n)
  apply prepend entry ⟨trivial, trivial⟩ w (Nat.zero_le n) a
  change From p (if decide (count s < 64) then 0x64 else 6) _ n
  simp only [w.eq, decide_eq_true_eq]
  split
  · exact repairRun rem
  · exact startProbe rem (by omega)

/-- Exact decoded execution for an arbitrary initial state satisfying
the address conditions. `Run` includes active lane bounds, finite control
flow and the return. The source words are taken from the *initial* memory.
Only the indicated 2·n output bytes may change. -/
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

end AsIf.X86.BF16Row
