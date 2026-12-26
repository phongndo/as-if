import AsIf.Optimizations.BF16Observation
import AsIf.X86.Store

/-!
Repair only lanes selected by the packed signed-zero test. On an active
lane the original exponent is zero, so the lift needs no second exponent
test. The final masked subtraction preserves every unselected result.
Minimality counts active dword rereads after the initial conversion,
assuming independent inputs and no other retained information.
-/

namespace AsIf.X86.BF16Lanes

open Zmm Observation

def masked (m : Memory) (a : Nat) : Zmm :=
  let y := direct m a
  let k := probe y
  let lo := loadD m a k
  let hi := loadD m (a+64) (Mask.shrD k 16)
  subW y (cvt2 (addD hi hi (bcD 0x800000) Mask.all)
               (addD lo lo (bcD 0x800000) Mask.all)) (bcW 128) k

/-- Predicate for the two masked dword loads, in the order of the
32 output words. Each load uses only its low 16 mask bits. -/
def active (lo hi : Mask) (i : Nat) : Prop :=
  if i < 16 then lo i = true else hi (i-16) = true

def reads (m : Memory) (a i : Nat) : Prop :=
  let k := probe (direct m a)
  active k (Mask.shrD k 16) i

theorem split_mask (k : Mask) (i : Nat) (hi : i < 32) :
    active k (Mask.shrD k 16) i ↔ k i = true := by
  unfold active
  split
  · exact Iff.rfl
  · simp only [Mask.shrD, show i-16+16 = i by omega, decide_eq_true hi, Bool.true_and]

theorem reads_iff (m : Memory) (a i : Nat) (hi : i < 32) :
    reads m a i ↔ probe (direct m a) i = true :=
  split_mask (probe (direct m a)) i hi

/-- Neither rounding a normal input nor quieting a NaN produces a
signed zero. In particular an active lane can be lifted unconditionally. -/
theorem zero_iff_tiny (x : DWord) :
    (neBF16 x).toNat % 0x8000 = 0 ↔ BF16.tiny x = true := by
  rw [BF16.hardware, BF16.tiny_iff]
  split
  · rename_i small
    exact iff_of_true (by omega) small
  · rename_i normal
    have bound : x.toNat < 0x100000000 := x.isLt
    have sign : x.toNat / 0x80000000 ≤ 1 := by omega
    have range : x.toNat / 0x80000000 * 0x8000 < BF16.spec x ∧
        BF16.spec x < x.toNat / 0x80000000 * 0x8000 + 0x8000 := by
      by_cases nan : x.toNat % 0x80000000 > 0x7f800000
      · rw [BF16.nan x nan]
        omega
      · simp only [BF16.spec, ite_eq_right nan]
        split <;> omega
    have fit := BF16.fits x
    constructor
    · intro zero
      have z : BF16.spec x = 0 ∨ BF16.spec x = 0x8000 := by omega
      omega
    · exact fun h => False.elim (normal h)

private theorem add_lane (x : Zmm) (i : Nat) :
    dword (addD x x (bcD 0x800000) Mask.all) i = dword x i + 0x800000 := by
  rw [addD, dword_of, bcD, dword_of]
  rfl

private theorem shifted_lane (lo hi : Zmm) (i : Nat) :
    cvt2 (addD hi hi (bcD 0x800000) Mask.all)
      (addD lo lo (bcD 0x800000) Mask.all) i = neBF16 (input lo hi i + 0x800000) := by
  simp only [cvt2, input, add_lane]
  split <;> rfl

theorem masked_eq (m : Memory) (a i : Nat) (hi : i < 32) :
    (masked m a i).toNat = output m a i := by
  simp only [masked, subW]
  split
  · rename_i hit
    have on := (split_mask (probe (direct m a)) i hi).mpr hit
    have tiny := (zero_iff_tiny _).mp ((probe_word m a i hi).mp hit)
    rw [shifted_lane, loaded m a (probe (direct m a))
      (Mask.shrD (probe (direct m a)) 16) i hi on]
    have h := BF16.lift_correct (readD m (a+4*i))
    simp only [BF16.restore, BF16.raiseTiny, ite_eq_left tiny] at h
    exact h
  · rename_i off
    have h := probe_eq (loadD m a Mask.all) (loadD m (a+64) Mask.all) i hi
      (Bool.eq_false_iff.mpr off)
    rw [loaded m a Mask.all Mask.all i hi (by split <;> rfl)] at h
    exact h

theorem store_masked (m t : Memory) (a d : Nat) :
    Writes t (storeW t d Mask.all (masked m a)) d 32 (output m a) := by
  apply storeW_writes _ _ _ _ _ (Nat.le_refl _) (fun i h => iff_of_true rfl h)
  exact masked_eq m a

/-- Both conversions use the original memory, before either store. -/
theorem store_masked_pair (m : Memory) (a d : Nat) :
    Writes m (storeW (storeW m d Mask.all (masked m a))
      (d+64) Mask.all (masked m (a+128))) d 64 (output m a) := by
  apply Writes.join (n := 32) (k := 32) (store_masked m m a d)
    (store_masked m _ (a+128) (d+64))
  intro i _
  simp only [output, show a+128+4*i = a+4*(32+i) by omega]

def words {n : Nat} (m : Memory) (a : Nat) (i : Fin n) : DWord :=
  readD m (a+4*i.val)

/-- Any set of rereads determines the returned row exactly when it
includes the lanes active in the two masked loads. -/
theorem masked_reread_iff (m : Memory) (a : Nat) (read : Fin 32 → Prop) :
    Forces (BF16.Observed.compatible (words m a) read) (fun y => BF16.spec ∘ y)
      (fun i => (masked m a i.val).toNat) ↔ ∀ i, reads m a i.val → read i := by
  have source :
      (fun i : Fin 32 => input (loadD m a Mask.all) (loadD m (a+64) Mask.all) i.val) =
      words m a := funext fun i => loaded m a Mask.all Mask.all i.val i.isLt (by split <;> rfl)
  have result : (fun i : Fin 32 => (masked m a i.val).toNat) = BF16.spec ∘ words m a :=
    funext fun i => masked_eq m a i.val i.isLt
  have h := BF16.Observed.packed_reread_iff (loadD m a Mask.all) (loadD m (a+64) Mask.all) read
  dsimp only at h
  rw [source] at h
  rw [result, h]
  apply forall_congr'
  intro i
  rw [reads_iff m a _ i.isLt, direct]

def pairReads (m : Memory) (a : Nat) (i : Fin 64) : Prop :=
  if i.val < 32 then reads m a i.val else reads m (a+128) (i.val-32)

theorem pair_probe_word (m : Memory) (a : Nat) (i : Fin 64) :
    pairReads m a i ↔ (neBF16 (words m a i)).toNat % 0x8000 = 0 := by
  unfold pairReads
  split
  · rename_i low
    rw [reads_iff m a _ low, probe_word m a _ low, words]
  · have hi : i.val-32 < 32 := by omega
    rw [reads_iff m (a+128) _ hi, probe_word m (a+128) _ hi, words,
      show a+128+4*(i.val-32) = a+4*i.val by omega]

/-- Both hardware results are available. Allow a competing reader to
choose indices jointly across both halves of the complete block. -/
theorem pair_reread_iff (m : Memory) (a : Nat) (read : Fin 64 → Prop) :
    Forces (BF16.Observed.compatible (words m a) read) (fun y => BF16.spec ∘ y)
      (output m a ∘ Fin.val) ↔ ∀ i, pairReads m a i → read i := by
  have result : (output m a ∘ Fin.val : Fin 64 → Nat) = BF16.spec ∘ words m a := rfl
  rw [result, BF16.Observed.reread_iff]
  apply forall_congr'
  intro i
  rw [pair_probe_word]

/-- Omitting a needed word admits another byte memory with identical
hardware results and read answers. Only that word's four bytes can differ. -/
theorem missed_read (m : Memory) (a : Nat) (read : Fin 64 → Prop) (i : Fin 64)
    (hit : pairReads m a i) (miss : ¬ read i) :
    ∃ t : Memory, (∀ b, b < a+4*i.val ∨ a+4*i.val+4 ≤ b → t b = m b) ∧
      BF16.Observed.compatible (words m a) read (words t a) ∧
      output t a i.val ≠ output m a i.val := by
  have zero := (pair_probe_word m a i).mp hit
  obtain ⟨x, same, diff⟩ := ((BF16.Observed.guard_exact (words m a i)).reject_iff
    (x := words m a i) rfl).mp (by simp [BF16.Observed.guard, zero])
  let t := storeLE m (a+4*i.val) x.toNat 4
  have frame (b : Nat) (h : b < a+4*i.val ∨ a+4*i.val+4 ≤ b) : t b = m b :=
    storeLE_frame m _ _ _ b h
  have changed : words t a i = x := by
    unfold t words readD
    rw [readLE_storeLE _ _ _ _ x.isLt]
    simp
  have untouched (j : Fin 64) (other : j ≠ i) : words t a j = words m a j := by
    have ne : j.val ≠ i.val := fun e => other (Fin.ext e)
    simp only [words, readD]
    rw [readLE_agree (m := t) (t := m) (by
      intro b lo hi
      exact frame b (by omega))]
  refine ⟨t, frame, ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      rw [changed]
      exact same
    · rw [untouched j e]
  · intro j hj
    exact untouched j (fun e => miss (e ▸ hj))
  · change BF16.spec (words t a i) ≠ BF16.spec (words m a i)
    rw [changed]
    exact diff.symm

/-- The same lower bound holds when completions must be byte memories
agreeing everywhere outside this 256-byte block. -/
theorem memory_reread_iff (m : Memory) (a : Nat) (read : Fin 64 → Prop) :
    Forces (fun t : Memory => (∀ b, b < a ∨ a+256 ≤ b → t b = m b) ∧
        BF16.Observed.compatible (words m a) read (words t a))
      (fun t => (output t a ∘ Fin.val : Fin 64 → Nat)) (output m a ∘ Fin.val) ↔
      ∀ i, pairReads m a i → read i := by
  constructor
  · intro enough i hit
    apply Classical.byContradiction
    intro miss
    obtain ⟨t, frame, agrees, diff⟩ := missed_read m a read i hit miss
    exact diff (congrFun (enough t ⟨fun b _ => frame b (by omega), agrees⟩) i)
  · intro cover t ht
    exact (pair_reread_iff m a read).mpr cover (words t a) ht.2

end AsIf.X86.BF16Lanes
