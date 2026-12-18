import AsIf.X86.RowContract

namespace AsIf.X86.BF16Row

open Packed BF16Lanes

variable {p : Permissions} {s : State} {n : Nat}

structure Ready (s : State) : Prop where
  expMask : s.z 0 = Zmm.bcD 0x7f800000
  increment : s.z 1 = Zmm.bcD 0x800000
  decrement : s.z 2 = Zmm.bcW 128

private def fixed (s : State) (a b : Zmm) : Zmm :=
  let k := Zmm.testND a (s.z 0)
  let j := Zmm.testND b (s.z 0)
  let y := Zmm.cvt2 (Zmm.addD b b (s.z 1) j) (Zmm.addD a a (s.z 1) k)
  Zmm.subW y y (s.z 2) (Mask.unpack j k)

private def store (s : State) (lo hi : Mask) :=
  storeW s.mem (dst s) lo
    (fixed s (loadD s.mem (src s) lo) (loadD s.mem (src s + 64) hi))

private theorem store_eq (r : Ready s) (lo hi : Mask) (hn : n ≤ 32)
    (hl : ∀ i, i < 32 → (lo i = true ↔ i < n))
    (hu : ∀ i, i < 16 → (hi i = true ↔ i+16 < n)) :
    Writes s.mem (store s lo hi) (dst s) n (output s.mem (src s)) := by
  simp only [store, fixed, r.expMask, r.increment, r.decrement]
  exact store_lift _ _ _ _ hn lo hi hl hu

/-- BZHI uses the low byte of EDX; KMOVD clears the upper mask bits. -/
theorem maskLow (s : State) (h : count s = n) (hn : n < 32) :
    (eval s maskOps).k 3 = Mask.low n := by
  have e : (s.low rdx).toNat % 256 = n := by
    change count s % 2^32 % 256 = n
    omega
  change Mask.moveD (((zeroHigh 0xffffffff (s.low rdx)).setWidth 64).setWidth 32) = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  funext i
  simp only [Mask.moveD, zeroHigh, e, Nat.min_eq_right (by omega : n ≤ 32),
    BitVec.toNat_ofNat, Mask.low]
  change ((2^32 - 1) % 2^n % 2^32).testBit i = decide (i < n)
  rw [Bool.eq_iff_iff]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem maskHigh (s : State) (h : count s = n) (hn : n < 32) :
    (eval s maskOps).k 4 = Mask.shrD (Mask.low n) 16 := by
  rw [← maskLow s h hn]
  rfl

private theorem tailSafe (w : Within p s n) (hn : n < 32) : Safe p s tailOps := by
  simp only [tailOps, maskOps, repairOps, List.cons_append, List.nil_append,
    Safe, Allowed, true_and, and_true]
  change (∀ i, i < 16 → (eval s maskOps).k 3 i = true → p.read (src s + 4*i) 4) ∧
    (∀ i, i < 16 → (eval s maskOps).k 4 i = true → p.read (src s + 64 + 4*i) 4) ∧
    (∀ i, i < 32 → (eval s maskOps).k 3 i = true → p.write (dst s + 2*i) 2)
  simp only [maskLow s w.eq hn, maskHigh s w.eq hn, Mask.low, Mask.shrD,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun i _ _ => w.read _ _ (by omega) (by omega),
    fun i _ _ => w.read _ _ (by omega) (by omega),
    fun i _ _ => w.write _ _ (by omega) (by omega)⟩

theorem tailRun (w : Within p s n) (r : Ready s) (hn : n < 32) : From p 0xe9 s n := by
  refine ⟨_, .done tail (tailSafe w hn) w.stack, rfl, ?_⟩
  change Writes _ (store s ((eval s maskOps).k 3) ((eval s maskOps).k 4)) _ _ _
  rw [maskLow s w.eq hn, maskHigh s w.eq hn]
  apply store_eq r _ _ (by omega)
  · simp [Mask.low]
  · simp [Mask.low, Mask.shrD]
    omega

private theorem fullSafe (w : Within p s n) (hn : 32 ≤ n) : Safe p s fullOps := by
  simp only [fullOps, repairOps, List.cons_append, List.nil_append,
    Safe, Allowed, true_and, and_true]
  exact ⟨fun i _ _ => w.read (src s + 4*i) 4 (by omega) (by omega),
    fun i _ _ => w.read (src s + 64 + 4*i) 4 (by omega) (by omega),
    fun i _ _ => w.write (dst s + 2*i) 2 (by omega) (by omega)⟩

theorem fullAdvance (w : Within p s n) (r : Ready s) (hn : 32 ≤ n) :
    Advance s (eval s fullOps) 32 := by
  have := w.inputEnd
  have := w.outputEnd
  have := w.eq
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · exact store_eq r Mask.all Mask.all (Nat.le_refl 32)
      (fun _ hi => iff_of_true rfl hi) (fun _ _ => iff_of_true rfl (by omega))
  · change (s.reg rdi + 128).toNat = src s + 128
    exact BitVec.toNat_add_of_lt (show src s + 128 < 2^64 by omega)
  · change (s.reg rsi + 64).toNat = dst s + 64
    exact BitVec.toNat_add_of_lt (show dst s + 64 < 2^64 by omega)
  · change (s.reg rdx - 32).toNat = count s - 32
    apply BitVec.toNat_sub_of_le
    rw [BitVec.le_def]
    change 32 ≤ count s
    omega

theorem skipZero {pc next : Nat} (w : Within p s n)
    (dec : decodeAt bytes pc = some ([.test rdx rdx], .branch .zero 0x138 next))
    (rest : n ≠ 0 → From p next (eval s [.test rdx rdx]) n) : From p pc s n := by
  have a : Advance s (eval s [.test rdx rdx]) 0 := .same rfl rfl rfl rfl rfl
  apply prepend dec ⟨trivial, trivial⟩ w (Nat.zero_le n) a
  have flag : taken (eval s [.test rdx rdx]) .zero = true ↔ n = 0 := by
    change ((s.reg rdx &&& s.reg rdx) == 0) = true ↔ _
    rw [BitVec.and_self, beq_iff_eq, BitVec.toNat_eq]
    exact w.eq ▸ Iff.rfl
  simp only [flag]
  split
  · subst n
    exact ⟨_, .done finish ⟨trivial, trivial⟩ w.stack, rfl, Writes.empty ..⟩
  · exact rest (by assumption)

theorem fullRun (w : Within p s n) (r : Ready s) (hn : 32 ≤ n) : From p 0x94 s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have a := fullAdvance w r hn
    have rem := a.within w hn
    have r' : Ready (eval s fullOps) := ⟨r.expMask, r.increment, r.decrement⟩
    apply prepend full (fullSafe w hn) w hn a
    have flag : taken (eval s fullOps) .aboveEq = true ↔ 32 ≤ n-32 := by
      change (!decide (count (eval s fullOps) < 32)) = true ↔ _
      simp [rem.eq]
    simp only [flag]
    split
    · exact ih (n-32) (by omega) rem r' (by assumption)
    · apply skipZero rem tailTest
      intro _
      have t := Advance.same (s := eval s fullOps)
        (t := eval (eval s fullOps) [.test rdx rdx]) rfl rfl rfl rfl rfl
      exact tailRun (t.within rem (Nat.zero_le _))
        ⟨r'.expMask, r'.increment, r'.decrement⟩ (by omega)

theorem repairRun (w : Within p s n) : From p 0x64 s n := by
  apply skipZero w exactTest
  intro _
  let t := eval s [.test rdx rdx]
  have wt : Within p t n := (Advance.same (s := s) (t := t)
    rfl rfl rfl rfl rfl).within w (Nat.zero_le n)
  have a : Advance t (eval t setupLift) 0 := .same rfl rfl rfl rfl rfl
  have rem := a.within wt (Nat.zero_le n)
  have r : Ready (eval t setupLift) := ⟨rfl, rfl, rfl⟩
  apply prepend initLift (by simp [setupLift, Safe, Allowed]) wt (Nat.zero_le n) a
  change From p (if decide (count t < 32) then 0xe9 else 0x94) (eval t setupLift) n
  simp only [wt.eq, decide_eq_true_eq]
  split
  · exact tailRun rem r (by assumption)
  · exact fullRun rem r (by omega)

end AsIf.X86.BF16Row
