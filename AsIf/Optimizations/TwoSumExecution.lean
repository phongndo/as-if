import AsIf.Float.LaneTwoSum
import AsIf.RISCV.EFT2SumRVV
import AsIf.RISCV.VectorLength

/-!
Strengthen each ISA's operational specification to an exact addition
error guarantee or an identified NaN result. The arithmetic precondition
is only finite inputs and a finite nearest-even sum. The memory and
execution conditions remain those of the corresponding machine model.
-/

namespace AsIf.TwoSumExecution
open EFT EFT.Lane X86.ISA.FloatOps

def Domain (a b : Word) :=
  finite a ∧ finite b ∧ ¬ Overflow F (val a + val b)

structure Outcome (a b s r nan : Word) : Prop where
  sum : finite s
  rounded : RN F (val a + val b) (val s)
  failure : excepted a b → r = nan
  recovery : ¬excepted a b → Correct a b s r

variable {a b : Word}

theorem canonical (h : Domain a b) :
    Outcome a b (add a b) (residual a b) 0x7fc00000#32 := by
  obtain ⟨ha,hb,safe⟩ := h
  have sr := add_result ha hb
  have hs := sr.iff.mpr safe
  exact ⟨hs,sr.spec hs,exceptional_result ha hb,fun e => (sum_error ha hb hs e).2.2.2.2⟩

theorem agreement (h : Domain a b) (good : ¬excepted a b) :
    add a b = X86.EFT2Sum.twoSumSX86 a b ∧ residual a b = X86.EFT2Sum.twoSumEX86 a b := by
  obtain ⟨ha,hb,safe⟩ := h
  have hs := (add_result ha hb).iff.mpr safe
  obtain ⟨hv,hp,hu,hw,_⟩ := sum_error ha hb hs good
  obtain ⟨⟨e,t⟩,⟨e',t'⟩⟩ :=
    RISCV.EFT2SumRVV.three_isa_eft_twosum_equiv a b ha hb hs hv hp hu hw
  exact ⟨e.trans t,e'.trans t'⟩

private theorem x86_sub_inf (ha : finite a) (z : Bool) :
    sub32 a (inf z) = inf (!z) := by
  have flip : Fused.read F (fneg F (inf z).toNat) = .infinity (!z) := by
    cases z <;> decide +kernel
  unfold sub32 fsub
  rw [read_val ha,flip]
  rfl

theorem x86_invalid (ha : finite a) (hb : finite b) (bad : excepted a b) :
    X86.EFT2Sum.twoSumEX86 a b = 0xffc00000#32 := by
  obtain ⟨hs,hv⟩ := (exceptional_iff ha hb).mpr bad
  rw [(sub_result hs ha).iff] at hv
  obtain ⟨z,h⟩ := overflow_word hs ha (Classical.byContradiction hv)
  have he : add a b = add32 a b := AArch64.EFTDot2NEON.fadd32_eq_x86 a b ha hb
  have hd : sub (add a b) a = sub32 (add a b) a :=
    AArch64.EFTDot2NEON.fsub32_eq_x86 _ _ hs ha
  unfold X86.EFT2Sum.twoSumEX86
  dsimp only
  rw [← he,← hd,h,x86_sub_inf hs z,x86_sub_inf ha (!z),x86_sub_inf hb z]
  cases z <;> decide +kernel

theorem x86 (h : Domain a b) :
    Outcome a b (X86.EFT2Sum.twoSumSX86 a b) (X86.EFT2Sum.twoSumEX86 a b) 0xffc00000#32 := by
  have hs := canonical h
  have he : add a b = X86.EFT2Sum.twoSumSX86 a b :=
    AArch64.EFTDot2NEON.fadd32_eq_x86 a b h.1 h.2.1
  rw [← he]
  refine ⟨hs.sum,hs.rounded,x86_invalid h.1 h.2.1,fun good => ?_⟩
  rw [← (agreement h good).2]
  exact hs.recovery good

section AVX
open X86 X86.ISA X86.EFT2Sum

theorem avx512 {p : Permissions} {s : Machine}
    (hp_s   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_e   : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_a   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_b   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_se  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_ssp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_esp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesEFT2Sum16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let x := readD s.mem ((s.reg rdx).toNat + 4*i.val)
        let y := readD s.mem ((s.reg rcx).toNat + 4*i.val)
        Domain x y → Outcome x y
          (readD t.mem ((s.reg rdi).toNat + 4*i.val))
          (readD t.mem ((s.reg rsi).toNat + 4*i.val)) 0xffc00000#32) := by
  obtain ⟨t,run,ret,frame,high,low⟩ := eft_twosum16_avx512_correct
    hp_s hp_e hp_a hp_b hpstk hd_se hd_ssp hd_esp
  refine ⟨t,run,ret,frame,fun i h => ?_⟩
  rw [high,low]
  exact x86 h

end AVX

section ARM
open AArch64.ISA AArch64.EFT2SumNEON

theorem neon (s : State) (n : Nat)
    (hn   : n < 2 ^ 64)
    (hx4  : s.x 4 = BitVec.ofNat 64 n)
    (h0b  : (s.x 0).toNat + 16 * n < 2 ^ 64)
    (h1b  : (s.x 1).toNat + 16 * n < 2 ^ 64)
    (h2b  : (s.x 2).toNat + 16 * n < 2 ^ 64)
    (h3b  : (s.x 3).toNat + 16 * n < 2 ^ 64)
    (hd01 : (s.x 0).toNat + 16 * n ≤ (s.x 1).toNat ∨ (s.x 1).toNat + 16 * n ≤ (s.x 0).toNat)
    (hd02 : (s.x 0).toNat + 16 * n ≤ (s.x 2).toNat ∨ (s.x 2).toNat + 16 * n ≤ (s.x 0).toNat)
    (hd03 : (s.x 0).toNat + 16 * n ≤ (s.x 3).toNat ∨ (s.x 3).toNat + 16 * n ≤ (s.x 0).toNat)
    (hd12 : (s.x 1).toNat + 16 * n ≤ (s.x 2).toNat ∨ (s.x 2).toNat + 16 * n ≤ (s.x 1).toNat)
    (hd13 : (s.x 1).toNat + 16 * n ≤ (s.x 3).toNat ∨ (s.x 3).toNat + 16 * n ≤ (s.x 1).toNat) :
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        let x := loadVec4 s.mem ((s.x 2).toNat + 16*k) i
        let y := loadVec4 s.mem ((s.x 3).toNat + 16*k) i
        Domain x y → Outcome x y
          (loadVec4 sFinal.mem ((s.x 0).toNat + 16*k) i)
          (loadVec4 sFinal.mem ((s.x 1).toNat + 16*k) i) 0x7fc00000#32) ∧
      (∀ p,
        (p < (s.x 0).toNat ∨ (s.x 0).toNat + 16*n ≤ p) →
        (p < (s.x 1).toNat ∨ (s.x 1).toNat + 16*n ≤ p) →
        sFinal.mem p = s.mem p) := by
  obtain ⟨t,run,regs,high,low,frame⟩ :=
    neon_eft_twosum_correct s n hn hx4 h0b h1b h2b h3b hd01 hd02 hd03 hd12 hd13
  refine ⟨t,run,regs,?_,frame⟩
  dsimp only
  intro k hk i h
  erw [high k hk i,low k hk i]
  exact canonical h

end ARM

private theorem from_words {s r : Word} (h : Domain a b) (hs : s = add a b)
    (hr : r = residual a b) : Outcome a b s r 0x7fc00000#32 := by
  rw [hs,hr]
  exact canonical h

section Vector
open RISCV.ISA RISCV.EFT2SumRVV RISCV.VectorLength

/-- The active length is an arbitrary legal e32,m1 choice. -/
theorem rvv (s : State) (k : Nat)
    (hk : Allowed (s.readX 14).toNat s.vlmax k)
    (disjoint : (s.readX 10).toNat + 4*k ≤ (s.readX 11).toNat ∨
      (s.readX 11).toNat + 4*k ≤ (s.readX 10).toNat) :
    decodeBytes bytes = some ops ∧
    let t := run s k ops
    let ps := (s.readX 10).toNat
    let pe := (s.readX 11).toNat
    (∀ r : Reg, r ≠ 5 → t.readX r = s.readX r) ∧
    (∀ i < k,
      let x := readD s.mem ((s.readX 12).toNat + 4*i)
      let y := readD s.mem ((s.readX 13).toNat + 4*i)
      Domain x y → Outcome x y (readD t.mem (ps+4*i)) (readD t.mem (pe+4*i)) 0x7fc00000#32) ∧
    (∀ p, (p < ps ∨ ps+4*k ≤ p) → (p < pe ∨ pe+4*k ≤ p) → t.mem p = s.mem p) := by
  have same : run s k ops = { eval { s with vlmax := k } ops with vlmax := s.vlmax } :=
    capacity s 5 14 ops.tail (by decide) hk (by decide)
  let u : State := {s with vlmax := k}
  have len : min (u.readX 14).toNat u.vlmax = k := Nat.min_eq_right hk.2.2.1
  have cut : (u.readX 10).toNat + 4 * min (u.readX 14).toNat u.vlmax ≤ (u.readX 11).toNat ∨
      (u.readX 11).toNat + 4 * min (u.readX 14).toNat u.vlmax ≤ (u.readX 10).toNat := by
    rw [len]; exact disjoint
  have body := rvv_eft_twosum_correct u cut
  dsimp only at body ⊢
  erw [len] at body
  rw [same]
  obtain ⟨regs,high,low,frame⟩ := body
  refine ⟨decode_ok,regs,?_,frame⟩
  intro i hi h
  exact from_words h (high i hi) (low i hi)

end Vector
end AsIf.TwoSumExecution
