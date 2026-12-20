import AsIf.Optimizations.PairExecution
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

def spec (nan : Word) : PairExecution.Contract :=
  fun x y s r => Domain x y → Outcome x y s r nan

open X86.EFT2Sum

theorem avx512 : PairExecution.AVX512 bytesEFT2Sum16 (spec 0xffc00000#32) := by
  intro p s hp_s hp_e hp_a hp_b hpstk hd_se hd_ssp hd_esp
  obtain ⟨t,run,ret,frame,high,low⟩ := eft_twosum16_avx512_correct
    hp_s hp_e hp_a hp_b hpstk hd_se hd_ssp hd_esp
  refine ⟨t,run,ret,frame,fun i h => ?_⟩
  rw [high,low]
  exact x86 h

open AArch64.EFT2SumNEON in
theorem neon : PairExecution.NEON bytes (spec 0x7fc00000#32) := by
  intro s n hn hx4 h0b h1b h2b h3b hd01 hd02 hd03 hd12 hd13
  obtain ⟨t,run,regs,high,low,frame⟩ :=
    neon_eft_twosum_correct s n hn hx4 h0b h1b h2b h3b hd01 hd02 hd03 hd12 hd13
  refine ⟨t,run,regs,?_,frame⟩
  dsimp only
  intro k hk i h
  erw [high k hk i,low k hk i]
  exact canonical h

open RISCV.EFT2SumRVV in
theorem rvv : PairExecution.RVV bytes ops (spec 0x7fc00000#32) :=
  PairExecution.lift decode_ok rfl (by decide) rvv_eft_twosum_correct (fun _ _ h => canonical h)

end AsIf.TwoSumExecution
