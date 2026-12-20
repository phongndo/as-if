import AsIf.Float.LaneTwoProd
import AsIf.Optimizations.PairExecution
import AsIf.RISCV.EFT2ProdRVV

/-!
The two returned words are specified by the exact input coefficients.
Finite inputs and a finite *mathematically rounded* product are the
only arithmetic hypotheses. The output error may itself underflow.
-/

namespace AsIf.TwoProdExecution
open EFT EFT.Lane

def Domain (a b : Word) : Prop :=
  finite a ∧ finite b ∧
  Grid.round F (Product.scale F) (val a * val b).natAbs < F.inf

def spec : PairExecution.Contract :=
  fun x y p e => Domain x y → ProductResult x y p e

variable {a b : Word}

theorem canonical (h : Domain a b) : ProductResult a b (mul a b) (prodError a b) :=
  product_result h.1 h.2.1 ((mul_result h.1 h.2.1).iff.mpr h.2.2)

open X86.EFT2Prod

theorem x86 (h : Domain a b) :
    ProductResult a b (twoProdPX86 a b) (twoProdEX86 a b) := by
  have result := canonical h
  obtain ⟨⟨p,q⟩,⟨e,r⟩⟩ :=
    RISCV.EFT2ProdRVV.three_isa_eft_twoprod_equiv a b h.1 h.2.1 result.high
  rw [← q,← p,← r,← e]
  exact result

theorem avx512 : PairExecution.AVX512 bytesEFT2Prod16 spec := by
  intro p s hp_s hp_e hp_a hp_b hpstk hd_se hd_ssp hd_esp
  obtain ⟨t,run,ret,frame,high,low⟩ := eft_twoprod16_avx512_correct
    hp_s hp_e hp_a hp_b hpstk hd_se hd_ssp hd_esp
  refine ⟨t,run,ret,frame,fun i h => ?_⟩
  rw [high,low]
  exact x86 h

open AArch64.EFT2ProdNEON in
theorem neon : PairExecution.NEON bytes spec := by
  intro s n hn hx4 h0b h1b h2b h3b hd01 hd02 hd03 hd12 hd13
  obtain ⟨t,run,regs,high,low,frame⟩ :=
    neon_eft_twoprod_correct s n hn hx4 h0b h1b h2b h3b hd01 hd02 hd03 hd12 hd13
  refine ⟨t,run,regs,?_,frame⟩
  dsimp only
  intro k hk i h
  erw [high k hk i,low k hk i]
  exact canonical h

open RISCV.EFT2ProdRVV in
theorem rvv : PairExecution.RVV bytes ops spec :=
  PairExecution.lift decode_ok rfl (by decide) rvv_eft_twoprod_correct (fun _ _ h => canonical h)

/-- Normal operands and a normal high word can lose half the least
subnormal. The next exponent exactly recovers the low bit. -/
theorem sharp :
    let a := 0x20000001#32
    let b := 0x2b000001#32
    let c := 0x2b800001#32
    Domain a b ∧ mul a b = 0x0b800002#32 ∧ prodError a b = 0#32 ∧
    2*(val a*val b - (Product.scale F : Int)*val (mul a b)).natAbs = Product.scale F ∧
    Domain a c ∧ mul a c = 0x0c000002#32 ∧ prodError a c = 1#32 ∧
    val a*val c = (Product.scale F : Int)*(val (mul a c) + val (prodError a c)) := by
  unfold Domain finite
  decide +kernel

end AsIf.TwoProdExecution
