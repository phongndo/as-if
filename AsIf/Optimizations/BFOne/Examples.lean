import AsIf.Optimizations.BFOne.Bits
import AsIf.Float.Binary

namespace AsIf.BFOne
open Fused X86

def result (a b c : Word) :=
  let exact := fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 a.toNat)
    (read .bfloat16 b.toNat) (read .bfloat16 c.toNat)
  let twice := Odd.viaNearest Odd.bfloat a.toNat b.toNat c.toNat
  (rn 0x7fc00000 a b c, twice, exact, lane 0x7fc00000 a b c)

/-- Downward perturbation at the largest finite midpoint. -/
theorem overflow : result 0x7f60 0x3f92 0x8001 = (0x7f7f8000, 0x7f80, 0x7f7f, 0x7f7f) :=
  by decide +kernel

/-- The wide rounding tie at the smallest binade admitting an error,
with and without a subnormal multiplicand. -/
theorem boundary :
    result 0x0940 0x3f81 0x8001 = (0x09418000, 0x0942, 0x0941, 0x0941) ∧
    result 0x0003 0x4b01 0x8001 = (0x09418000, 0x0942, 0x0941, 0x0941) :=
  by decide +kernel

/-- A smaller gap of 15 exponent bins would trigger on an exact tie.
Testing zero separately is also necessary. -/
theorem guard :
    result 0x3f81 0x3fff 0x3880 = (0x40008000, 0x4000, 0x4000, 0x4000) ∧
    0x3880 + 15*128 = (0x4000 : Nat) ∧
    result 0x3fc0 0x3f83 0 = (0x3fc48000, 0x3fc4, 0x3fc4, 0x3fc4) :=
  by decide +kernel

set_option exponentiation.threshold 33000 in
def quad : Format :=
  ⟨2^112, 16494, 32767*2^112, 2^127, by decide, by decide, by decide, by decide⟩

theorem quad_binary : Format.Binary quad 112 16383 := by
  constructor <;> first | decide | exact ⟨15, rfl⟩

set_option exponentiation.threshold 33000 in
def throughQuad : Odd.Extension .bfloat16 quad :=
  ⟨16361, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 4096 in
/-- Public cases from NVIDIA/cccl issue 13262 and PR 13263. For two of
the cases even a nearest-rounded binary128 intermediate loses the side
of the BF16 tie. Both expected answers in the test are correct. -/
theorem cccl :
    result 0x6f20 0xc1ca 0xd864 = (0xf17c8000, 0xf17c, 0xf17d, 0xf17d) ∧
    result 0x42e8 0x62d0 0x010a = (0x663c8000, 0x663c, 0x663d, 0x663d) ∧
    result 0xbe40 0xed3a 0x9edc = (0x6c0b8000, 0x6c0c, 0x6c0b, 0x6c0b) ∧
    Odd.viaNearest throughQuad 0x42e8 0x62d0 0x010a = 0x663c ∧
    Odd.viaNearest throughQuad 0xbe40 0xed3a 0x9edc = 0x6c0c :=
  by decide +kernel

end AsIf.BFOne
