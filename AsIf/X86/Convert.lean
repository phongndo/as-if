import AsIf.X86.Core

namespace AsIf.X86

/-- Intel SDM 325383-093US vol. 2C 5-38, `convert_fp32_to_bfloat16`.
Used by both VCVTNEPS2BF16 and VCVTNE2PS2BF16. This instruction neither
reads nor updates MXCSR. In particular, it always treats input denormals
as signed zeros. -/
def neBF16 (x : DWord) : Word :=
  let exp := x.toNat / 0x800000 % 256
  let frac := x.toNat % 0x800000
  let hi := x.toNat / 65536
  BitVec.ofNat 16 (
    if exp = 0 then x.toNat / 0x80000000 * 0x8000
    else if exp = 255 then
      if frac = 0 then hi else hi ||| 0x40
    else
      let bias := 0x7fff + hi % 2
      ((x.toNat + bias) % 0x100000000) / 65536)

end AsIf.X86
