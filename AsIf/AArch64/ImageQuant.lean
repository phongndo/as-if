/-! Written by `tools/image64.py` from `kernels/quant_image/library.c` and the file
that it includes. Do not edit.

The machine code of the image for macOS on Apple silicon. An offset counts from the address
where the image is loaded. `text` holds all code as one number, with the byte at `textOffset` in
the lowest 8 bits, and `rodata` holds the constants in the same way. `tools/image64.py check`
compares both with the library, on disk and in memory. -/

namespace AsIf.AArch64.ImageQuant

/-- All code, with the padding between the functions and 16 bytes or more behind the last one. -/
def textOffset : Nat := 0x3f48
def textSize : Nat := 0xb8
def text : Nat :=
  0xd4200000d4200000d4200000d4200000d65f03c051500100120059081e2600081e2128001e27010152a96808d65f03c02a0803e052800028d65f03c02a0803e034fffe8b0a0c016b5100056c3500008c2a1f03e853177d6c54ffff407a4a21647a4901627200597fb842840b540001c0f10004211400000372aef00952b0000a52800029b4000281d65f03c052800020d65f03c054ffff81f10004211a9f00006a09015fb841450a12b7ffe952800020aa0003e8b4000141

/-- The constants. -/
def rodataOffset : Nat := 0x4000
def rodataSize : Nat := 0x0
def rodata : Nat :=
  0x0

/-! The offsets of the tables in the image. -/


/-! The place of each function. -/

def as_if_q4_weights_ok.offset : Nat := 0x3f48
def as_if_q4_weights_ok.size : Nat := 0x30
def as_if_q4_scales_ok.offset : Nat := 0x3f78
def as_if_q4_scales_ok.size : Nat := 0x5c
def as_if_nearest_int.offset : Nat := 0x3fd4
def as_if_nearest_int.size : Nat := 0x1c

end AsIf.AArch64.ImageQuant
