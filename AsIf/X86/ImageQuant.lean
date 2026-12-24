/-! Written by `tools/image64.py` from `kernels/quant_image/library.c` and the file
that it includes. Do not edit.

The machine code of the image for x86-64 Linux. An offset counts from the address
where the image is loaded. `text` holds all code as one number, with the byte at `textOffset` in
the lowest 8 bits, and `rodata` holds the constants in the same way. `tools/image64.py check`
compares both with the library, on disk and in memory. -/

namespace AsIf.X86.ImageQuant

/-- All code, with the padding between the functions and 16 bytes or more behind the last one. -/
def textOffset : Nat := 0x1000
def textSize : Nat := 0xa0
def text : Nat :=
  0xccccccccccccccccccccccccccccccccccccccccccccccccccc3ffc0000005007fffff25c07ef9c500000f880558fac5ccccccccccccccc1ebc47601f983c9b80ff3cc77007ffffff981c031d775d020db70d8f741c88941c2940f007fffffc1f7c0920f77800001f9810f8bf174ceff4828c78348c300000001b80f75f68548ccc3ee75ceff4814c78348c1450f4000ffff07f7c9311474f6854800000001b8

/-- The constants. -/
def rodataOffset : Nat := 0x2000
def rodataSize : Nat := 0x4
def rodata : Nat :=
  0x4b400000

/-! The offsets of the tables in the image. -/


/-! The place of each function. -/

def as_if_q4_weights_ok.offset : Nat := 0x1000
def as_if_q4_weights_ok.size : Nat := 0x1f
def as_if_q4_scales_ok.offset : Nat := 0x1020
def as_if_q4_scales_ok.size : Nat := 0x49
def as_if_nearest_int.offset : Nat := 0x1070
def as_if_nearest_int.size : Nat := 0x17

end AsIf.X86.ImageQuant
