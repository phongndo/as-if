/-! Written by `tools/image64.py` from `kernels/leaf_image/library.c` and the files
that it includes. Do not edit.

The machine code of the image for x86-64 Linux. An offset counts from the address
where the image is loaded. `text` holds all code as one number, with the byte at `textOffset` in
the lowest 8 bits, and `rodata` holds the constants in the same way. `tools/image64.py check`
compares both with the library, on disk and in memory. -/

namespace AsIf.X86.ImageLeaf

/-- All code, with the padding between the functions and 16 bytes or more behind the last one. -/
def textOffset : Nat := 0x1000
def textSize : Nat := 0x140
def text : Nat :=
  0xccccccccccccccccccccccccccccccccccccccccccccccccc3c809480000000100000000b848c17ef9c5c3c031c3047b0275c12ef8c5c95ee2c5c951f2c5c958eac5c95af3c5c05ee2c500000f0a1d10fac5c051fac5c058eac5c96ef9e1c4c05afbc5ce420f48ce3948c26ef9e1c4d0420f48fa2948ceff4872348d48c031ffffffff753c8d48fe89c27ef9e1c4c159fbc56576c63948d62948ce89487ff0000000000000b948ff578dc07ef9e1c400000082820ff80000003df7ffffff878dccccccccccccc3c809480000000100000000b848c17ef9c5c3017b0275c12ef8c5c95af3c5ca5ef3c5c05afbc5c25efbc5d62a83e1c4ca6ef9e1c4c16ef9e1c4d0420f49d03949c8420f48f92948c8ff490e048d4cc031ff7e8d48fe89c3c0310374c60840c6970f40d139487ff0000000000000ba48c0940fff85c17ef9e1c4

/-- The constants. -/
def rodataOffset : Nat := 0x2000
def rodataSize : Nat := 0x4
def rodata : Nat :=
  0x3f800000

/-! The offsets of the tables in the image. -/


/-! The place of each function. -/

def as_if_mean_guard_leaf.offset : Nat := 0x1000
def as_if_mean_guard_leaf.size : Nat := 0x7a
def as_if_try_scale_leaf.offset : Nat := 0x1080
def as_if_try_scale_leaf.size : Nat := 0xa8

end AsIf.X86.ImageLeaf
