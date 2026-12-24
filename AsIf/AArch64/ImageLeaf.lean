/-! Written by `tools/image64.py` from `kernels/leaf_image/library.c` and the files
that it includes. Do not edit.

The machine code of the image for macOS on Apple silicon. An offset counts from the address
where the image is loaded. `text` holds all code as one number, with the byte at `textOffset` in
the lowest 8 bits, and `rodata` holds the constants in the same way. `tools/image64.py check`
compares both with the library, on disk and in memory. -/

namespace AsIf.AArch64.ImageLeaf

/-- All code, with the padding between the functions and 16 bytes or more behind the last one. -/
def textOffset : Nat := 0x3eb8
def textSize : Nat := 0x148
def text : Nat :=
  0xd4200000d4200000d4200000d4200000d65f03c0b26001001e260008d65f03c0aa1f03e0540000601e2120001e2118411e2018401e21c0211e21c0001e2e10021e2128411e2028401e6240211e6240009e6701019e6701609a883128eb08013f9a8b33eb8b0a0129eb09014b9e66000ad1000529531f78091e610800540002e9eb0a013fcb090109d2effe08510004099e66000a540003a371007d1f531b7d080b08000812a10008d65f03c0b26001001e260008d65f03c0aa1f03e0540000601e2120001e6240411e6240201e6018421e6018219e6701029e6701619a883128eb08013f9a8b33eb8b090149eb0a012bd100054a1e6300002a0003ead65f03c0aa1f03e0540000617a409804eb08013fd2effe089e660009d65f03c01a8280206b03001f52aff0031200780053107c420b030042528fffe30b02000253104002321a002153107c01

/-- The constants. -/
def rodataOffset : Nat := 0x4000
def rodataSize : Nat := 0x0
def rodata : Nat :=
  0x0

/-! The offsets of the tables in the image. -/


/-! The place of each function. -/

def as_if_bf16.offset : Nat := 0x3eb8
def as_if_bf16.size : Nat := 0x30
def as_if_mean_guard_leaf.offset : Nat := 0x3ee8
def as_if_mean_guard_leaf.size : Nat := 0x70
def as_if_try_scale_leaf.offset : Nat := 0x3f58
def as_if_try_scale_leaf.size : Nat := 0x98

end AsIf.AArch64.ImageLeaf
