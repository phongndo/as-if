/-! Written by `tools/image64.py` from `kernels/ndimage_image/library.c` and the file
that it includes. Do not edit.

The machine code of the image for macOS on Apple silicon. An offset counts from the address
where the image is loaded. `text` holds all code as one number, with the byte at `textOffset` in
the lowest 8 bits, and `rodata` holds the constants in the same way. `tools/image64.py check`
compares both with the library, on disk and in memory. -/

namespace AsIf.AArch64.ImageNdimage

/-- All code, with the padding between the functions and 16 bytes or more behind the last one. -/
def textOffset : Nat := 0x3de4
def textSize : Nat := 0x21c
def text : Nat :=
  0xd4200000d4200000d4200000d420000017ffff9754fffb01f10004a5910202109102023191020021ad3fc4326e60fe114e71d6106e60fcf24ef4d6514e71d4e74ef3d631ad7fd233ad414a11ad3ec8316e60fcd24e72d4c64ef4d6526e60fcb14e71d4a54ef3d631ad7ed233ad404a11ad3dc8316e60fc924e72d4844ef4d6526e60fc714e71d4634ef3d631ad7dd233ad7f4a11ad3cc8316e60fc524e72d4424ef4d6526e60fc314e71d4214ef3d631ad7cd233ad7e4a11d1000465aa0c03e1aa0e03f1aa0f03f054fff8abf100087fad034a116e60fe126e60fcf1ad024a116e60fcd26e60fcb1ad014a116e60fc926e60fc71ad004a116e60fc526e60fc318b100d109b107d306f00e4106f00e4076f00e4066f00e4056f00e4046f00e4036f00e4021400000854fffe41f1000421910202314e72d6104e71d4e7ad414a314e72d4c64e71d4a5ad404a314e72d4844e71d463ad7f4a314e72d4424e71d421ad7e4a316f00e4106f00e4076f00e4066f00e4056f00e4046f00e403aa0403e16f00e402aa0a03f15400034bf100049f6f00e401aa1103e054fffc6ceb02023faa0003f08b0b01ef8b0b01ce8b0d018c8b0b014a9100401114000009528002118b041d4f9101c1ced379e12d9103c10cd379e16b910101ca4e0804009e6200808b0c01298b090149a942302af9400829f94000288b0a010b8b080128a9422809f9400808f940000ed2800010d65f03c0d28000005400006af100405f

/-- The constants. -/
def rodataOffset : Nat := 0x4000
def rodataSize : Nat := 0x0
def rodata : Nat :=
  0x0

/-! The offsets of the tables in the image. -/


/-! The place of each function. -/

def uniform_filter_groups.offset : Nat := 0x3de4
def uniform_filter_groups.size : Nat := 0x20c

end AsIf.AArch64.ImageNdimage
