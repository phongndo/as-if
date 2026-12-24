import AsIf.Machine.ArithTable
import AsIf.Machine.Config
import AsIf.Math64.Source.Atan2f
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.Cbrt
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.HyperSide
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Source.LogCore
import AsIf.Math64.Source.TrigCore
import AsIf.Math64.Source.TrigReduce

/-!
The ten tables of the binary64 library in the constants of both images. Each theorem is one check by
the kernel that the bytes from the offset on are the numbers of the list in `AsIf.Math64.Source`.
For a single read, with `h : (lo j).toNat < 128`:
`rw [X64.exp2Table.read (lo j) 1#32 (by word_nat) h]` turns
`X64.rodata.get 8 (up (lo j) <<< 4 + 0xba38#64)` into `get (get ASIF_M64_EXP2 (lo j)) 1#32`.
`has` in place of `read` proves that the address is inside of the constants.
-/

namespace AsIf.Machine

open AsIf.Math64

set_option maxRecDepth 100000

theorem X64.atanTurnTable : Rows X64.rodata 0x9420 4 2 ASIF_M64_ATAN_TURN := by decide +kernel
theorem X64.atanTable : Rows X64.rodata 0x9460 129 2 ASIF_M64_ATAN := by decide +kernel
theorem X64.ln2Table : Flat X64.rodata 0x9c70 8 ASIF_M64_LN2 := by decide +kernel
theorem X64.lnCellsTable : Rows X64.rodata 0x9cb0 128 3 ASIF_M64_LN_CELLS := by decide +kernel
theorem X64.atan2BaseTable : Flat X64.rodata 0xa8b0 20 ASIF_M64_ATAN2_BASE := by decide +kernel
theorem X64.cbrtScaleTable : Flat X64.rodata 0xa950 3 ASIF_M64_CBRT_SCALE := by decide +kernel
theorem X64.sineTable : Rows X64.rodata 0xa970 257 2 ASIF_M64_SINE := by decide +kernel
theorem X64.twoOverPiTable : Flat X64.rodata 0xb980 21 ASIF_M64_TWO_OVER_PI := by decide +kernel
theorem X64.exp2Table : Rows X64.rodata 0xba30 128 2 ASIF_M64_EXP2 := by decide +kernel
theorem X64.lnTable : Rows X64.rodata 0xc230 33 5 ASIF_M64_LN := by decide +kernel

theorem A64.atanTurnTable : Rows A64.rodata 0x8cd8 4 2 ASIF_M64_ATAN_TURN := by decide +kernel
theorem A64.atanTable : Rows A64.rodata 0x8d18 129 2 ASIF_M64_ATAN := by decide +kernel
theorem A64.ln2Table : Flat A64.rodata 0x9528 8 ASIF_M64_LN2 := by decide +kernel
theorem A64.lnCellsTable : Rows A64.rodata 0x9568 128 3 ASIF_M64_LN_CELLS := by decide +kernel
theorem A64.atan2BaseTable : Flat A64.rodata 0xa168 20 ASIF_M64_ATAN2_BASE := by decide +kernel
theorem A64.cbrtScaleTable : Flat A64.rodata 0xa208 3 ASIF_M64_CBRT_SCALE := by decide +kernel
theorem A64.sineTable : Rows A64.rodata 0xa220 257 2 ASIF_M64_SINE := by decide +kernel
theorem A64.twoOverPiTable : Flat A64.rodata 0xb230 21 ASIF_M64_TWO_OVER_PI := by decide +kernel
theorem A64.exp2Table : Rows A64.rodata 0xb2d8 128 2 ASIF_M64_EXP2 := by decide +kernel
theorem A64.lnTable : Rows A64.rodata 0xbad8 33 5 ASIF_M64_LN := by decide +kernel

end AsIf.Machine
