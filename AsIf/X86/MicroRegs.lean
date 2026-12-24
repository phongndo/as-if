import AsIf.Machine.Basic

/-!
Register numbers of the x86-64 decoder `AsIf.X86.Micro` in the register file of `AsIf.Machine`.

| Numbers | Contents |
|---|---|
| 0 to 15 | general registers in the order of ModR/M: `rax rcx rdx rbx rsp rbp rsi rdi r8` to `r15` |
| 16 to 79 | `16 + 4*i + j` is the 64-bit lane `j` of `ymm i`, for `j = 0..3` |
| 80 to 84 | the flags CF, ZF, SF, OF, PF as 0 or 1, or any word where the manual says undefined |
| 112 to 119 | temporaries of one instruction. No instruction reads one that it did not write |

The binary32 number of `xmm i` is in the low half of lane 0.
-/

namespace AsIf.X86.Micro

open AsIf.Math64

abbrev rax : Nat := 0
abbrev rcx : Nat := 1
abbrev rdx : Nat := 2
abbrev rbx : Nat := 3
abbrev rsp : Nat := 4
abbrev rbp : Nat := 5
abbrev rsi : Nat := 6
abbrev rdi : Nat := 7

/-- The 64-bit lane `j` of `ymm i`. -/
abbrev lane (i j : Nat) : Nat := 16 + 4 * i + j

abbrev cf : Nat := 80
abbrev zf : Nat := 81
abbrev sf : Nat := 82
abbrev of : Nat := 83
abbrev pf : Nat := 84

/-- Temporaries. `t0` is the result, `t1` and `t2` are operands from memory. -/
abbrev t0 : Nat := 112
abbrev t1 : Nat := 113
abbrev t2 : Nat := 114
abbrev t3 : Nat := 115
abbrev t4 : Nat := 116

/-- MXCSR rounds to nearest even (bits 13 and 14), keeps subnormal results (FZ, bit 15) and
operands (DAZ, bit 6), and masks all six exceptions (bits 7 to 12). The sticky bits 0 to 5 are
free. SDM volume 1, section 10.2.3. -/
def mode (c : W64) : Bool := c &&& 0xffc0#64 == 0x1f80#64

end AsIf.X86.Micro
