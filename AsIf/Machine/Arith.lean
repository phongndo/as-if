import AsIf.Machine.ArithWord
import AsIf.Machine.ArithSum
import AsIf.Machine.ArithWide
import AsIf.Machine.ArithTrunc

/-!
The library of rewrite rules from the idioms of compiled code to the operations of
`AsIf.Math64.Source`. With this import `machine_goal` uses them.

For the other side of the goal use
`simp only [asif_m64_nearest, asif_m64_halves, machine_wide, machine_simp]` with the names of the
source functions. A 128-bit argument of the source is `wide h l` there. Both sides then have these
forms:
* `shlHi h l n` and `l <<< n` for the halves of `wide h l <<< n`, and `h >>> n` and
  `shrLo h l n` for those of `wide h l >>> n`. The machine has `n % 128`: use `amount_lt` or
  `amount_lt32` with the test that bounds the amount, and `toNat_mod_64` for one word;
* `borrowOut h h' (BitVec.ult l l')` for a comparison of two pairs, `carryOut` for a carry;
* `mulhu x y` and `x * y` for the halves of a product.

These need a proof that `simp` cannot find, so they are not in the sets: `clz64_up`, `lo_clz64` and
`clz64_xor` (the argument is not zero), `sext_small`, `shlHi_of` and `shrLo_of` (a 128-bit shift
whose amounts have names), `sub_mul_div` when the quotient has a name (`exact sub_mul_div x 3#64`),
`mulhu_toNat`, `carryOut_comm`, `magic` (division by another constant).
-/
