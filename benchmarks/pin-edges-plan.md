# Which VPINSRW source operands matter?

This is a mechanism test after [both substitutions](pin-merge-plan.md)
improved the hot single-row dot. Two necessary observations for the
proposed explanation are a long chain **with either operand left
unchanged** and little benefit from changing either source on the
first iteration. The scheduler model predicts 44 cycles for one
iteration regardless of source. With 64 iterations it predicts about
1560 cycles for either remaining dependence and 744 with both gone.
These are llvm-mca predictions for znver5. They omit the caller, warm
state and row boundaries. No cycle count is a performance target.

Use the gate/up matrices and activation records at the same three
positions and seeds. Retain all 2304 rows. For widths 64, 128, 256,
512, 1024 and 2304, keep the first complete 64-column groups of
**each row**, including the corresponding Q8_0 activation prefix.
Use one hot matrix. The shorter widths are synthetic truncations.
Recompute every answer with the independent integer reference and
compare with the installed ggml dot at each width.

Each candidate is a new paired comparison against unchanged Clang
output, with identical wrapper code and alignment modulo 64. Change
the merge input in just the first or second VPINSRW to XMM2, or in
both instructions to each of the following registers.

* XMM2 holds zero from the preheader, as in PinMerge.
* XMM3 holds copies of 2^112. Its high halfword is finite nonzero
  binary16. This tests whether the zero value itself matters.
* XMM13 was freshly zeroed in the same loop. This tests whether the
  zero has to come from the preheader.

Check each relocatable object byte against the stock control before
symbol renaming, and check linked instructions and constant loads.
Use [the same host, flags, pairing protocol and exclusions](nv-q8-plan.md).
Every call returns all output bits. Flags are unobserved, traps masked.
Retain samples below the calibration target. Report any exclusions.

For a strong replication of the proposed mechanism require in **each**
layout and seed at 2304 columns that both one-edit median ratios are
within 10% of one, while all two-edit ratios have a lower bootstrap
endpoint above 1.5. At 64 columns require all median ratios within 10%
of one. The bands describe engineering significance on this host.
Crossing a band is evidence to investigate, not a statistical test.
Report intermediate lengths, the paired interval and regressions,
even if one condition fails. Do not pool blocks across layouts or
seeds, or infer throughput for a new prompt, instruction or CPU.
