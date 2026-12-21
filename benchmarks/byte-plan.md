# Byte lookup and raw-weight streams

## Exploratory screen

Use z, CPU 14, sibling 30, and the [fixed Q8 inputs and
contracts](nv-q8-plan.md). Screen seed 11 on the up projection, one
copy and 64 separately backed copies. Use the common exploratory
timer with nine paired blocks per configuration. Shuffle comparison
order with seed 423633 plus the number of copies. Check all rows,
both orders, rotated matrices with a decoy layout, both physical
captures, both widths and the 12 cancellation controls before timing.
No timing result from this screen is confirmatory.

Start at `267e651f`. Use Clang 23 and GCC 16, the original flags and
64-byte function alignment for new entries. The pilot shared object
has SHA-256
`8dad0c9c3b8399bad120a2643f6c39caee79e903f87500c695256480bc008a60`.
Keep both parts of the screen separate.

* For the 16-row packed layout compare ordinary Clang and GCC against
  an explicit byte permute and each other within each result order.
  Also pair the Clang plugin with ordinary Clang and explicit
  intrinsics. Packing is outside the clock and activation preparation
  is inside. Inspect both emitted loops. Elimination of the AND mask
  might lose to the cheaper local shuffle.
* With raw weights and the eight-lane order, compare the four-row
  grouped decoder against the row dispatcher and matrix loops with
  one to four independent rows. Test prefetching the next or second
  following four-row tile into L1, with either one to three contiguous
  hints per 144 bytes or a hint per row. For GCC also try L2 and L3
  hints at the two and three line densities. Repeat on the current
  tile when lookahead would exceed the buffer. These are hints only.
  A gain would warrant direct comparison against the best row and
  matrix results for both reused and streamed weights. A timing
  difference alone cannot establish the hardware cause.

Report screening losses with gains. Any selected variant requires a
new matched run with fresh paired blocks and both object layouts.
