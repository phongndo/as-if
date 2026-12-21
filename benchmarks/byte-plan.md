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

## Selection and confirmation

The exploratory gate/up screen at `bf936d15` motivated two separate
questions. For the eight-lane result, the plugin gave about 1.05×
on a reused matrix and almost no change on the stream. It was close
to explicit intrinsics. On raw weights the grouped GCC loop went
from about 152 to 77 µs per streamed matrix with two L1 hints each
iteration, one tile of work between issue and use. It slowed by
about 1% on repeated use. A single hint saved little. A third hint
had no clear advantage. The best raw stream control without hints
was a matrix loop processing one row at a time with shared activation
preparation. Two or three rows could be worse than four.

Use fresh blocks, both projections, all three fixed inputs and two
opposite link orders for the following studies. Follow the same
[machine, numerical setup and protocol](nv-q8-plan.md) including the
CPU-activity, scheduler and tick gates. Use 30 pairs per comparison
and seed after calibration at 0.5 ms and warmup, deterministic order
randomization per block, and 10,000 paired bootstrap draws. Report
ratios of baseline time over candidate time. Require all six individual
95% lower endpoints above one for a primary win. Show slowdowns and
mixed results. These are conditional timings on z. Tests share hardware
and inputs. No simultaneous confidence or production-traffic inference.

Build using [nv_byte.mk](nv_byte.mk), Clang 23.1.5 and GCC 16.2,
`-O3 -fPIC -march=znver5 -fno-fast-math -ffp-contract=off -fno-lto`
and `-falign-functions=64` for the new routines. Use the original
ggml dispatcher, packing routine and out-of-line repetition timer.
Check both linked libraries per study including each timed entry
against generated weights and activations and the cancellation
fixtures, then against both physical captures and the independent
integer oracle. Require `nvfp4-direct`, `byte-lookup-llvm` and
`byte-lookup-native`. Check decoy layouts, rotated matrices,
prefilled output complements and input identities again during timing.
The inclusion of an unmeasured utility in a shared object does not
add its work to an individual call.

### Packed byte lookup

The primary comparison for `nvb` is `c_stock8` versus `c_auto8`
on reused gate/up. Use identical inputs in the prepacked format.
Both prepare the activation and use the same number and ordering
of VNNI updates and fused accumulations. Only the candidate compile
invokes the plugin. Check the linked counts and compare the unlinked
code, relocation records and constant sections against a direct
intrinsic implementation. The equal-code pair tests layout sensitivity.

Pair stock Clang against the plugin and stock GCC against manual
intrinsics for each result order and each working set. On reused
matrices only, time manual Clang versus the plugin and manual GCC
versus the plugin, again within each result order.

### Raw matrix and prefetch

The primary comparison for `nvh` is `g_grouped` versus `g_stream`
on streamed gate/up with all 64 copies. The candidate hints offsets
0 and 64 at a stride of 144 bytes into the tile two ahead, using the
current tile for the two trailing tiles. Both use the same four-row
arithmetic on the raw matrix. Validate address generation separately
with an instrumented build, including all unaligned phases, and
[check](nv_probe.py) the linked numerical loop and wrapper bytes in
both layouts, including PC-relative displacements and failure edges.

Time these controls on both projections and working sets.

* Pair `g_stream` against GCC grouped, single row with shared activation
  preparation, per-row dispatch through `g_interleave` and installed ggml.
  Use the same pointer layout for all four comparisons. Also compare
  `g_stream` against `g_auto`, the grouped routine with GCC's
  `-fprefetch-loop-arrays` enabled. Before timing, this emitted one
  `prefetchw` in the outer loop. Check the resulting code. Compare the
  corresponding Clang grouped and streaming builds separately.
* Pair `g_stream` against two equal-length controls. `g_nop` replaces
  both hints with NOPs. `g_here` changes one register field in the
  conditional move. It retains the zero offset even when a future tile
  exists. Neither edits the arithmetic.
* Compare `g_stream` to `g_three`, which adds a third hint at 128,
  and `g_cover`, which targets each intersecting 64-byte line once per
  target tile visit. The latter includes the branching and address
  computations needed for misalignment and partial groups. Neither
  alternative is required to be an equal-length edit.
* Measure `g_stream` against the packed `c_auto8` to quantify the
  remaining cost relative to a different layout. Exclude packing
  and do not count this as a same-interface improvement.

Only for streamed gate/up, compare `g_stream` against `g_first` (second
hint replaced by a same-length NOP) and eight single-byte edits to
the second hint's displacement. Use 0, 16, 32, 48, 80, 96, 112 and 127.
The aligned 144-byte stride cycles through four phases. The aligned
pair at 64 names eight out of nine consecutive lines. A displacement
of zero repeats the same hint twice. All offsets are within each
144-byte span. These comparisons distinguish work per instruction
from the effect of the addresses. Timing alone cannot identify a
prefetch engine, memory level or miss count.
