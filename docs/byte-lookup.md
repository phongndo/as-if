# Replacing a masked byte shuffle with one permute

A packed [Inkling expert dot](inkling-dot.md) decodes nibbles with
a repeated table. On Zen 5, an opt-in compiler pass can remove each mask and
replace its shuffle by a full-width byte permute. On reused gate/up
weights in the eight-lane order the stock Clang to plugin time ratio
was 1.038–1.052×. Both arms were still speeding up. Streaming the same
projection gave 1.004–1.007×. The plugin showed no advantage over
handwritten intrinsics. Other CPUs are untested.

The replacement itself is known. A [Stack Overflow answer](https://stackoverflow.com/a/53823757)
notes that VPERMB ignores the high bits of the selector while PSHUFB zeroes
the byte if the high bit is set, so only PSHUFB needs the mask. It also says
to repeat the table for wider vectors. This page adds an exact test for when
one table suffices, with a Lean proof and a compiler pass.

## Which shuffles qualify?

At width `N` in {16,32,64} bytes, VPSHUFB returns zero when control
bit 7 is set. Otherwise bits 0 through 3 select a byte in the same
16-byte lane as the destination. VPERMB uses the control modulo `N`
to index one table. It cannot distinguish two controls that differ
only in the high bit.

Take an unpredicated shuffle with a literal table and an independently
variable input byte per output. Before the shuffle each control may
pass through a sequence of AND, OR or XOR operations with literal
bytes that can differ by position. Ask if **one** new literal and
one VPERMB on the original bytes suffice.

1. For each destination evaluate controls 0 through 15, then 128
   through 143. None of the bitwise operations carries into another
   bit. Bits 4 through 6 can never affect the answer.
2. At each low nibble, all destinations and both high-bit values
   must agree. A disagreement gives the same raw permute index two
   different required outputs. In particular, changing position can
   reveal a difference between the original 16-byte tables.
3. If they agree, repeat the sixteen answers across the new table.
   Every input maps to its answer. Every table index is reachable,
   so the table is unique.

[`ByteLookup.exists_iff` and `unique`](../AsIf/X86/ByteLookup.lean)
prove necessity and sufficiency for defined bytes. With `x & 15` the
original table must repeat and can be reused unchanged. With bare
`x` the only possible table is all zero. For example, with a
nonzero entry at index zero, controls 0 and 128 collide.

### Compiler boundary

The [LLVM 23 plugin](../llvm/ByteLookup.cpp) checks x86-64 and
explicit VBMI, BW and F features, plus VL for narrow vectors. Its
O3 hook considers up to three single-use literal operations and can
take a shorter suffix. A freeze is a boundary. The replacement freezes
the remaining input once. For undefined or poison inputs the intended
argument is refinement, separate from the defined-byte theorem. See
the [LLVM freeze semantics](https://llvm.org/docs/LangRef.html#freeze-instruction).
No full LLVM refinement proof or general cost model is claimed.

[Portable checks](../tests/llvm/byte_lookup.py) use all 256 controls
at each position to predict the result independently of the 32 probes.
Of 864 programs, 434 qualify. There are separate guard tests, including
shared controls, feature reversals, operand attributes, disjoint OR,
metadata and bundles. On z the native test checked 8,257,536 output
bytes in each build. These are lane tests. They do not enumerate
arbitrary vectors or LLVM programs. Corruption tests change the
selected input, output or lookup. Clang can infer attributes such as
`mustprogress` that `opt` output does not show. The checks therefore also
compile the actual kernel with Clang, include O2 and disabled VBMI controls,
and inspect both linked layouts.

The [reason for the mask](https://stackoverflow.com/questions/72978401/why-is-masking-needed-before-using-a-pshufb-shuffle-as-a-lookup-table-for-nibble)
is also known. From reading its source, LLVM 23.1.5
[simplifies PSHUFB controls](https://www.llvm.org/docs/doxygen/X86InstCombineIntrinsic_8cpp_source.html)
by demanded bits but keeps bit 7, so it retains the mask. No rewrite from a
masked variable PSHUFB to VPERMB was found there. The 32-probe criterion is
elementary. It was not found elsewhere, and its priority is unresolved.

## Paired measurement

The [plan](../benchmarks/byte-plan.md) and
[driver](../benchmarks/nv_byte.py) were frozen at `0a7d70dc`.
The [same CPU setup and raw output contracts](inkling-dot.md#what-was-faster)
apply. Both sides use the same packed weight records, 16 rows per
tile and per-call activation preparation. “Eight” and “four” below
name the [accumulation orders](inkling-dot.md#arithmetic-contract),
with eight or four accumulators per output. Packing is excluded.
A stream reads 64 separately backed copies of one matrix. These
are kernel costs on the 9950X, independent of model routing.

In both orders the linked loop changes sixteen VPAND and sixteen
VPSHUFB to sixteen VPERMB. The sixteen VPDPBUSD and either sixteen
or four FMAs remain. No weight reads are eliminated. The plugin
and the Clang intrinsic control match in the inspected code,
relocations and constant sections. GCC uses explicit intrinsics
as a separate comparison.

For each row below the ratios are the range of six paired medians
(baseline time over candidate time) over three inputs and two link orders,
each with 30 blocks. The last column gives the outer limits of the six
separate bootstrap intervals. Only the first row is primary.

| Projection and order | Comparison | Ratio | Range of per-cell intervals |
|---|---|---:|---:|
| Gate/up reused, eight | Clang to plugin | 1.0381–1.0519 | 1.0327–1.0639 |
| Gate/up reused, eight | Manual Clang to plugin | 0.9976–1.0010 | 0.9939–1.0031 |
| Gate/up reused, eight | Manual GCC to plugin | 0.9996–1.0041 | 0.9959–1.0083 |
| Gate/up reused, eight | GCC to manual GCC | 1.0291–1.0344 | 1.0254–1.0372 |
| Gate/up streamed, eight | Clang to plugin | 1.0037–1.0070 | 0.9997–1.0097 |
| Gate/up streamed, eight | GCC to manual GCC | 0.9776–1.0053 | 0.9502–1.0082 |
| Down reused, eight | Clang to plugin | 1.0236–1.0511 | 1.0164–1.0619 |
| Down streamed, eight | Clang to plugin | 1.0101–1.0179 | 0.9983–1.0257 |
| Gate/up reused, four | Clang to plugin | 1.0039–1.0113 | 1.0026–1.0164 |
| Down reused, four | Clang to plugin | 1.0129–1.0215 | 1.0101–1.0246 |

The primary times were 38.29–40.03 µs versus 36.43–38.22 µs.
**Both arms were still speeding up.** Each fell from about 47 to 33 µs over
the 30 blocks. The ratio was 1.045–1.062 in the first ten blocks and
1.020–1.040 in the last ten. No stable interval was established.
The [first](../benchmarks/evidence/nvb.tar.gz) and
[reversed](../benchmarks/evidence/nvb-alt.tar.gz) layouts leave the
cause of the drift unresolved. The plugin itself took 32.28–32.83 µs in
the separate identical-code control.
Four of 180 primary blocks lost. After calibration, 222 of the 360
primary arm times and 430 of 8,640 overall were below the 0.5 ms target
(minimum 386,868 ns overall). All are retained. The original reversed
layout exceeded the 1% scheduler wait limit in its last window.
Its complete replacement passed the same checks. There is no advantage over
handwritten intrinsics.

## A separate unresolved prefetch experiment

The [raw four-row loop](../kernels/x86_64/nv_q8_stream.h) consumes
144 bytes per column group across four rows. It hints a contiguous
stream two tiles ahead, or the current tile when fewer than twelve
rows remain. The trial did not alter the accumulation order.

[`StreamHint.range`](../AsIf/X86/StreamHint.lean) gives the exact
range for two offsets 0 and `b` per 144 bytes to name **strictly
increasing** 64-byte lines at every alignment, including the gap
to the next pair. It is 64 through 80. At offset 64 on aligned input,
each four iterations name the first eight of nine lines. No fixed
pair covers them all. [`StreamCover`](../AsIf/X86/StreamCover.lean)
proves coverage without repeats within one target tile visit at
arbitrary alignment. Add offset 128 when the address modulo 64 is
at least 48 or the group is last. Add 143 for a final phase above 48.
The last two tiles can be visited again. The proof concerns addresses,
independent of cache policy. See also [Mowry, Lam and Gupta on compiler
prefetching](https://suif.stanford.edu/papers/mowry92/tech.html).

[Linked controls](../benchmarks/nv_probe.py) replace both hints or
just the second with equal-length NOPs, change one register field
to select the current tile, or change only the second displacement.
A separate build uses GCC's [automatic prefetch option](https://gcc.gnu.org/onlinedocs/gcc/Optimize-Options.html#index-fprefetch-loop-arrays).
[Address tests](../tests/inference/inkling/test_hints.py) and synthetic
output comparisons passed. All three long timing attempts failed
the predeclared per-CPU counter check. **No stream prefetch timing is
accepted.** The exploratory screen remains a hypothesis. A follow-up
should predeclare shorter sessions preserving both layouts, the full
schedule and the activity limits. The [evidence reader](../benchmarks/nv_q8_evidence.py)
rechecks the exclusions.
