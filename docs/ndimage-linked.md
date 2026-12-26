# Can a proved filter loop improve the call that uses it?

[Method](methodology.md) · [Earlier patch](ndimage-lines.md) · [Storage tests](line-visibility.md) · [Frozen plan](../benchmarks/ndimage-linked-plan.md) · [Receipts](../benchmarks/evidence/ndimage-linked.json)

A program computing structural similarity (SSIM) calls a filter several
times. Inside each filter a helper can average 16 lines side by side.
A [machine proof](machine-code.md#what-is-proved) says what that helper
does on complete groups. Users observe a similarity score. Between those
two are buffer allocation, border extension, the order of reads, leftover
lines, output conversion and the choice of which implementation to call.

This study follows the computation in both directions. On the way in,
which buffers may the caller change without affecting the answer? On the
way out, can we check that the implementation ran **during** a complete
application call and see what the application gained?

## The change to the caller

Fix SciPy 1.18.1, its binary64 rolling order and the nearest-even
environment. Replace the general iterator for a narrow class of
`uniform_filter1d` calls. Grouping lines leaves the arithmetic
order **within** each line unchanged. Each group uses consecutive
doubles at the same position along each of 16 lines. Build the border
in the packed representation. Handle incomplete groups one line at a time.

The [guard](../benchmarks/scipy_ndimage/capacity.h) requires matching
C-contiguous two- or three-dimensional binary32 images, native byte order,
alignment, a writable output, positive representable extents, a valid axis,
reflection, origin zero and a size $s$ of three, five or seven. Line
length $L$ must satisfy $s \le L$ and $L+s-1 \le 32000$. Start with
$\lfloor 32000/(L+s-1)\rfloor$ lines and round **up** to a multiple
of 16, clipping to the available lines. Otherwise use scalar traversal
with the original capacity.

There is a storage obligation. Accept the same base, or disjoint address
ranges with an owning output. Partial overlap can make a change of capacity
observable. Even disjoint pointers can describe two mappings of the same
file. [A constructed certificate](line-visibility.md#a-regression-in-a-real-call)
exposes that error in the earlier patch. The new guard avoids the external
destination in this example. It relies on flat address arithmetic and
ordinary NumPy allocation. It assumes an owned allocation has no hidden
alias under a second mapping. Even at the same base it requires distinct
destination pixels to refer to distinct storage cells. The guard does
not verify that premise. A test of pointer order between unrelated
array objects would itself require care under
[C §6.5.8](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=113).

Even finite inputs need care. With maximum finite float32 $M$ and
$q=2^{72}$, filtering $11q,27q,M,M,M$ can put the last binary64
quotient [two steps above $M$](review.md#arithmetic). The
[output copy](../benchmarks/scipy_ndimage/contiguous.h) handles the
finite range above $M$ explicitly, including the nearest-even overflow
midpoint `0x1.ffffffp+127` and its negative. The mathematical window
average alone cannot justify the range of the computed quotient.

### One page in two rows

A continuous range of virtual addresses can revisit a physical page.
The [in-place test](../benchmarks/scipy_ndimage/repeated_pages.py) maps
a temporary file into an isolated process. Each of 32 rows holds 1,024
binary32 words, exactly one 4 KiB page. Put a unit impulse at column 10
in the first and last rows and leave everything else at positive zero.
Run the horizontal size-five filter in place. Repeat with the last row
mapped to the first page of the file. The input words and virtual
strides are identical in the two trials. The test checks sharing by
writing in both directions before initializing the impulses.

Stock reads 31 rows, writes them, then reads row 31. In the repeated
layout this last read sees the already filtered row zero. The grouped
schedule takes both copies into the same visit of 32. At column 14,
four positions after the impulse, one pass gives `00000000` and two
give `3d23d70a`. The test computes the responses independently with
rational arithmetic, including the intermediate binary32 rounding.
Eight physical pixels differ, visible at sixteen logical positions.

| [Pinned images](../benchmarks/evidence/ndimage-linked-inputs.json) | Distinct pages | Repeated page |
| --- | --- | --- |
| Wheel and stock GCC and Clang, both layouts | All five give one pass | All five give two passes |
| Earlier and grouped GCC and Clang, both layouts | All eight give one pass | All eight give one pass |
| Checked Clang, both layouts | Both give one pass | Both give one pass |

Both checked images reported exactly the expected visit and two complete
groups. The visit trace says which code ran. It cannot tell whether two
addresses share storage. Even a perfect implementation of the
[model](#what-the-proofs-connect) can fail to preserve the stock result
outside its premises. We have no reason to assume SciPy promises a
particular answer on this layout.

Run this on x86-64 Linux with 4 KiB pages after the
[linked build](../benchmarks/ndimage-linked-plan.md). Use the same
pinned Python and extension images. No timing is involved.

```sh
PYTHONPATH=benchmarks OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
  .local/filter-env/bin/python -BO -m scipy_ndimage.repeated_pages
```

## What the proofs connect

| Question | Evidence | Limit |
| --- | --- | --- |
| Which physical word is this? | [`index_locate`, `copyIndex_eq`, `order_once` and `disjoint`](../AsIf/Machine/Lines/ContiguousLayout.lean) cover flattened addresses, adjacent and tiled copies, and byte separation for distinct pixels. | Storage identities and the relation between array metadata and addresses are assumptions. |
| Which lines are visited? | [`visits`, `split` and `cover`](../AsIf/Machine/Lines/ContiguousSchedule.lean) account for every visit, group and tail. `allocation` gives a tight bound of 4,096,000 bytes **per input buffer**. | Allocation must succeed. A full-size halo can cause a large increase over the original buffer. |
| What enters a group? | [`pack_at`](../AsIf/Machine/Lines/ContiguousCopy.lean) includes both reflected edges. [`Loaded.run_at`](../AsIf/Machine/Lines/ContiguousUniform.lean) includes the modeled scalar tail. | The model supplies the arithmetic and conversions. |
| Does that state meet the decoded helper's needs? | [`Ready.prepare`, `pre`, `completed`, `frame` and `post_at`](../AsIf/Machine/Lines/ContiguousHelper.lean) join the packed representation to [the callee contract](../AsIf/Machine/Lines/UniformGroups.lean). | Live descriptors, extents, permissions and separation include the **unprocessed tail**. |
| What leaves the call? | [`Ready.scatter_eq`](../AsIf/Machine/Lines/Contiguous.lean) uses the helper postcondition to reason about the output copy. `calls_eq` compares the modeled whole-image call to the scalar loop at its original capacity. `call_at` and `call_other` give results and the frame. | Exact scatter from the helper requires stores insensitive to the allowed NaN choice or non-NaN modeled results. The whole-image equality uses a fixed deterministic model. |

The proofs concern different boundaries. Matching a helper image does
not prove the compiled allocation, copy, scalar tail, guard, Python call
or consumer. The [earlier mutation results](machine-code.md#line-filters)
also retain unresolved heartbeat limits for arithmetic changes. Those
attempts count as unknown.

## Could the right code be present and never used?

Yes. The [builder](../benchmarks/scipy_ndimage/linked_build.py) makes
two layouts for each rebuilt extension. For the checked Clang arm the
[image reader](../benchmarks/scipy_ndimage/helper_image.py) matches
the 850-byte helper body to the [Lean image](../AsIf/X86/ImageNdimage.lean)
and checks the direct call in the linked caller. This comparison covers
the instructions, allowing a different placement in the shared object.
[Binding checks](../benchmarks/scipy_ndimage/bindings.py) verify the
selected Python extension, mapped files and native entries. The wheel
has a whole-file digest and entry checks. It has no helper proof.

Before each checked batch the [predictor](../benchmarks/scipy_ndimage/visits.py)
supplies the sequence of visits. The [native check](../benchmarks/scipy_ndimage/uniform_trace.h)
validates visits inside the call. The receipt counts helper invocations,
completed groups, scalar remainders and errors. A helper can be called
with **zero** complete groups. The other implementations have no such
counters. For all arms the [driver](../benchmarks/ndimage_linked.py)
checks the final result of every batch outside the timed loop.

[Four compiled caller changes](../benchmarks/scipy_ndimage/mutants.py)
retain the matching helper. They skip a short visit, admit an unsafe
destination, reflect the wrong pixel or shift the copy across a slice.
The preflight must detect each at execution. A build or inspection error
does not count. The [boundary suite](../benchmarks/scipy_ndimage/boundaries.py)
also checks mixed exponents, strides, capacities and overlapping views
with a rolling reference. The [preflight](../benchmarks/scipy_ndimage/preflight.py)
compares each public call with the wheel before timing, including the
entire SSIM map. The [workload check](../benchmarks/scipy_ndimage/scenes.py)
also verifies the scalar against the cropped map, and for labeling checks
the foreground, component count and every identifier. The [unit tests](../benchmarks/test_filter_scenes.py)
exercise the expected counts and encodings. These are finite input sets.

## A rejected measurement

The [first measurement program](../benchmarks/ndimage-linked-plan.md#amendment-before-the-one-further-attempt)
recorded an inconsistent timestamp on CPU 14 at part 25. The UTC
start plus the monotonic elapsed interval projected an end roughly
one millisecond into the next second. The final UTC read gave the
preceding second. We keep the [completed session](../benchmarks/evidence/ndimage-linked-refused-11.tar.gz)
and the [interrupted session](../benchmarks/evidence/ndimage-linked-refused-14.tar.gz).
Neither supplies a timing estimate. Replay the rejection with
`python3 -BO benchmarks/ndimage_refusal.py`.

The amended program records the final UTC nanoseconds explicitly,
derives the calendar second from that reading and checks both against
the elapsed time. The [test](../benchmarks/test_row_activity.py)
supplies a stale implicit clock reading at a second boundary. That can
explain the symptom without establishing what caused this failure.
The [comparison rules](../benchmarks/paired-protocol.md) stayed in force.

## What reaches the application?

[Two sessions](../benchmarks/paired-protocol.md) on separate logical
CPUs of one Ryzen 9 9950X cover the [same 83 comparisons](../benchmarks/scipy_ndimage/plan.py).
The timer includes repeated Python calls, intermediate arrays and the
checked arm's visit instrumentation. It excludes selecting the extension
and checking the final result. The ratio is baseline time divided by
candidate time, so a value above one favors the candidate. For a gain,
all twelve within-cell lower endpoints must exceed one with no short
or drifting cell. The symmetric test classifies losses. No averaging
over seeds, layouts or CPUs rescues a failed comparison.

The [primary question](../benchmarks/ndimage-linked-plan.md) is whether
the checked call improves **complete SSIM**, individually on each of
two photographs, against the release wheel **and** both stock rebuilds.
The second is the same comparison for local thresholding followed by
four-connected component labeling. A gain on the filter alone cannot
answer either. The [scene definitions](../benchmarks/scipy_ndimage/scenes.py)
and [input, output and build digests](../benchmarks/evidence/ndimage-linked-inputs.json)
identify the samples.

### Application results

The checked extension beat all three stock baselines for **both complete
SSIM calls** and for **thresholding with labeling**. Against the wheel,
the SSIM ratios were 2.783–2.888× on `camera` and 1.941–2.039× on
`coins`. The ratio for filtering the disks alone was 1.263–1.338×.
Adding the threshold and labeling reduced it to 1.140–1.175×. The
[earlier experimental patch](#comparison-with-the-earlier-patch) was
faster than this extension on every main scene.

The [CPU 11](../benchmarks/evidence/ndimage-linked-11.tar.gz) and
[CPU 14](../benchmarks/evidence/ndimage-linked-14.tar.gz) archives
contain 29,880 accepted pairs across 996 cells. CPU 14 had two
[contention exclusions](../benchmarks/paired-protocol.md) in part 30.
All other parts succeeded on the first attempt. In the measured batches
the checked arm recorded 2,648,040 helper entries and 4,266,360 complete
groups. The [reader](../benchmarks/ndimage_linked_evidence.py) checks
the counters against the expected visits.

In all four [tables](../benchmarks/study_tables.py) the ratios span
the twelve paired medians. **A** marks an advantage, **L** a loss and
**I** an inconclusive result, using the unrounded intervals. The last
two columns below give the range of absolute medians per Python call
in the wheel comparison. The two arms of a pair share the input,
repetition count and warmup protocol. Dividing opposite endpoints
would discard that pairing.

| Call | Wheel | Stock Clang | Stock GCC | Wheel µs | Checked µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| `chart` | 2.169–2.293 A | 2.211–2.317 A | 2.199–2.276 A | 9,505.57–9,896.19 | 4,188.32–4,399.34 |
| `spots` | 1.263–1.338 A | 1.281–1.376 A | 1.274–1.357 A | 11,040.84–11,508.05 | 8,342.36–8,976.21 |
| `label` | 1.140–1.175 A | 1.136–1.181 A | 1.135–1.170 A | 18,637.71–18,907.45 | 15,911.18–16,445.67 |
| `ssimcamera` | 2.783–2.888 A | 2.761–2.844 A | 2.811–2.866 A | 8,475.80–9,197.16 | 3,045.98–3,205.77 |
| `ssimcoins` | 1.941–2.039 A | 1.980–2.073 A | 1.951–2.034 A | 2,775.99–2,943.70 | 1,411.06–1,458.55 |
| `camera` | 3.140–3.224 A | 3.154–3.194 A | 3.150–3.218 A | 1,596.07–1,635.86 | 501.93–512.56 |
| `coins` | 2.115–2.168 A | 2.170–2.198 A | 2.121–2.161 A | 503.04–508.24 | 233.06–238.95 |
| `short15` | 0.670–0.677 L | 0.671–0.682 L | 0.669–0.681 L | 3.40–3.47 | 5.05–5.18 |
| `tail17` | 0.978–0.985 L | 0.980–0.999 I | 0.974–0.989 L | 3.62–3.71 | 3.69–3.79 |
| `fit` | 1.054–1.065 A | 1.046–1.107 A | 1.049–1.065 A | 561.88–567.96 | 529.16–538.21 |
| `fallback` | 0.959–0.964 L | 0.996–1.003 I | 0.958–0.964 L | 559.16–565.18 | 581.60–588.06 |
| `small64` | 1.037–1.049 A | 1.038–1.061 A | 1.030–1.049 A | 6.35–6.45 | 6.06–6.18 |
| `rgb` | 1.103–1.118 A | 1.081–1.114 A | 1.077–1.120 A | 317.64–321.84 | 285.35–291.48 |
| `minimum` | 0.528–0.552 L | 0.996–1.003 I | 0.516–0.568 L | 6.71–6.91 | 12.48–12.78 |

The CPU 11 and CPU 14 runs use the same build set. The three seeds
vary noise in SSIM. For the two plain photographs they vary the order
and staged copies, leaving the pixels unchanged. Of the 360 pairs
against the wheel for `ssimcoins`, one went the other way. Across the
full study, 42 candidate batches fell below the calibration target,
all on the two plain photographs. No baseline batches did. No cell
crossed the [short or drift limits](../benchmarks/paired-protocol.md).
Use [the report](#replay) for block losses and ties, endpoints, times
split by order and early versus late blocks. The intervals describe
individual cells. They give no joint coverage guarantee.

**Where the checked build loses.** With 15 lines the helper executes
but cannot fill a group. At 17 lines the wheel still wins. Moving
from the last length that fits to the next switches the checked build
to fallback and the wheel comparison to a loss. Even `minimum`,
which never calls the uniform helper, loses to the wheel. For that
operation comparison with stock Clang is inconclusive. Build effects
can dominate a small call.

### Comparison with the earlier patch

First remove the checks and compare the new copy loop with **the
same compiler** on stock source and on the earlier patch. The new
copy beats stock and loses to the earlier patch in every entry.
The loss persists without the visit checks.

| New copy | Stock Clang | Stock GCC | Earlier Clang | Earlier GCC |
| --- | ---: | ---: | ---: | ---: |
| `chart` | 2.226–2.336 A | 1.890–2.017 A | 0.776–0.795 L | 0.663–0.709 L |
| `spots` | 1.308–1.373 A | 1.077–1.169 A | 0.777–0.811 L | 0.680–0.720 L |
| `label` | 1.168–1.218 A | 1.051–1.103 A | 0.899–0.917 L | 0.811–0.857 L |
| `ssimcamera` | 2.837–2.891 A | 2.477–2.578 A | 0.793–0.854 L | 0.743–0.777 L |
| `ssimcoins` | 1.981–2.052 A | 1.754–1.848 A | 0.767–0.787 L | 0.716–0.746 L |

Now compare the checked Clang implementation with the new uninstrumented
copy and with the earlier patch under each compiler. It loses to the
earlier patch under both compilers. Every comparison with the
uninstrumented Clang specialization is inconclusive. The builds also
differ in code placement. These comparisons cannot price the checks
alone.

| Checked | New Clang | New GCC | Earlier Clang | Earlier GCC |
| --- | ---: | ---: | ---: | ---: |
| `chart` | 0.979–1.012 I | 1.123–1.194 A | 0.760–0.786 L | 0.791–0.822 L |
| `spots` | 0.949–1.011 I | 1.071–1.195 A | 0.759–0.812 L | 0.783–0.831 L |
| `label` | 0.953–1.004 I | 1.043–1.106 A | 0.865–0.912 L | 0.881–0.909 L |
| `ssimcamera` | 0.981–1.015 I | 1.119–1.141 A | 0.790–0.840 L | 0.826–0.874 L |
| `ssimcoins` | 0.978–1.000 I | 1.086–1.109 A | 0.763–0.781 L | 0.791–0.813 L |

Finally substitute a freshly staged, byte-identical stock Clang copy on
`spots`. The control was inconclusive, with a median range of
0.98614–1.00440×. It did not trip the prespecified veto. This check
cannot rule out all effects of code layout.

| Control | Stock Clang vs copy |
| --- | ---: |
| `spots` | 0.986–1.004 I |

The tradeoff is concrete. The earlier patch has a [counterexample on
overlapping storage](line-visibility.md), outside the timing matrix.
The checked implementation narrows eligibility and checks where the
work ran. It remains slower than that patch on the inputs both handled
correctly.

These results apply to the fixed photographs and generated workloads,
one thread, one processor model and the recorded build flags. Changing
the summation algorithm, compiler, memory layout or number of threads
would require new checks. The [earlier work](ndimage-lines.md#prior-art)
discusses tiling in other systems. Here the added evidence is the
connection between an observable read order, a specific callee contract
and a measured consumer.

## Replay

Read the [two archives](../benchmarks/evidence/ndimage-linked.json)
and check the four tables with `python3 -BO benchmarks/study_tables.py filters`.
Run `python3 -BO benchmarks/ndimage_linked_evidence.py` with
`--report` for every decision and `--show` for each cell. See the
[build and collection procedure](../benchmarks/ndimage-linked-plan.md#reproduction)
for the exact environment. Run `"$py" -BO benchmarks/line_codes.py --save`
on the clean acquisition revision with those builds for the separate
[mapped-file experiment](line-visibility.md).
