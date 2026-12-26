# What can an image reveal about buffering?

[Method](methodology.md) · [Original experiment](ndimage-lines.md) · [Linked comparison](ndimage-linked.md) · [Evidence](../benchmarks/evidence/ndimage-line-codes.json)

Write the output of a horizontal filter **one row ahead** of its input in
the same storage. The second row can read its original pixels or the first
row's output. The difference depends on when the filter fills its buffer.
Can a test see every change in buffering that matters to a caller?

In the [snapshot model](#which-reorderings-preserve-every-call) the answer
is yes. The exact number of experiments depends on what we can put into
a test and what we know before we run it.

| Question about $n \ge 2$ shifted rows | One experiment | Minimum worst-case count |
| --- | --- | --- |
| Is this the expected partition? | Put one mark in an otherwise blank image. Ask if that output row is blank. | [$n-1$](../AsIf/Optimizations/LineQueries.lean) |
| Is this the expected partition? | Choose a black or white label for each row. Read all output rows. | [One](../AsIf/Semantics/RowCodes.lean) |
| Which partition is it? | Choose one of $m \ge 2$ labels per row. Read all output rows. | [$\lceil\log_m n\rceil$](../AsIf/Semantics/DigitRows.lean) |

The first experiment needs a filter sensitive to one mark. The other two
use distinct row templates that the filter preserves. All three assume a
fixed but hidden partition on fresh copies of the data. Later tests may
depend on earlier answers. The counts charge calls, so a whole-image
reply can be much larger than a single bit.

**A four-row example.** Suppose the target reads two rows before writing
either, then reads the last two. Start with black (`0`). Always choose
the next input to disagree with the previous **expected output**.

| Row | Input | Expected read | Output | What changing just this boundary would give here |
| --- | --- | --- | --- | --- |
| 0 | 0 | Original | 0 | No preceding row |
| 1 | 1 | Original | 1 | 0 |
| 2 | 0 | Output of row 1 | 1 | 0 |
| 3 | 0 | Original | 0 | 1 |

Every rival partition has a first differing boundary. Its output there
must disagree. Just alternating input colors would miss the last boundary
because a white row there could also come from row 2.
[`certify` and `unique_certificate`](../AsIf/Semantics/RowCodes.lean)
prove that, up to swapping black and white, this is the only binary
labeling that works on the observed rows.

## A regression in a real call

Use a float32 array with an extra row. A call like this writes into the
next row of the same array.

```python
src = data[:-1]
dst = data[1:]
uniform_filter1d(src, size=5, axis=1, output=dst, mode="reflect")
```

For the [SciPy 1.18.1 experiment](../benchmarks/line_codes.py) there are
16 rows of 2,000 pixels. A [32,000-element buffer](ndimage-lines.md)
fits 15 lines including their halos. The target therefore has a single
cut before row 15. Its certificate happens to be the low bit of the row
index. With row zero in the low bit, the
[archived wheel response](../benchmarks/evidence/ndimage-line-codes.json)
is `0x2aaa`. Reading all 16 rows before issuing any write gives `0xaaaa`.

One test caught an error in an [earlier optimization](ndimage-lines.md).
Map the same temporary file twice. Use the first mapping for `src` and
the second for `dst`, still offset by exactly one row. The virtual address
ranges are disjoint and `np.shares_memory` returns false. The physical
writes are still visible to the next read.

| [Loaded extension copies](../benchmarks/evidence/ndimage-line-codes.json) | Same mapping | Two mappings |
| --- | --- | --- |
| Previous patch, both compilers, both layouts, three copies each | All 12 agree with stock | All 12 change the last 2,000 output pixels from black to white |
| Other copies including stock | All 33 agree | All 33 agree |

The [revised guard](ndimage-linked.md) leaves the file-backed output on
the stock path. This test checks a specific behavior of an overlapping
call. It establishes neither a public alias guarantee nor a general
criterion for detecting aliases. A [second experiment](ndimage-linked.md#one-page-in-two-rows)
repeats a physical page inside a single contiguous in-place image.
That case defeats even the revised guard. It violates the model's
assumption of distinct destinations.

### What was actually observed

* [Acquisition](../benchmarks/line_codes.py) uses five full-width calls
  with the stock wheel. The certificate and four binary digit planes are
  four distinct images. The repeated image is deliberate. Each mapped
  case uses the same five calls, for 450 mapped observations.
* To control the partition externally, make one public call **per block**
  on reinitialized storage per experiment, at width five so that every
  block fits. The [packed responses](../benchmarks/evidence/ndimage-line-codes.json)
  cover all $2^{15}$ partitions in increasing cut-mask order. Only mask
  `0x4000` produces the target certificate response. The four planes
  recover every mask.
* Acquisition checks every pixel, including the sign of zero, before
  packing one bit per output row. The [offline reader](../benchmarks/line_codes.py)
  reconstructs the last fresh source at each row, checks the recorded
  replies against it and decodes all the masks. It cannot recover
  discarded per-pixel data or authenticate a past process.
* A match identifies a partition **within this execution model**. The
  controlled calls use a different width and separate invocations. Even
  a unique match cannot establish the internal order of an arbitrary
  binary. A data-dependent schedule could pass every one of these probes
  and change on another input.

Replay the archive without SciPy using `python3 -BO benchmarks/line_codes.py`.
See the [linked study](ndimage-linked.md) for the extension build. The
experiment tests outputs and records no timings.

## Which reorderings preserve every call?

A [layout](../AsIf/Optimizations/LineVisibility.lean) assigns a storage
identity to every source and destination word. Two mappings of the same
word use the same identity. Destinations are distinct. Each turn snapshots
a consecutive block of input rows, applies the same deterministic row
function $F$ independently to each, writes the results and leaves every
other location unchanged. Observe **final storage for every initial
state**. Allocation failure, faults, side effects, concurrent accesses and
intermediate observations require different contracts.

For a cell of row $j$, look for an earlier row $i$ writing its address.
There is at most one. Call the input *visible* if that writer completed
before this read. The input is then the writer's output. Otherwise it is
the initial word. [`Snapshot.equation` and `same`](../AsIf/Optimizations/LineVisibility.lean)
give an induction on rows. If every visibility bit agrees, all read values
and outputs agree. This direction allows repeated input addresses.

For the converse, require **distinct input addresses** and two values
called blank and mark. A blank row stays blank. One mark anywhere in it
produces some nonblank output. Initialize just the cell of interest with a
mark. All earlier outputs are blank, so row $j$ has blank output exactly
when the writer is visible. No later write can hide the answer.
[`same_iff`](../AsIf/Optimizations/LineVisibility.lean) concludes that
the entire visibility vector is both necessary and sufficient. Any retained
description that determines the final-memory function must determine those
bits [and conversely](../AsIf/Optimizations/LineCertificates.lean).

[`scalar_snapshot` and `grouped_snapshot`](../AsIf/Optimizations/LineSnapshot.lean)
derive the snapshot contract from the two modeled buffer loops. They
include word conversions and border handling. A grouped traversal must
visit the required cells exactly once. Arbitrary scratch contents are
allowed under the hypotheses on the row implementation.

### How many cuts and how many tests?

Call a boundary before row $c$ a cut. A cell with an earlier writer sees
the new value exactly when the cut set meets $(i,j]$. A cell without
one has an empty interval. [Every subset](../AsIf/Optimizations/LineBoundaries.lean)
of the interior gaps is realized by a partition into positive buffer sizes.
Thus the rival executions in [`Forces`](methodology.md#one-contract) can be
all cut sets that agree with the selected probe answers. Here a positive
answer means the interval is hit, so the **output is blank**.

Two costs that sound similar can be different.

* **Reproduce a target.** Minimize cuts giving its entire answer vector.
  Exclude all points in target-negative intervals. In the remaining
  order, take a positive interval finishing earliest, place a cut at
  its last allowed point and remove the intervals hit. Repeat. Each
  selected interval needs its own point. The
  [packing has the same size](../AsIf/Semantics/IntervalPoints.lean)
  as the constructed set of cuts.
* **Check a target.** Minimize probes that force its entire answer vector.
  Cover the forbidden points by negative intervals. At the first point
  still uncovered, choose a negative interval containing it that reaches
  farthest right. For positives, remove forbidden points and test one
  representative of each distinct inclusion-minimal remainder.
  [`complete_iff`](../AsIf/Semantics/HitTests.lean) explains the
  necessity. A missed forbidden point could be added. For an unforced
  positive, take all allowed points outside it. The rival then passes
  every selected test. [`minimum_tests`](../AsIf/Semantics/IntervalTests.lean)
  gives an optimal selection and a packing of incompatible demands.

For example, suppose the intervals are $\{1\}$, $\{2\}$ and
$\{1,2\}$. If the target
has no cuts, the third negative probe alone certifies it. Reproducing
it costs zero cuts. With the single cut at 1, two probes are necessary.
The negative $\{2\}$ and either positive suffice. With
both cuts, both singleton answers are again necessary.

These results use the [same greedy bound](../AsIf/Semantics/GreedyCover.lean).
They optimize over **unrestricted** partitions. A maximum buffer size or a
fixed menu of implementations changes the completion set. A deterministic
adaptive verifier gains nothing on a known target. Its accepting path on
that target must itself be a certificate. Conversely, asking a fixed
certificate suffices [even on rejecting paths](../AsIf/Semantics/Verification.lean).

## A whole image is a different experiment

For the [one-row shift](../AsIf/Optimizations/LineShift.lean), every
interval after the first row is a singleton. It takes a probe per gap to
check the visibility bits individually. But with a template for each
label fixed by $F$, the whole output is particularly simple. At row zero
take its input label. At row $j>0$ take its input label when there is
**no cut** before $j$ and repeat the previous output when there is a cut.
A cut lets the previous output overwrite the next input.

[`Carry.forces_iff`](../AsIf/Semantics/Carry.lean) also allows propagation
to transform the carried value differently at each step. To certify a
known schedule, at each step some test must distinguish a fresh value from
the propagation of the preceding **target** output. Flipping just that
decision proves necessity. To distinguish **all** schedules with a fixed
test family, compare against the propagation of **every possible earlier
fresh row**. [`sufficient_iff`](../AsIf/Semantics/Carry.lean) proves both
directions. The target-specific binary certificate above exploits that
difference.

### Identifying an unknown partition

When propagation just copies the value, a fixed collection of images
works exactly when the vector of labels assigned to each row is unique
([`distinct_iff`](../AsIf/Semantics/RowCodes.lean)). Use the digits
of the row index in base $m$. The reply at each row decodes to the index
of the last fresh row. It equals the current index exactly on a fresh read.

Why can't a second query chosen after seeing the first reply beat this
bound? A reply is a whole vector, so counting the $m$ possible colors
of a single row would give an unjustified lower bound. The
[adaptive proof](../AsIf/Semantics/AdaptiveRows.lean) maintains an ordered
list of rows that can still be fresh. The prefix is fixed, the first
listed row is fresh and any subset of the remaining listed rows can be
fresh. Other rows in the suffix carry.

After one query, restrict to a single color class of the listed rows.
Fix the prefix up to its first member consistently with the old family
and require that member to be fresh. Every possible subset of later
members gives **the same entire reply**. A correct leaf can keep at most
one listed row, since a second could be toggled. By induction each color
class has at most $m^{d-1}$ members with $d$ queries left. Summing over
colors gives $n \le m^d$. [`identify_iff`](../AsIf/Semantics/DigitRows.lean)
matches this for every positive alphabet size, counting only feasible
paths. Zero or one row needs no experiment. One color cannot separate
two rows.

What if a harness can afford only some of these images? The
[combined experiment](line-queries.md) permits individual boundary
checks and a final message as well. After $d$ binary images on 16
rows, we [replay the observed replies](line-queries.md#check-the-actual-replies)
and compute how many choices remain. Choosing the follow-up rows after
the images can cut the required number of positions.

The alphabet binds the **whole row**. With an identity filter, two binary
pixels already give four templates `00`, `01`, `10` and `11` in one
image. The binary bound does not apply to that experiment. Neither
randomized error nor a hidden changing filter is modeled.

## Does the floating-point filter satisfy those hypotheses?

[`UniformPulse`](../AsIf/Machine/Lines/UniformPulse.lean) proves the
bridge for the deterministic binary64 rolling arithmetic in the
[uniform-line model](../AsIf/Machine/Lines/Uniform.lean). For a positive
row length, reflection and window size 1 through 7, the input words for
$+0$ and $+1$ give exact rolling counts. We still have to account for
both division and output conversion.

* The [+0 and +1 rows](../AsIf/Machine/Lines/UniformCodes.lean) are fixed
  by the float32 path. `one_image32` links the one-image test on the
  shifted layout to equality of the scalar and grouped final-memory
  functions for **all** initial words in the model.
* [`sensitive32` and `sensitive64`](../AsIf/Machine/Lines/UniformPulse.lean)
  establish the single-mark criterion. More generally, if the window
  fits and the input conversions give zero and one, sensitivity holds
  exactly when storing zero preserves blank and storing the **rounded**
  binary64 quotient of one by the window size changes blank.
* [`least_subnormal_lost` and `integer_border`](../AsIf/Machine/Lines/UniformPulse.lean)
  explain the conditions. A least-positive float32 mark can vanish
  at size three. Truncating the fraction to an integer can also lose
  the mark, yet reflection in a one-cell row repeats it three times.
  The converse about the quotient needs the fit assumption.

The arithmetic statements quantify over implementations satisfying
`Doubles`. They do not prove the loaded SciPy extension satisfies the
model, or fix an instruction's choice of NaN payload.

## Independent checks

Run `make observations` for the proof examples and executable checks.

* [Storage enumeration](../tests/observations/line_visibility.py) covers
  820 small layouts, 397,928 final states and 24,506 single marks. A
  separate search checks 24,795 targets from 1,785 interval families
  against competing tests and plans. Repeated input addresses can
  invalidate necessity. Repeated destinations can invalidate sufficiency
  because the bit no longer identifies the writer.
* [Binary minimax search](../tests/observations/line_identification.py)
  enumerates 43,690 replies across row counts 1 through 8. Both adaptive
  and fixed optimum depths are `0 1 2 2 3 3 3 3`. It also checks the
  two complementary certificates for each of 255 targets.
* [Snapshot execution on Python lists](../tests/observations/trace_lines.py)
  checks 33,410 traces from the [Lean program](../tests/observations/Run.lean),
  including the issued queries, responses, final answers and certificates.
  It also checks [5,376 mixed records and 64 early-message cases](line-queries.md#check-the-actual-replies).
  These finite checks exercise the models and their implementations.
  The unrestricted bounds come from the theorems above.

## Relation to earlier work

The read-source argument specializes a familiar principle from
[view equivalence in concurrency control, §2.6](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter2.pdf#page=15)
and [exact array dataflow](https://www.cs.colostate.edu/~cs560/Spring2011/Notes/FeautrierEDFAijpp91.pdf#page=1).
The point-placement subproblem uses the classical
[interval packing and piercing theorem](https://ems.press/content/serial-article-files/46683#page=60).
A certificate for one known target is related to
[teaching dimension](https://openscholarship.wustl.edu/cse_research/591/).
The copy recurrence is a [segmented scan](https://www.cs.cmu.edu/afs/cs/academic/class/15451-s14/www/LectureNotes/PrefixSumBlelloch.pdf).
Recovering spatial labels from a sequence of digit images also occurs in
[structured light, §3](https://web.cs.ucdavis.edu/~amenta/3dphoto/Scharstein-CVPR03.pdf#page=2).

The contribution here is the chain from a word-level sensitivity condition
to a necessary and sufficient test for final storage, the separate optimal
costs for reproduction, certification and identification, and the use of
those tests to challenge a linked optimization. We make no priority claim
for the individual techniques.
