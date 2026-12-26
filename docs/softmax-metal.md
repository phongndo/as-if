# Which softmax ties survive on a GPU?

[First-index theorems](softmax-index.md) · [Offline reader](../tests/observations/apple_record.py) · [Apple CPU and GPU coverage](apple-silicon.md)

A row has 16 finite binary32 logits. The caller wants the first index
of a largest probability from the project's
[`softmax_flash_std_kernel`](../kernels/metal/asif_llm.metal).
The kernel uses a running maximum and multiplies by a rounded reciprocal.
On a row of this size it processes a single tile. Can we read the logits,
compare their gaps with one constant and skip all the exponentials?

The [arithmetic result](softmax-index.md#what-changes-with-a-rounded-reciprocal)
suggests looking for the first exponential equal to one. The obvious
constant for a correctly rounded exponential is $2^{-25}$, word
`33000000`. Substituting it in one sweep would have changed **775,272
first winners**. A cutoff calibrated on the device had zero differences
on the same rows. A second arrangement hid the entire index discrepancy
while still exposing millions of wrong masks. Both arrangements matter
if the caller can observe all ties.

These are observations on one Apple M5 Pro. We measured agreement,
with no timing or model inference. The experiment cannot establish a
law for other devices, shader contexts, compiler versions, inputs or
reductions. There is no claim of an API violation.

## What is compared

* The reference is the existing Metal kernel, compiled from its unchanged
  source. Each threadgroup has 16 threads. The host reads back all 16
  probabilities, finds the first largest and computes its **mask**, one
  bit per maximizing position.
* The [candidate](../tests/observations/gaps.metal) reduces the maximum
  with `simd_max`, subtracts it from each input and clears the sign bit.
  Each lane compares the resulting unsigned word with the calibrated
  cutoff. `simd_min` finds the first matching lane. `simd_or` returns
  the mask for a stronger check. This candidate actually ran on the GPU
  for the two gap sweeps.
* A diagnostic kernel returns an input echo and a standalone Metal
  `exp`. It observes a **different invocation** of the exponential. A
  [second driver](../tests/observations/apple.m) also records each
  arithmetic stage on shorter panels. Tests of the cutoff on those panels
  are offline calculations on the recorded inputs using ideal
  nearest-even shifts. Only the gap sweeps exercise the GPU candidate.
* The [integer reference](../tests/cross/binary32.py) and
  [exponential bounds](../tests/observations/softmax.py) use nearest-even
  rounding with gradual underflow. Direct division and multiplication by
  a rounded reciprocal have separate outputs.

## From a failed hypothesis to a boundary

The [pilot](../tests/observations/apple.py) contains 625 named rows
with 622 distinct inputs. It varies the order of the three largest
logits, probes signed zeros, underflow and overflow of the subtraction,
and includes uniform and one-hot controls. The diagnostic using the
built-in exponential never produced the immediate predecessor of one
in the near-peak gap under investigation. Its first winners under
division and reciprocal multiplication coincided on the pilot. It was
tempting to conclude that the device skipped that weight.

We therefore tested two hypotheses on new inputs. The unit weights
should form a single interval of gap magnitudes. The predecessor should
never occur. After the pilot we fixed the two arrangements below, a
binary search for the unit boundary and a comparison against the full
kernel. The second hypothesis failed at **exactly one magnitude**.

Write $g$ for the unsigned magnitude word and use the word with its sign
bit set as the input logit. Put positive zero at position 15. With
$R=142{,}606{,}336$, each of the two maps below is a bijection from row
$r<R$ and lane $j<15$ to $[0,15R)$.

| Layout | Magnitude word | Input words covered per run |
| --- | --- | ---: |
| Packed | $15r+j$ | 2,139,095,040 |
| Strided | $Rj+r$ | 2,139,095,040 |

The inputs cover negative zero through the largest negative finite
magnitude. The peak is already zero, so these arrangements target the
shifted argument. A separate calibration probe uses negative infinity.
The [driver](../tests/observations/gaps.m) searches from negative zero
to negative infinity for the last unit result. Binary search alone would
miss an isolated second interval. Every subsequent lane is checked
against the chosen cut. The [record](../tests/observations/evidence/gaps-m5.json)
and [repeat](../tests/observations/evidence/gaps-m5-repeat.json) give
the same classification in both layouts.

| Magnitude interval, inclusive | Standalone weight | Count per layout |
| --- | --- | ---: |
| `00000000` through `33b17217` | One | 867,267,096 |
| `33b17218` | `3f7fffff` | 1 |
| `33b17219` through `7f7fffff` | Smaller than `3f7fffff` | 1,271,827,943 |

The class boundaries agree with the Flash maximum masks on the two
sweeps. The calibrated GPU candidate and an offline substitution of the
ideal unit cutoff give very different error counts.

| Layout | GPU candidate, mask | GPU candidate, index | Offline `33000000`, mask | Offline `33000000`, index |
| --- | ---: | ---: | ---: | ---: |
| Packed | 0 | 0 | 775,273 | 775,272 |
| Strided | 0 | 0 | 11,629,079 | 0 |

In the strided layout lane zero is always inside both cuts. Its first
winner never tests the location of the boundary. In the packed layout
one row straddles the smaller cut and retains its first winner despite
a changed mask. The [host collector](../tests/observations/gaps.h) checks
each lane and retains runs of equal classes, the words at their endpoints,
the candidate bits, comparisons to the positive-zero lane and flags for
new strict records above it. The [reader](../tests/observations/gaps_record.py)
checks coverage and reconstructs mask and index disagreements from the
runs. It cannot recover every interior probability or exponential word.

The singleton happens to be $\mathrm{RN}(\ln(2)/2^{23})$. That does
not identify a device algorithm. As a check, round a multiplication by
`3fb8aa3b`, the rounded $\log_2(e)$, then evaluate correctly rounded
binary32 `exp2`. [Rational bounds](../tests/observations/apple_bounds.py)
put all three adjacent magnitudes `33b17217` through `33b17219` at
the same weight `3f7fffff`. The built-in exponential gave three
different words, one, its predecessor and its second predecessor.

## Can one weight change the winner?

This follow-up was chosen **after** the sweep. Put the singleton logit
`b3b17218` at $i$, positive zero at $j$ and one of three tails at $k$.
Fill the other 13 positions with $-128$. The
[placement panel](../tests/observations/apple_layout.py) uses all
$16\cdot15\cdot14$ ordered placements for each tail. It also uses each
adjacent magnitude with all six permutations of positions 0, 8 and 4 for
each tail. The [record](../tests/observations/evidence/layout-m5.json)
and [repeat](../tests/observations/evidence/layout-m5-repeat.json)
contain the full output words.

For the 10,080 singleton rows the diagnostic using the built-in
exponential gave the following counts. A tie compares the two leading
positions under **direct division**. A switch means the first winner
differs between direct division and reciprocal multiplication.

| Tail logit | Denominator | Rows | Ties | Switches |
| --- | --- | ---: | ---: | ---: |
| `b5000000` | `403ffffe` | 3,360 | 3,360 | 1,680 |
| `b4800000` | `403fffff` | 3,360 | 0 | 0 |
| `b5900000` | `403ffffb` | 2,240 | 0 | 0 |
| `b5900000` | `403ffffc` | 1,120 | 1,120 | 560 |

All 2,240 switches occur when $i<j$. A direct tie puts $i$ first.
The Flash probabilities matched the built-in reciprocal diagnostic word
for word on all 10,116 placements including the 36 neighbors.
The offline cutoff `33b17217` reproduced all their masks and indices.
Lowering it by one changed 18 masks and nine indices. Raising it by
one changed 10,080 masks and 5,040 indices. Neither one-step change
was detectable on the original pilot.

## A lower bound on this panel

Suppose instead that the required answer is the first winner under the
ideal direct calculation. Give every singleton placement equal weight.
For each proposed view, group rows by equality of that view. A
deterministic predictor must give one answer to the whole group. It
loses at least the group size minus its largest answer count. The
[checker](../tests/observations/apple_bounds.py) computes this bound and
verifies an attaining rule for each view. For the single-cut family it
tries every distinct split induced by the six observed magnitudes.

| Allowed rule or visible information | Minimum number wrong out of 10,080 |
| --- | ---: |
| First lane below or at one fixed nonnegative gap cutoff | 2,240 |
| Positions $i,j$ | 1,904 |
| Positions $i,j,k$ | 1,680 |
| All three positions, rounded reciprocal and the two leading scaled probabilities | 1,680 |
| Positions $i,j$ and the direct predecessor tie bit | 0 |

The tail position carries information because the reduction pairs lanes
at strides 8, 4, 2 and 1. With $i,j$ alone an optimal rule picks $i$
if it comes first and the positions have the same parity. With $k$ too,
pick $i$ if it comes first and the tail lies outside the smallest
subtree containing both leading positions. Otherwise pick $j$. The
last row is the [exact mask criterion](softmax-index.md#what-changes-with-a-rounded-reciprocal)
applied to this panel. The constants are conditional on these inputs,
this weighting and these views.

## How much of the arithmetic transferred?

For every binary32 denominator $D\in[1,2)$, consider the record

$$
(D,\ \mathrm{RN}(1/D),\ \mathrm{RN}(u/D),\
\mathrm{RN}(u\,\mathrm{RN}(1/D))),\qquad u=1-2^{-24}.
$$

The [NEON](../tests/observations/apple.m) and
[Metal](../tests/observations/apple.metal) streams of 8,388,608 records
had the same SHA-256 as the independently generated integer reference.
That reference has 2,574,030 direct ties and zero reciprocal ties.
The [pilot archive](../tests/observations/evidence/apple-m5.json) and
[repeat](../tests/observations/evidence/apple-m5-repeat.json) retain
stream lengths and digests. Equal digests are the check on a matching
stream. The original streams are not retained.

Three controls show the limits of the agreement.

1. **Change the denominator.** At $D=2^{126}$ all paths returned
   `00800000` for $1/D$. For the other two results NEON agreed with
   the integer reference at `00800000`. Metal gave zero for both.
   Flushing subnormal results *after* correct rounding cannot explain
   this example because the correctly rounded word is normal. This
   observation does not identify the implementation.
2. **Change the exponential.** On the pilot, using the project's
   exponential, NEON agreed with all stages of the reference. Metal
   had 45 differing probability words under each normalization but
   the first indices agreed. Both ports had 139 rows where direct and
   reciprocal indices differed. With the built-in exponential, 353
   weights differed even when the integer reference used the actual
   Metal shifts. There were no index switches between the two built-in
   variants on this pilot.
3. **Run the unmodified kernel.** Flash differed
   from the ideal reciprocal calculation at 220 probability words and
   147 first indices on the pilot. Flash agreed with the built-in
   reciprocal diagnostic. This comparison checks the observable output.
   We have no transcript of Flash's internal weights.

## Reproduce and challenge

Each retained pair was acquired on 2026-12-26 UTC and agrees after
removal of the timestamps. Each includes the acquisition
revision, source hashes, host build command, host executable digest and
environment. The host used Apple Clang 21 with contraction and fast math
off, macOS 27.2.1 build 26B131 and SDK 27.3. The shaders requested Metal
3.2, safe math and precise floating-point functions, with recorded SIMD
width 32. The host executable digest does not identify the GPU binary.

| Stage | Input selection | Original revision | First run, UTC |
| --- | --- | --- | --- |
| Pilot and denominators | Named boundary rows and one binade | `d888ff3320c8` | 08:03 |
| Gap sweeps | Layouts fixed after the pilot at 08:10 | `fce84adb7825` | 08:14 |
| Placement panel | Follow-up specified after the sweeps at 08:16 | `8ec44a40f238` | 08:17 |

After the [cube-root change](math-core-cr.md#the-cube-root-shift) the
pilot, denominator and placement sources had different hashes. We ran
these studies twice again at `57dae535a147` at 13:56 UTC. The
[denominator](../tests/observations/evidence/apple-m5.json) and
[placement](../tests/observations/evidence/layout-m5.json) records
here are the new pairs. They agree with the originals on every field
except the timestamp, revision and two source hashes. The gap driver
used unchanged sources. Its original pair remains in the checkout.

These are the experimenter's selection notes. The timestamps and hashes
provide provenance within this project. They cannot authenticate a device
or establish independent preregistration.

From the checkout root, replay the saved diagnostics with a standard
Python installation. The last command uses the [pinned build](running.md#setup)
to exercise the collector on synthetic failures and regenerate the ideal
stream. It needs no Metal SDK.

```sh
python3 -BO tests/observations/apple_record.py
python3 -BO tests/observations/apple.py --check tests/observations/evidence/apple-m5.json --show tie
make apple-controls
```

To acquire new data on Apple silicon with Xcode, use a fresh output
directory and pass the revision of the checkout containing the sources.
For example, from a clean Git checkout run

```sh
revision=$(git rev-parse HEAD)
mkdir -p .local
out=$(mktemp -d .local/metal.XXXXXX)
for study in apple gaps apple_layout; do
    python3 -BO "tests/observations/$study.py" \
        --revision "$revision" --acquire "$out/$study.json"
done
```

A useful next test is to shift the peak away from zero and check subtraction
as well as the calibrated predicate. For a different kernel, repeat the
comparison against its actual final probabilities before using any cutoff.
