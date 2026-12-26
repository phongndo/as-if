# Does a checked uniform filter help its callers?

A prospective comparison on one x86-64 machine. The
[earlier study](ndimage-lines-plan.md) tested a broader SciPy patch with
a different build. Here we keep its arithmetic helper, specialize the
caller for contiguous images and check which buffers actually reach
the linked code. No timing data from that study enter this one.

## Amendment before the one further attempt

The version at `30262a730a24` is **refused**. [CPU 11](evidence/ndimage-linked-refused-11.tar.gz)
completed 101 parts. On [CPU 14](evidence/ndimage-linked-refused-14.tar.gz)
the driver stopped at zero-based part 25, the camera comparisons. The
[reader](ndimage_refusal.py) reproduces the clock rejection. The projected
end was 11:33:53.000972704 UTC on 26 December 2026. The final UTC read
gave the preceding second. The original timestamps, times, checks and
exclusion stay in those archives. Neither session supplies an estimate.

The failure was in the program running the comparison, at its final
timestamp. The start used `time.time_ns()`, the elapsed interval used
the monotonic scheduler clock and the driver read the ending second
using `time.gmtime()` without an argument. In a separate diagnostic
on the same Python interpreter around second boundaries, the latter
could still return the previous second after `time.time_ns()` crossed
the boundary. That is a possible cause. The first program did not
retain a nanosecond UTC end sample, so we cannot establish the cause
or reconstruct the missing reading.

Under the [refusal rule](README.md#after-a-refusal) change the
[measurement program](ndimage_linked.py) to request a recorded final
nanosecond UTC read. The [collector](trial.py) now derives its ending
second from that same read. Keep the original test and
[also check](activity_check.py) that this read lies between the
projected end and 80 ms later, inclusive. A [boundary test](test_row_activity.py)
supplies a stale implicit second. The [reader](ndimage_linked_evidence.py)
requires the new field for every part. The change affects the failing
clock path. It leaves the timed Python calls and their raw duration
clock alone.

No exploratory filter timings were run after refusal. Repeat both full
sessions once with the changed program and the original builds, inputs,
seeds, order, limits and decisions below. Do not pool versions. A further
refusal ends the study. A pass cannot establish why the first run failed.

## Predictions and decisions

* **Primary** · On `ssimcamera` and `ssimcoins`, predict that the
  instrumented path is faster than the release wheel **and** each
  unmodified rebuild on the *complete* structural similarity call.
  Judge the two photographs separately. A contrary or inconclusive
  comparison with any of the three prevents that claim for the photograph.
* **Second application** · Apply the same rule to thresholding and
  labeling `spots`. Compare the outcome to filtering the same array
  without the consumer. Timing either stage in isolation cannot decide
  the application claim.
* **Attribution** · On the five main scenes compare the two uninstrumented
  specializations to stock source and to the [earlier patch](scipy_ndimage/lines.patch),
  compiler for compiler. A gain over the earlier caller requires a
  consistent advantage over that patch with both compilers. A gain over
  stock alone cannot establish it. Separately compare the checked path to
  both earlier builds and both uninstrumented specializations. These
  differences include code placement. They cannot isolate the cost of
  instrumentation.
* **Adverse cases** · Report all the small, fallback and untouched calls.
  Predict no general gain for short lines and no uniform-group calls
  on either `minimum` or `fallback`. Compare two freshly staged copies
  of byte-identical Clang stock code on `spots`. A decisive difference
  on this control blocks attributing an effect on `spots` to code alone.
  Report the range even if inconclusive.

Apply the [paired protocol](paired-protocol.md), including its thresholds,
activity limits, uncertainty, retry and refusal rules. A consistent gain
has to survive every combination of core, layout and seed. Keep the full
matrix of ratios and absolute durations. No estimate for a population
of images, any later SciPy summation algorithm or multiple threads.

## Inputs and observable results

[The generator](scipy_ndimage/scenes.py) fixes C-order binary32 inputs
and seeds 11, 29 and 47. [The fixture](evidence/ndimage-linked-inputs.json)
pins all input and output words by digest. The
[case tests](test_filter_scenes.py) give the independent expected counts.

| Case | Public operation and returned value |
| --- | --- |
| `chart`, `spots` | Two-axis size-five mean on a noisy bar chart or a field of disks, all pixels |
| `label` | Same disk input, local threshold, four-connected components, every label and count |
| `camera`, `coins` | Size-five mean on the two packaged scikit-image photographs, all pixels |
| `ssimcamera`, `ssimcoins` | `structural_similarity` of the photograph and a noisy copy, size seven, data range one, binary64 scalar |
| `short15`, `tail17`, `small64`, `rgb` | One-axis uniform filter with no full group, a one-line tail, a small square or a stride of three, all elements |
| `fit`, `fallback` | Last length fitting one extended line and the next length, all elements |
| `minimum` | Minimum filter on a small square, all pixels |

The five main scenes are `chart`, `spots`, `label`, `ssimcamera` and
`ssimcoins`. For the two plain photographs only the copies and order
change between seeds. The SSIM perturbation does change. Check the
entire SSIM map against the wheel before timing, and recompute the
scalar from the cropped map. For label check the foreground and every
component identifier. The direct filter reference uses explicit windows
on the bounded scene values. A separate
[boundary suite](scipy_ndimage/boundaries.py) implements the rolling
order for mixed exponents, padding, in-place and overlapping arrays.

## Code under test

Use [the build recipe](scipy_ndimage/linked_build.py) on the exact SciPy
1.18.1 source distribution. Record compiler versions, flags, dependency,
object, patch and shared-library digests. Clang 23 and GCC 14 use generic
x86-64 targets, optimization level three, no fast math, FMA contraction
or link-time optimization. The source rebuilds use the same linker.
Repeat with reversed object order and padding. Check distinct caller
offsets within a cache line for Clang and a page for GCC. The installed
wheel is one more implementation and keeps its own layout.

| Arm | Code |
| --- | --- |
| `wheel` | Release wheel used by the pinned CPython environment |
| `clang`, `gcc` | Original extension source |
| `previous`, `gccprevious` | Complete earlier grouped-lines patch |
| `grouped`, `gccgroup` | [Specialized copy loop](scipy_ndimage/contiguous.h) and [capacity guard](scipy_ndimage/capacity.h) |
| `checked` | Same specialization under Clang, with [visit checks](scipy_ndimage/uniform_trace.h) and [fixed helper placement](scipy_ndimage/uniform.ld) |
| `repeat` | Separate copy of `clang` for the identical-code control |

The guard admits aligned native binary32 C-contiguous images of two
or three dimensions, positive representable extents, equal shapes,
reflection, zero origin and size three, five or seven. A whole line
including its halos must fit, and its length must reach the window size.
Require identical bases or disjoint address ranges with an owning
destination. Assume flat addresses and ordinary NumPy ownership, including
no hidden second mapping of an owned allocation. On a refusal keep the
scalar capacity and visit order. Partial overlaps are tested separately.

[The schedule](scipy_ndimage/plan.py) gives 83 comparisons, 996 cells
and 29,880 paired blocks across both CPUs. Each session has 101 parts.
Use three cells for each pair and layout of the main scenes except
`ssimcoins`. For this smaller SSIM call combine all eleven pairs in
a 33-cell part per layout to clear the half-second host sampling window.
The other nine scenes each run in one eighteen-cell part. Selection of the extension happens **outside**
the clock. [The driver](ndimage_linked.py) times repeated, complete Python
calls with `CLOCK_MONOTONIC_RAW`. This charges allocation, the Python
loop, destruction of intermediate results and any native instrumentation
to the arm that executes them. It keeps the last result alive. Compare
every byte of that result in every batch outside the timer. Report
ns/call and ns/input element, counting a pixel in each channel once.

## Limits of the evidence

1. Check [file and live addresses](scipy_ndimage/bindings.py) against
   the selected Python extension. Check its entry points and bindings
   before and after work. The wheel is stripped. For its three entries
   match the first eight bytes, addresses and whole file digest.
2. In `checked` only, match [the linked helper](scipy_ndimage/helper_image.py)
   and its direct call to the [Lean bytes](../AsIf/X86/ImageNdimage.lean).
   Supply an independently [predicted visit sequence](scipy_ndimage/visits.py)
   before each batch. Validate each visit inside the call. Record visits,
   helper calls, complete groups, remaining scalar lines and errors.
   A short group can reach the helper and complete **zero** groups.
   Other builds have no visit counters.
3. Require [negative controls](scipy_ndimage/visit_controls.py) on every staged checked copy. Before timing require four
   [compiled caller changes](scipy_ndimage/mutants.py) that preserve the
   helper bytes. Matching code at the helper cannot certify a caller.
   Trust the runtime, C code outside modeled operations, instrumentation
   and environment. The measurements sample finite inputs. They cannot
   decide equivalence on all arrays or NaN payloads.

## Reproduction

For portable replay use `python3 -BO benchmarks/ndimage_linked_evidence.py`.
Add `--show` for cells or `--report` for decisions. To reproduce the
acquisition use the recorded revision, the pinned development shell on
[the measurement host](../docs/running.md), a fresh build directory and
the exact wheel set. The photographs come from those wheels. Supply the
[release archive](https://files.pythonhosted.org/packages/source/s/scipy/scipy-1.18.1.tar.gz)
as `$SCIPY_SDIST`. The builder checks the source digest before extracting it.

```sh
export PYTHONPATH=benchmarks OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
uv venv --managed-python --python 3.14.6 .local/filter-env
py=.local/filter-env/bin/python
python3 -BO -c 'from scipy_ndimage.plan import PACKAGES; print("\n".join(f"{k}=={v}" for k,v in PACKAGES.items()))' > .local/filter-env/packages.txt
uv pip install --python "$py" --only-binary :all: -r .local/filter-env/packages.txt
python3 -B tools/zlock.py --mode build -- "$py" -B -m scipy_ndimage.linked_build --sdist "$SCIPY_SDIST"
python3 -B tools/zlock.py --mode build -- "$py" -BO benchmarks/ndimage_linked.py --check
python3 -B tools/zlock.py --mode quiet -- "$py" -BO benchmarks/ndimage_linked.py --series --cpu 11
python3 -B tools/zlock.py --mode quiet -- "$py" -BO benchmarks/ndimage_linked.py --series --cpu 14
python3 -BO benchmarks/ndimage_linked_evidence.py --save
```

[The single-call and controlled partitions](line_codes.py) are a separate
functional experiment. They supply no timing samples.
