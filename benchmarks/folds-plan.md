# The root and quotient folds on an Intel CPU

Exploratory. Written before the first Intel run, on 2026-12-21.

**Outcome: measured on the second attempt.** See the
[results](../docs/folds-hosts.md#intel-skylake-sp-one-shared-virtual-machine).

**First attempt: no measurement.** The machine on 2026-12-21 was an Intel Xeon
at 2.20 GHz, family 6 model 79 (Broadwell), without AVX-512. It stopped before the
upload, as the [procedure](#procedure) requires, and the runtime was released. No
second machine was tried. The binaries passed their byte checks on z, but z was busy
then, so its times are not reported.

**Second attempt, planned on 2026-12-21 before it ran.** The maintainer approved
running the same four binaries on the host of a Colab GPU runtime that is up for
another job, if that host is Intel with AVX-512F. The GPU stays idle meanwhile. The
rest of this plan is unchanged: the first machine that qualifies gets one run, and
that run is reported whatever it shows.

## Question

Nearly every ratio in this repository comes from one Zen 5 machine. Do the
literal folds `sqrt(x) < c` ([rule](../docs/root.md)) and `x / y > 1`
([rule](../docs/divide.md)) still beat the loops that LLVM 23.1.5 emits without
them on an Intel CPU with AVX-512?

**Primary comparison:** 2,048 binary32 elements in cache, default vector width,
stock time over fold time, one ratio for each fold.

## Arms

One [build](../tests/colab/folds.py) on z makes four static binaries. Each holds
the [root loops](../experiments/root/filters.c) with `c = nextUp(1.5)` and the
[quotient loops](../experiments/divide/filters.c) with `c = 1`, in binary32 and
binary64. All arms start from the same IR at `-O3 -march=x86-64-v4
-fno-fast-math -ffp-contract=off -fno-math-errno -fno-lto`.

| Arm | Pipeline |
|---|---|
| `stock` | `function(no-op-function),default<O3>`, then `llc -O3` |
| `fold` | `as-if` or `as-if-divide` in place of the no-op |
| `again` | A second copy of `stock`, for the noise of the machine |

LLVM uses 256-bit vectors by default for this target. A second pair of binaries
sets `-mprefer-vector-width=512` for every arm. Each width has two link orders.
The build requires packed roots or divisions in every stock loop and none in the
fold.

The baseline is the best code this compiler emits for the same contract. No Intel
compiler or handwritten control is included.

## Cells

- Sizes 7, 17, 257, 2,048, 65,539 and 8,388,608. Odd sizes start one element
  after a cache line, and the output three bytes after one.
- Seeds 11, 29 and 47, with the input generators of the
  [root](root-plan.md) and [quotient](quotient-plan.md) studies (ordinary
  magnitudes, no edge cases).
- 30 blocks per cell, two arms in random order, at least 1 ms per arm after
  20 ms of warmup.
- 24 cells per seed and binary, plus two `stock` against `again` cells at 2,048.
  This gives 312 cells and 9,360 blocks.

## Checks

Before any timing, each binary compares both arms with a separately computed
answer in every cell. The quotient answer comes from an integer oracle and the
root answer from scalar code compiled without the pass. While timing, every
output byte is complemented before each arm and compared after it.

## Limits

The host is one shared Colab CPU runtime, so the [host limits](README.md#host-activity)
cannot be enforced. The record keeps steal time and the CPU identity. The result
stays exploratory whatever it shows. Report every size, including losses. Do not
combine these ratios with the Zen 5 studies, which used `-march=native` and other
binaries. The same four binaries can run on z as a separate reference.

## Procedure

One CPU runtime, one session. Read `/proc/cpuinfo` first. Stop and release the
runtime if the CPU is not Intel or lacks AVX-512F. Upload the four binaries and
the runner, run it once, download the record and disconnect. If a run fails, keep
the reason and do not select among repeats.

```sh
python3 -B tests/colab/folds.py build build/folds --static "$libc"
python3 -B tests/colab/folds.py run build/folds record.json.gz   # on the VM
python3 -B tests/colab/folds.py show record.json.gz --detail
```
