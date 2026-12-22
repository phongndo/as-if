# The root and quotient folds on Apple Silicon

Exploratory. Written before the first run, on 2026-12-21.

**Outcome:** the first record met the conditions below. See the
[results](../docs/folds-hosts.md#apple-m4-max).

## Question

Do the literal folds `sqrt(x) < c` ([rule](../docs/root.md)) and `x / y > 1`
([rule](../docs/divide.md)) beat the NEON loops that LLVM 23.1.5 emits without them on
an Apple M4 Max? No timing of either fold exists for an Arm CPU.

**Primary comparison:** 2,048 binary32 elements in cache, stock time over fold time,
one ratio for each fold.

## Arms and cells

The same as in the [Intel plan](folds-plan.md): the loops, `c = nextUp(1.5)` and
`c = 1`, binary32 and binary64, six sizes, three seeds, 30 blocks of randomly ordered
pairs, and a second copy of the stock loop as a control. The timer and the input
generators are the same source files.

The [build](folds_arm.py) runs on the Linux host with the pinned LLVM for
`arm64-apple-macosx15.0.0`, `-mcpu=apple-m4 -O3 -fno-fast-math -ffp-contract=off
-fno-math-errno`. It requires vector roots or divisions in every stock loop and none
in a fold. Apple Clang compiles the driver and links both layouts on the Mac.

The baseline is the best code this compiler emits for the same contract. No Apple
Clang build of the loops and no handwritten control is included.

## Sessions

Two sessions, ten minutes apart, each with both link orders. Report both. The runner
records the load average, power source, thermal state and the CPU shares of the
busiest processes (not their names) before
and after each timed run. A run counts only if the Mac is on external power, low-power
mode is off, and the one-minute load average is at most 3 before it and at most 4 after
it. If a run fails that, the whole record is kept as excluded and a new one is made
later.

## Checks

Before any timing, each binary compares both arms with the separately computed answer
in every cell, and every output byte is complemented before and compared after each
arm while timing.

## Limits

macOS offers no core pinning, so the scheduler can move the thread, also to an
efficiency core. The [host limits](README.md#host-activity) of the Linux harness cannot
be enforced. The laptop is in use by its owner. Report every size, including losses,
and do not combine the ratios with the x86 studies.

```sh
python3 -B benchmarks/folds_arm.py build build/folds-arm          # Linux
python3 -B benchmarks/folds_arm.py run build/folds-arm OUT.json.gz # Mac
python3 -B benchmarks/folds_arm.py show OUT.json.gz
```
