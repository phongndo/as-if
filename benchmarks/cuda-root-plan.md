# Can one GPU estimate serve both roundings?

Exploratory private T4 pilot. Test stock `1.0f/sqrtf(x)` against
`__frcp_rn(__fsqrt_rn(x))` and two kernels using one reciprocal
square-root estimate and the [cubic correction](../docs/staged-root.md).
Compile with `nvcc -O3 -arch=sm_75 --fmad=false --ftz=false
--prec-div=true --prec-sqrt=true`. Require identical binary32 words
to `__fdiv_rn(1.0f,__fsqrt_rn(x))` before timing. Compare generated
instructions and retain both PTX and SASS. This does not validate the
device's elementary instruction implementations.

1. Use all input words for each map and for a separate single
   reciprocal check. In the common positive range `[2^-102,+∞)`,
   excluding infinity, evaluate the short square-root correction and
   the cubic inverse. The generic form adds an early fallback for
   three known dangerous input significands. The short form relies
   on the actual estimate for those inputs and requires physical
   validation. Both use the original operations off range. Check
   the intermediate square roots separately and test directed rounding
   mutations. Any wrong final word disqualifies the corresponding
   map on that domain. Do not rely on a zero count that can wrap.
2. Primary test is a fused throughput kernel with four independent
   chains per thread, each repeatedly computing `1/sqrt(x)` with
   feedback. Use positive normal inputs near one. The primary ratio
   compares source to the guarded, one-estimate form. Compare the
   explicit reciprocal across all workloads. Test a single chain
   with the same total work per thread, and a plain memory-bound
   map over 2²⁴ positive normal words. Add a mixed map with a
   positive subnormal every 1,024 words and a three-component
   normalization case. Measure device time including global loads
   and stores. Exclude initialization, transfers and validation.
3. Use CUDA events and synchronize after each measurement. Compare
   all output words also for every timed workload before warmup.
   For each workload and seed 11, 29 and 47, take five complete
   shuffled warmups and 30 shuffled blocks, one measurement per
   variant in each block. Compare the within-block baseline /
   candidate time ratios by median and bootstrap interval separately
   per seed. Treat these as observations on one shared GPU, including
   clock, load and compiler effects. Report slowdowns and inconclusive
   comparisons. No pooling of individual observations across seeds.

The register tests exercise a many-thread kernel with memory traffic
amortized across iterations. They do not measure isolated instruction
latency. Values can converge to one. Inspect disassembly to check
the loop, contractions, range checks and actual estimate instructions.

Before device execution add a secondary arm for the final output
alone, following the tighter `2.15u` grid. Only this arm uses the
single input test and parity correction. Also compare a guarded
standalone reciprocal and the explicit reciprocal instruction on one
hot register workload. No additional primary comparison.
