# Integer-valued reductions: second plan

Written on 2026-12-21, before the runs. The [third plan](exact-reduce-v3-plan.md)
repeats these sessions with another driver. The [first plan](exact-reduce-plan.md) still
describes the question, builds, queries and protocol. This page says what changed.

**Why a second plan.** The first sessions met the primary criterion, and one loop broke
a rule. The int16 energy lost 10% at 32 iterations with `-march=znver5`, in all twelve
cells. The pass refused loops below 64 iterations when they need 64-bit lanes, so that
loop paid for the test and gained nothing. The first plan blocks graduation for this.

**Change to the pass.** One minimum of 24 iterations for every loop. Two exploratory
screens on the same machine guided it: 22 loops, 12 to 15 lengths, three targets. They
are not evidence.

## Changed cells

Lengths are iterations, not bytes: 8, 16, 24, 25, 31, 32, 33, 47, 48, 64, 128, 768 and
4,096. The odd ones leave work to the scalar remainder. Two loops join because they need
64-bit lanes: int32 sums (`words`) and sums of the first three powers (`moments`).
Each loop also runs at AVX2 with 24 and 768 iterations. The queries do not change.

## Expected losses

- 8 and 16 iterations, which the pass refuses
- `words` at SSE2 with 24 and 25 iterations, 7 to 8% in the screen
- a start of 0.5, a binary32 distance over 65,536 whole bytes, and the comparisons
  with `hand`, as in the first plan

## Decisions

- **Primary**, unchanged: L2, 768 components, project flags, `exact` against `gcc`. It
  counts if the 95% interval of all twelve cells lies above 1.15.
- A comparison is a loss if the median of any cell is below 0.95. All are listed.
- A loss at **24** or more iterations that is not listed above blocks graduation. The
  first plan said 32.
- Suites `kernels` and `knn` each run on CPU 11 and then on CPU 14, at one revision. A
  session is repeated only if the driver rejects it, and each rejection is listed.
- The first four sessions stay in the study with their losses.
