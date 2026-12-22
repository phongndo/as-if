# Vector fmod: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided
it and are not evidence.

**Question.** [`FRem`](../llvm/FRem.cpp) computes `fmod` inline and in vectors, with
the result of the libm call bit for bit. How much time does that save in loops and in
whole DuckDB queries, against libm and against a vector library?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | Clang 23.1.5. One call to glibc per element |
| `sleef` | Clang, with the loops that the pass vectorizes calling SLEEF 3.9.0's vector `fmod`, and libm for single elements. LLVM has this mapping for Arm and RISC-V, not for x86. The [plugin](frem_sleef.cpp) supplies it. **The strongest baseline** |
| `gcc` | GCC 16.2. It uses the x87 remainder instruction. **A weak baseline** |
| `pass` | Clang with the pass |

All arms use `-O3 -fno-math-errno`, except that GCC compiles DuckDB's operators with
its default. No build uses fast-math. Without `-fno-math-errno` the pass does nothing.

Two targets for loops: `x86-64-v3` (AVX2 and FMA) and `znver5`. DuckDB uses
`x86-64-v3`. The pass needs FMA, so a baseline x86-64 build gains nothing.

SLEEF's `fmod` is not a full replacement. It gives NaN for large quotients and another
NaN sign for invalid operands. The timed inputs stay where it equals libm.

## Workloads

- **`duck`**: nine queries over 5 million rows in DuckDB 1.5.5, unmodified, in memory,
  one thread. Eight use `%` on `DOUBLE` or `FLOAT`: constant and column divisors, angle
  wrapping, larger quotients, a filter and a `GROUP BY`. The ninth has no `%`. Only the
  compilation unit with the operators differs between arms.
- **`loops`**: `x[i] % d[i]`, `x[i] % d[0]` and an angle wrap, for binary32 and binary64,
  at 3, 4, 8, 16, 31, 64, 1,024 and 65,536 elements. The first loop has five kinds of
  input: quotients up to 10, below 1, up to 2^20, all beyond the fast path, and one in
  16 beyond it. A loop that feeds itself, which the pass must leave alone, is a control.

## Protocol

As in the [third plan](exact-reduce-v3-plan.md) for integer sums: [paired
blocks](README.md), 30 per comparison, two link orders, three seeds, a fresh copy of
every library for each seed, byte equality of every output, sessions on CPU 11 and then
CPU 14 at one revision. A session is repeated only if the driver rejects it, and each
rejection is listed.

## Decisions

- **Primary**: `sum(a % 360)` in DuckDB, `pass` against `sleef`. It counts if the 95%
  interval of all twelve cells lies above 1.15.
- A comparison is a loss if the median of any cell is below 0.95. All are listed.
- Expected losses: 3 and 4 elements when every quotient is beyond the fast path, about
  0.9 in the screen.
- Any other loss, in a loop, a query or a control, **blocks** graduation until the pass
  changes, with a new plan and new sessions. There is no exception for placement.
- Comparisons in which either arm differs by more than 1.25 times between its twelve
  cells are listed, whichever arm it favors.
