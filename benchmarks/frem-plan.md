# Vector fmod: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided
it and are not evidence.

It replaces the plan of revision 0f211e51, whose sessions never finished. The driver
rejected the first one because other work was running, and the second was stopped. Nobody
read a number from either. Since then the pass gained support for `errno` and for CPUs
without FMA, and its slow path became simpler.

**Question.** [`FRem`](../llvm/FRem.cpp) computes `fmod` inline and in vectors, with
the result and `errno` of the libm call. How much time does that save in loops and in
whole DuckDB queries, against libm and against a vector library?

## Builds

| Arm | Meaning |
|---|---|
| `stock` | Clang 23.1.5. One call to glibc per element |
| `sleef` | Clang, with the loops that the pass vectorizes calling SLEEF 3.9.0's vector `fmod`, and libm for single elements. LLVM has this mapping for Arm and RISC-V, not for x86. The [plugin](frem_sleef.cpp) supplies it |
| `gcc` | GCC 16.2. It uses the x87 remainder instruction. **A weak baseline** |
| `pass` | Clang with the pass |

Loops use `-O3` and DuckDB its own release flags. Neither uses fast-math. SLEEF does not
set `errno`, so its arm alone adds `-fno-math-errno`, which a compiler would need to use it.

DuckDB is built for plain x86-64, as most distributed programs are, and for `x86-64-v3`
(AVX2 and FMA). Loops add `znver5`.

**The strongest baseline** is the faster of `stock` and `sleef`. In the screen that was
SLEEF with AVX2 and libm on plain x86-64, where SLEEF's `fmod` is slower than glibc's.

SLEEF's `fmod` is not a full replacement. It gives NaN for large quotients and another
NaN sign for invalid operands. The timed inputs stay where it equals libm.

## Workloads

- **`duck`**: nine queries over 5 million rows in DuckDB 1.5.5, unmodified, in memory,
  one thread, for both targets. Eight use `%` on `DOUBLE` or `FLOAT`: constant and column
  divisors, angle wrapping, larger quotients, a filter and a `GROUP BY`. The ninth has no
  `%`. Only the compilation unit with the operators differs between arms.
- **`loops`**: `x[i] % d[i]`, `x[i] % d[0]` and an angle wrap, for binary32 and binary64,
  at 3, 4, 8, 16, 31, 64, 1,024 and 65,536 elements. The first loop has seven kinds of
  input: quotients up to 10, below 1, up to 2^20, up to 2^45 and up to 2^70, one in 16
  up to 2^70, and one in 16 invalid. A loop that feeds itself, which the pass must leave
  alone, is a control.

## Protocol

As in the [third plan](exact-reduce-v3-plan.md) for integer sums: [paired
blocks](README.md), 30 per comparison, two link orders, three seeds, a fresh copy of
every library for each seed, byte equality of every output, sessions on CPU 11 and then
CPU 14 at one revision. A session is repeated only if the driver rejects it, and each
rejection is listed.

## Decisions

- **Primary**: `sum(a % 360)` in DuckDB, for both targets, `pass` against `stock` and against
  `sleef`. It counts if the 95% interval of all 48 cells lies above 1.15.
- A comparison is a loss if the median of any cell is below 0.95. All are listed.
- **Expected losses**, both where libm computes the elements after the pass has tried:
  - every quotient up to 2^70, at any length, against either baseline. In the screen the
    lowest was 0.73 against libm and 0.25 against SLEEF;
  - 3 or 4 elements with quotients up to 2^45, about 0.84 to 0.92.
- Any other loss, in a loop, a query or a control, **blocks** graduation until the pass
  changes, with a new plan and new sessions. There is no exception for placement.
- Comparisons in which either arm differs by more than 1.25 times between its twelve
  cells are listed, whichever arm it favors.
