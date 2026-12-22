# Vector math: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it
and are not evidence.

**Question.** [Five vector kernels](../docs/vmath.md) return the correctly rounded
binary32 result for every input. How fast are they, on arrays, against vector libraries
that do not promise that?

## Arms

One loop for all: whole vectors, then one masked vector. The kernels are inlined. The
libraries are called once per vector, as a compiler's vectorizer would.

| Arm | tanh, erf | cbrt | softplus | gelu |
|---|---|---|---|---|
| `kernel` | `vmath_avx2.h`, `vmath_avx512.h` | the same | the same | the same |
| `sleef_u10` | SLEEF 3.9.0, 1.0 ulp | the same | `max(x,0) + log1p(exp(-abs(x)))` | `0.5x (1 + erf(x/√2))` |
| `sleef_u35` | tanh only, 3.5 ulp | the same | none | none |
| `sleef_erfc` | none | none | none | `0.5x erfc(-x/√2)`, 1.5 ulp |
| `libmvec` | glibc 2.44, 4 ulp | the same | as SLEEF | as `sleef_u10` |
| `core` | AVX-512 only: this repository's [older core](../docs/math-core-cr.md), correct, in binary32, with calls to scalar code for difficult lanes | the same | the same | the same |
| `scalar` | one glibc call per value | the same | as SLEEF | as `sleef_erfc`. **Weak baselines** |

No library has softplus or gelu, so those arms are compositions of its functions in
binary32. Their errors come mostly from the composition.

**libmvec is the strongest baseline for speed, and the kernels are expected to lose to
it.** It rounds many results wrongly. SLEEF's 1.0 ulp functions are the closest in
accuracy, so the primary comparison uses them. Every report of a speed against SLEEF
states the speed against libmvec and both misrounding rates beside it.

## Outputs

The arms return different words. The driver therefore gives each arm a private buffer,
fills it with wrong bytes before every call and compares it with that arm's own frozen
output afterwards. The frozen output of `kernel` must equal the scalar core's. After that
comparison both arms hand the same bytes to the harness. So the equal hashes in the CSV
files show only that each arm repeated its own output. The manifest records how many words
of each library differ from the correct result, and by how many binary32 steps.

## Workloads

| Input | Values |
|---|---|
| `normal` | standard normal |
| `core` | uniform on ±5 (tanh, gelu), ±10 (softplus), ±100 (cbrt), ±4 (erf) |
| `small` | uniform on ±0.1 |
| `subnormal` | uniform over subnormal words, both signs |
| `special` | NaN, infinity, zero and the largest finite values, both signs |

All five at 4,096 values. `normal` also at 16, 100, 1,024 and 65,536. Shorter arrays are
timed as consecutive rows of 4,096 values in total, so 100 also measures unaligned rows
and the masked vector.

## Protocol

As in the [fmod plan](frem-plan.md): [paired blocks](README.md), 30 per comparison, two
link orders, seeds 11, 29 and 47, a fresh copy of each library for each seed, one session
on CPU 11 and then one on CPU 14 at one revision. A session is repeated only if the driver
rejects it, and each rejection is listed.

```sh
make SLEEF_DIR=/path/to/sleef bench-vmath
python3 -B benchmarks/vmath.py --out OUT --cpu 11
```

A session has 369 comparisons in six cells each. An exploratory one took 46 seconds.
[A reader](vmath_evidence.py) checks the decisions below on the archived sessions.

## Decisions

- **Primary**: tanh, `normal`, 4,096 values, `kernel` against `sleef_u10`, on AVX2 and on
  AVX-512. It counts if the 95% interval of all 24 cells lies above 1.15.
- A comparison is a loss if the median of any cell is below 0.95. All are listed.
- **Expected losses**, with the ratios of the screens:
  - against `libmvec`, 0.25 to 0.85, every function and input except cbrt on AVX2 (1.0 or
    more), and tanh and softplus for `special`;
  - tanh against `sleef_u35`, 0.8, except on AVX2 for `subnormal`;
  - gelu on AVX2 against `sleef_u10` for `normal` at every length, `small` and `subnormal`,
    0.74 to 0.86. `1 + erf` is a shorter formula and SLEEF's `erf` is faster near 0. It
    misrounds about half of the results. Against `scalar` for `subnormal`, 0.82;
  - against `core`: tanh for `subnormal` and `special`, 0.36, and erf and gelu for
    `special`, 0.5 to 0.57.
- **Possible losses**, between 0.95 and 1.02 in the screens. A cell below 0.95 is listed as
  a loss and does not remove the function: against `sleef_u10`, gelu on AVX-512 for
  `normal`, `small` and `subnormal`, and erf on AVX2 for `small`. cbrt on AVX2 against
  `libmvec` and `sleef_u35`. softplus on AVX-512 in rows of 16 against `libmvec`.
- Any other loss against `sleef_u10` **removes that function on that instruction set** from
  the result. Any other loss against another arm is reported.
- Comparisons in which either arm differs by more than 1.25 times between its twelve
  cells are listed, whichever arm it favors.
