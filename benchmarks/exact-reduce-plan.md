# Integer-valued reductions: plan

Written on 2026-12-21, before the runs. The [second plan](exact-reduce-v2-plan.md)
replaces its kernels and one decision. Two earlier screens guided this one. They ran
without this protocol and are not evidence.

**Question.** [`ExactReduce`](../llvm/ExactReduce.cpp) rewrites floating-point sums
whose terms are integers, with no source change and no fast-math flag. How much
faster is a whole nearest-neighbour query, and where does the rewrite lose?

## Builds

Clang and LLVM 23.1.5, GCC 16.2.0, `-O3 -ffp-contract=on`, no fast-math flags.

| Arm | Build |
|---|---|
| `stock` | Clang |
| `gcc` | GCC. It converts in vectors but adds in order. The fastest existing build of the query in the screen |
| `exact` | Clang with the pass, the candidate |
| `hand` | AVX-512 VNNI intrinsics without a guard, two kernels only. Faster than any compiler output here, and wrong once a total passes 2^24 |

## Queries

[sqlite-vec](https://github.com/asg017/sqlite-vec) `04d28bd2`, unmodified, with
its own x86 flags (`-mavx -mavx2`, `SQLITE_VEC_ENABLE_AVX`) and with
`-march=znver5`. The [hashes](sqlite_vec/SHA256SUMS) are pinned. Its int8 distances
have a NEON version but no x86 one. SQLite 3.54.0 comes from the flake's nixpkgs.
One sample is ten `SELECT ... MATCH ... k = 20` statements, timed from bind to
reset, on an in-memory table. The output is every row number and every distance.

| Metric | Components | Rows | Values |
|---|---|---|---|
| L2 | 768 | 20,000 | random directions, quantized as `vec_quantize_int8(x, 'unit')` does |
| L2 | 384 | 40,000 | normal with standard deviation 40, clamped to int8 |
| Cosine | 768 | 20,000 | the same |
| Cosine | 1,536 | 10,000 | the same |

**Primary comparison:** L2, 768 components, project flags, `exact` against `gcc`.

## Kernels

[Loops](../tests/kernels/exact_reduce_cases.c): byte sum, int8 squared distance,
int8 dot product, cosine terms, conditional count and int16 energy. Rows of 8, 16,
32, 64, 128, 768 and 4,096 bytes against `stock` at SSE2 and `znver5`, 768 bytes
against `gcc` and at AVX2, and two kernels against `hand`.

These cells are here because they should lose or gain nothing:

- rows of 8 and 16 elements, below the entry threshold
- a start of 0.5, which the entry test refuses
- a binary32 distance over 65,536 whole bytes, whose total passes 2^24
- int32 sums of 32 terms
- 32 MiB of rows, limited by memory

## Protocol

The [common rules](README.md): one pinned CPU, 30 randomized blocks, three seeds, two
link orders, every output byte compared, and the host limits. Suites `kernels` and
`knn` each run in **two sessions**, on CPU 11 and then on CPU 14, at the same
revision. A session is repeated only if the driver rejects it, and each rejection is
listed.

## Decisions

- The primary gain counts if the 95% interval of all twelve cells (three seeds, two
  link orders, two sessions) lies above 1.15.
- A comparison is a loss if the median of any cell is below 0.95. Every loss is
  listed in the study.
- A loss at 32 or more iterations, outside the cells listed above, blocks graduation
  until the cost model changes. The changed pass then needs a new plan and new
  sessions.
- One machine. Nothing here covers another CPU, and the gain over `hand` is expected
  to be below 1.
