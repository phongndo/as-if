# Rows of a loop nest side by side: plan

Fixed on 2026-12-22, before any official session. The exploratory screens that guided it
are not evidence.

**Question.** [`RowNest`](../llvm/RowNest.cpp) computes a strict floating-point reduction for
up to 16 rows of a nest at once, with the bits of plain Clang and no source change. How much
faster does unmodified llama2.c run, and where does the rewrite lose?

## Builds

Clang and LLVM 23.1.5, GCC 16.2.0, all at `-O3`, one thread, at x86-64, x86-64-v3 and
`znver5`.

| Arm | Build | Bits |
|---|---|---|
| `stock` | Clang | the reference |
| `pass` | Clang with the pass, the candidate | those of `stock`, checked in every sample |
| `ordered` | Clang with `-force-ordered-reductions` | differ where the target has fused operations |
| `gcc` | GCC | differ where the target has fused operations |
| `ofast` | Clang with `-Ofast` | differ. Context, not a baseline |
| `blas` | `matmul` of llama2.c replaced by OpenBLAS 0.3.33 | differ. Context, not a baseline |

Stock Clang is a weak baseline for these nests when it can fuse: it then runs one scalar chain.
The best strict build is often `ordered` or `gcc`, so every claim is against the best of the
three. An arm with other bits must repeat the bits of its own first run. The manifest records how
many words of its output differ from `stock`.

## Programs

Sources and weights are [pinned by hash](row_nest/SHA256SUMS) and not part of this repository.

- **llama2.c** (350e04fe, MIT), `run.c` unchanged. `make run` builds it with `-O3`. One sample is
  8 tokens of stories15M after 124 tokens, or 2 tokens of stories110M after 8, with greedy choice.
  The output is the tokens and the last logits. `--check` compares the logits of all tokens.
- **Darknet** (f6afaabc), its own `cfg/rnn.cfg`, a character network of three recurrent layers of
  1,024. Four steps from a saved state. The weights are random. Darknet's own Makefile uses
  `-Ofast`, so this answers what a build costs that must keep its results.
- **R**, `kmeans_Lloyd` of its stats package, unchanged. Two rounds over 2,000 to 20,000
  points. R builds it at `-O2`. Centres are stored by column, so no compiler can use wide loads
  along the row.

**Primary comparison:** llama2.c, stories15M, x86-64-v3, `pass` against `stock`, `ordered` and
`gcc`. **Second primary:** the same three at `znver5`.

## Kernels

[Nests](../tests/kernels/row_nest_cases.c). Three run over all shapes against all strict builds: a
matrix-vector product of floats, one of doubles, and a nearest row by squared distance, which
has one running minimum. The shapes are rows of 4 to 512 elements, 1 to 256 rows, and distances of
rows that are powers of two. One shape has 64 MiB. Fourteen more nests run at two shapes.

These shapes are here because we expect no gain or a loss:

- fewer rows than one narrow tile, which pay for the tests on entry and run the old loop
- short rows, where the transposes and the tests weigh most
- 5 and 7 rows, which fill no wide tile
- rows a power of two apart, whose lines share sets of the L1 cache
- 64 MiB, limited by memory

## Protocol

The [common rules](README.md): one pinned CPU, 30 randomized blocks, three seeds with fresh copies
of each library, two link orders, every output byte compared, and the host limits. Suites
`kernels` and `programs` each run in **two sessions**, on CPU 11 and then on CPU 14, at the same
revision.

A session runs in [parts](parts.py), 14 for the kernels and 20 for the programs. A part holds the
three seeds of its comparisons in one link order and takes 20 to 40 seconds. All limits hold for each
part by itself. A part is repeated only if the driver rejects it for its host, and the archive lists each
such rejection. The parts together are exactly the comparisons of the whole session, 3,474 for the
kernels and 504 for the programs. The [reader](row_nest_evidence.py) requires that, and a
[test](test_row_nest_evidence.py) checks it for the driver.

## Decisions

- A primary gain counts if the 95% interval of all 36 cells (three baselines, three seeds, two link
  orders, two sessions) lies above 1.5. Each target is judged alone.
- The speedup that the study states is the one against the best strict build.
- A comparison has twelve cells: three seeds, two link orders, two sessions. It is a loss if the median
  of any cell is below 0.95. Every loss is listed in the study, whether it blocks or not.
- **Changed after an exploratory timing:** the pass took a clamped sum of 16-bit words on SSE2 and ran at
  0.81 of `stock` with 64 rows of 64. Nests with integer states must now cost at most half of their scalar
  form, where two thirds is the limit for floating-point states. With that limit the pass declines all three
  integer kernels on SSE2, also two that had gained. Those cells are controls now.
- **A loss blocks graduation if it is against `stock` in a nest of at least 16 rows and 16
  columns, or against any strict build in llama2.c or Darknet, and in two or more of the six cells of one
  session.** The changed pass then needs a new plan and new sessions. One cell alone is listed as an accident.
  The [plan of `LinRec`](lin-rec-plan.md#what-changed-after-the-first-sessions) says why: rarely, and depending on where a
  library is loaded, one arm runs far slower for a reason that we do not know, and it can hit either arm. This
  rule is weaker than "any cell". It was set before any official session here.
- **A control does not block.** That is a nest whose functions in `stock` and `pass` have
  [the same instructions](same_code.py), because the pass declined it. The driver compares them and records the list.
  `LinRec`'s sessions had such a loop: with one link order it ran at 0.78 of its speed, from placement alone. The study lists
  the losses of controls. This rule too was set before any official session here.
- `ofast` and `blas` decide nothing.
- **Expected losses**, all listed in the study:

  | Where | Against | Exploratory speed of `pass` |
  |---|---|---|
  | 1 to 3 rows of 256 | `ordered`, `gcc` | 0.49 to 0.55. Equal to `stock`: the old loop runs |
  | 5 rows of 16 | `ordered`, `gcc` | 0.50 to 0.77 |
  | 5 rows of 16 | `stock` | 0.89 to 1.03 |
  | 64 rows of 4 or 8 doubles | `ordered`, `gcc` | from 0.85 |
  | Pearson's hash, rows of 8, on SSE2 also of 64 | `gcc` | 0.54 to 0.71. Equal to `stock` |
  | k-means with 3 or 8 centres of 2 or 4 columns | `stock` | from 0.87: a nest of few steps is entered once for each point |

  A loss of another kind is named as unexpected.
- One machine. The threshold of the cost rule was chosen on it. Nothing here covers another CPU.
