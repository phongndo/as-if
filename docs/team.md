# Reproducible inference with a pinned ggml pool

With one through eight CPU workers, the [fixed BF16 tiles](x86.md#fixed-pitch-tiles)
and vector attention reproduced the scores and retained state of one
worker evaluating one token at a time. The test used [the same model,
library and build](llama.md) as the single-worker experiments. It
also checked generated tokens, discarded guesses and stopping. These
are native observations on one Ryzen 9 9950X. The [proof of concurrent
products](x86.md#shared-output-with-multiple-workers) covers the matrix
calculation under its memory and execution conditions.

## Where the workers synchronize

The experiment uses the pinned unmodified CPU shared objects, one
SmolLM2-135M-Instruct BF16 model, one sequence, a 256-position context,
FP16 keys and values and `n_batch = n_ubatch = 128`. No GPU layers,
BLAS or OpenMP. The [driver](../benchmarks/greedy.c) attaches a single
long-lived ggml pool to both single-token and batch execution. A
diagnostic second context uses that pool serially with the first one.

* In [`ggml-cpu.c`](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/ggml-cpu.c#L1420-L1520)
  the first BF16-by-FP32 attempt declines. Workers each convert a slice
  of every activation row to BF16. They meet at `ggml_barrier` before
  the BF16-by-BF16 call. The [hook](../benchmarks/pool.c) intercepts this
  second call. All workers use the same choice. The graph executor
  synchronizes them again between nodes.
* The [caller](../experiments/matrix/team.c) assigns contiguous ranges
  of **whole tile rows**. It never splits the dot product. Worker-local
  panels reuse the full column pitch of the shared output. The compiled
  traversal, protected-page tests and exceptional-value controls are
  described [here](x86.md#compiled-team-traversal).
* Attention can change arithmetic order too. With `use_ref` set locally
  on the attention call, the [pinned implementation](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/ops.cpp#L9620-L9696)
  uses the vector path. The separate split-KV path for single queries
  requires at least 512 key rows, outside this experiment. The hook
  rejects such a shape. The stock controls keep the ordinary selection.
* `strict_cpu` assigns the secondary masks first and the primary last.
  With primary 15 and four workers, their order by worker ID is
  `[15,12,13,14]`. `poll=0`. A three-token warm graph identifies
  threads before measurement. Each matrix and attention hook checks
  the pool, team size, worker identity and MXCSR controls. The child
  and [controller](../benchmarks/team.py) check single-CPU masks.
  The controller retains every worker's run and runnable-wait deltas.

Each worker must see the following BF16 shapes on every evaluation,
with input strides `k,k` and output stride `m`. For a prefix of `n > 1`,
requesting all rows uses width `n` for every product. Requesting only the
last row changes four products to width one.

| Output rows `m` | Reduction length `k` | Calls | Of which final-only narrows |
|---:|---:|---:|---:|
| 576 | 576 | 60 | 0 |
| 192 | 576 | 60 | 0 |
| 1536 | 576 | 60 | 2 |
| 576 | 1536 | 30 | 1 |
| 49152 | 576 | 1 | 1 |

That gives 211 matrix calls and 30 attention calls per worker. Across
workers there are `204672·n` output words in all-rows mode and
`151872·n + 52800` with final-only output. The hooks check this total
for the custom paths, plus each worker's range on each product.

## Correctness observations

```sh
make llama-build smol-fetch
make check replay fixed-library team-isa team-native team-sanitize
make team-check team-asan bench-team
```

`team-text` (included in `team-check`) checks the linked and mapped
bytes of the 15 assembly symbols and the compiled library dot in the
two optimized layouts, the sanitizer driver and the two pthread tests.
On z, Clang 23.1.5, `-O3 -march=native -fno-fast-math -ffp-contract=off
-fno-lto`, plus `-O2 -fsanitize=address,undefined -fno-sanitize-recover=all`
for the sanitizer build. That build could not report signed overflow: Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md). The targets now add `-fno-wrapv`. The `team-sanitize` tests passed again.
The [sanitized driver](../benchmarks/team_check.py) also passed the teacher
and generation checks with one through eight workers under the corrected flags.
The sanitizer covers our C, leaving assembly
and the upstream shared objects uninstrumented.

| Driver | SHA-256 on z |
|---|---|
| `team` | `fdcf6c0c7be2efbdc62eb7da44038cb7a2c6dab0fa4c4edb84603867656b1683` |
| `team-alt` | `3926deddb4fe3bc70359cebdeacad52568a1793133fb2e202ffd7b0aff41aef4` |
| `team-sanitize` | `d5449fae20fb28b4435082e100f10a536688979df03e0862672d7010bfa6e6ce` |

The [sweep](../benchmarks/team_check.py) ran all three drivers at
every worker count from one to eight. The core cases compare `2`
(forced rows), `R` (direct linked rows), `V` (separate compiler
reductions) and `U` (assembly) to single-token executions in independent
programs without interposition. `U` and `V` use 8×1 for width one,
4×2 for two and 4×3 otherwise. No inference product required a NaN
retry. `0` (stock) and `S` (one token at a time) have distinct controls.
All programs check finite scores.

**Teacher forcing.** The [protocol](../benchmarks/team_teacher.h) accepts
the supplied IDs, a prefix length, the number of one-token steps and
the output mask. The independent reference assembles score rows from
`smol-all` and `retained-plain` and extracts matching positions from
all 60 serialized [KV tensors](retained.md). It checks a second context
against continuation in place. The cases include 1–5-token and partial
tiles, the 41-token decision witness, both sides of the attention
threshold at 64, 127 and 128 tokens, and a 128+128 full context with `U`.
Each driver and worker count matched 145 calls on 46 cases,
235,438,080 binary32 score words and 148,494,764 KV bytes. SHA-256 of
the concatenated replies excluding clocks and command echoes:
`c6db71f04904b6ef9038b9bfd5224468cacb68da46d98e79168db92f8850a0b3`.
Each build also rejected 16 malformed controls.

An initial test incorrectly used the last of all stock score rows
as a reference for a final-only stock request. At lengths 2, 41, 64
and 128 (seed 29), the two final rows differed at 37,866, 38,324,
38,763 and 38,731 words respectively. In each case the serialized
state was identical between those two stock runs. The test now
requires both distinct references and checks the disagreement.

**Generation.** For each driver and worker count, 69 requests included
all [12 prompts](../benchmarks/greedy_inputs.py) on five policies,
the [rejected comma and `A train` cases](retained.md), and a stock
control. There were 3,557 generated IDs in 2,087 generation calls,
178,225,152 score words and 148,184,040 final state bytes. At four
workers another 12 requests checked every proposed branch against a
second context. The combined four-worker run checked 1,403 staged
rows, 448 KV comparisons and 45 restores. At eight workers a separate
29 requests exercised rejection cutoffs and stopping boundaries,
including 14 restores. These checks include the order of the guesses
and the number accepted on each call. The independent single-worker
references and [greedy protocol](greedy.md) specify the prompt,
stopping, detokenization and state observations.

These observations test the barriers, conversions, attention, runtime
dispatch and retained state together. The proof assumes stable inputs
and complete exclusive stores. It does not establish those runtime
properties or cover different contexts, offload, sampling, concurrent
requests, or application quality. The [timing plan](../benchmarks/team-plan.md)
uses only comparisons with equal output bytes.
See the [multicore measurements](team-results.md) for the resulting
speedups, single-token regressions and proposal controls.
