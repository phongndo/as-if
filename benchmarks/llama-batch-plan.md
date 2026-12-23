# One order for every batch in llama.cpp: plan

Written on 2026-12-22, before the runs. Exploratory screens on the same machine guided it
and are not evidence. The [last section](#numbers-that-guided-this-plan) lists them.

**Question.** In stock llama.cpp the logits of a text change with what else is in the batch,
with the micro-batch and with the number of threads. The [patch](llama_batch/one_order.patch) gives
each row one order of additions, so its words stay the same. What does that cost in whole models,
against stock and against the fastest engine for these files?

There are two claims, and they are judged apart:

1. **The property** costs at most 5% of stock's speed on the larger models, in every request.
2. **The kernels** that come with it make prompts faster than stock. Stock could take them without the property.

## Builds

llama.cpp `0da96df54` and ik_llama.cpp `4c5bafb0`, GCC 16.2, each with its own release flags for this
CPU. [`build.sh`](llama_batch/build.sh) holds the commands, the full revisions and a SHA-256 of each source
tree. It makes one static program per arm from the same [`model.cpp`](llama_batch/model.cpp). Both projects have
the MIT license. Their sources, the pull request and the models are fetched and never committed.

| Arm | Meaning | Words of a row |
|---|---|---|
| `stock` | llama.cpp as it is, with its repacked kernels, tiles and flash attention | Change with batch and threads |
| `one-order` | The patch, `GGML_CPU_ONE_ORDER=1` | **One set** |
| `minimal` | No new kernels: open [pull request 31504](https://github.com/ggml-org/llama.cpp/pull/31504) at `42177717` with `GGML_CPU_TILED_MM=0`, attention always on the one-query path, cells sorted ([patch](llama_batch/minimal.patch)) | One set for the 1.5B model, the only one it is checked on. Not for F16 files, which the pull request leaves alone |
| `ik` | ik_llama.cpp with flash attention and run-time repacking | Change with batch and threads |
| `single` | `stock` with a micro-batch of one token | One set for one sequence and one number of threads |

**The strongest baseline** for the question "what does the property cost" is `stock`. The fastest engine
here is `ik`. It is a comparison and not a baseline, because for long prompts it rounds Q4_K and Q6_K
weights a second time, to 8 bits with one scale per 256 weights
(`iqk_convert_q4_k_r4_q8_k_r16` in `iqk_gemm_kquants.cpp`). So it computes with other weights
there than for single tokens. `minimal` is what the property costs without new kernels, and `single`
is what a user can do today.

## Workload

| Model | File | Role |
|---|---|---|
| Qwen3-8B, Q4_K_M | 5.03 GB, Apache-2.0, `Qwen/Qwen3-8B-GGUF` at `7c41481f` | **Primary** |
| Qwen2.5-1.5B, Q4_K_M | 1.12 GB, Apache-2.0, `Qwen/Qwen2.5-1.5B-Instruct-GGUF` | **Primary** |
| SmolLM2-135M, Q8_0, Q4_0, BF16 and F16 | 92 to 271 MB, Apache-2.0. `tools/reference.py smol` fetches BF16, `model convert` makes the others | One per matrix kernel |

`FILES` in the [driver](llama_batch_time.py) holds the names and SHA-256 checksums. The files lie in `.local/refs`.

- `p40`, `p512`, `p2048`: a prompt in an empty cache, logits of the last token, micro-batch 512.
- `decode`: 32 single tokens behind 512 cells, logits of each. From 512 cells on, stock splits the
  attention of a single token over the threads.

| Group | Against (blocks) | Role |
|---|---|---|
| `8b-8` | `stock` (10), `ik` (8) | **Primary** against `stock` |
| `1.5b-8` | `stock` (20), `minimal` (10), `ik` (10), `single` for `p512` (4) | **Primary** against `stock` |
| `1.5b-1` | `stock` without `p2048` (10) | One thread |
| `q8_0-8`, `q4_0-8`, `bf16-8`, `f16-8` | `stock` (20) | One per matrix kernel |
| `8b-16` | `stock` (10), `ik` for `p512` and `decode` (6) | Secondary |
| `1.5b-16` | `stock` (20), `minimal` (5), `ik` (5) | Secondary |
| `q8_0-16`, `bf16-16` | `stock` (20) | Secondary |

**Why 8 threads are primary.** The host has 16 cores and other processes run on it. Eight workers fill CPUs 0 to 7,
one group of cores with a common cache. Their siblings 16 to 23 stay idle, and eight cores remain for everything else. With 16
workers each foreign process lands on a sibling or on a core in use, so nobody can make these groups reliable. An
exploratory run showed it on 2026-12-22 at 16:03: with 16 threads 21 of 30 windows broke a limit, with 8 threads 3 of 30.

The groups with 16 threads get at most three tries in each session. If one is not accepted in both, the study says
"not measured officially" and gives no number.

## Protocol

- **Blocks.** A block runs every request once in each arm. The order of the requests and of the
  arms is drawn from a fixed seed. Every 5 blocks, or fewer where a comparison has fewer, start fresh processes
  from fresh copies of the programs.
- **One arm at a time.** Both models of a comparison stay loaded. The idle one is stopped with `SIGSTOP`.
- **Words.** The program hashes the logits of every timed request. An arm must repeat its hash in
  every block. `one-order` and `minimal` must give the same hash with every number of threads
  and in both sessions, or the session fails.
- **Clock.** `steady_clock` around the `llama_decode` calls. Loading, tokens and hashes are not timed.
- **Pins.** `taskset` holds the workers. 8 threads: CPUs 0 to 7, and the driver sleeps on CPU 12. 1 thread: CPU 3, driver on
  CPU 12. 16 threads: CPUs 0 to 15, and the driver sleeps on CPU 31, a sibling of a worker, because no core is left. It wakes
  after each request and counts against the limits. `Session` refuses such a placement for a team, so this driver sets
  the team itself. During the official holds other processes are kept off CPUs 0 to 7 and 16 to 23 as far as possible.
- **Quiet host.** The [limits](README.md#host-activity) for teams in [`trial.py`](trial.py) hold, checked
  between requests, at least half a second apart: no foreign CPU above 70%, no more than 1.25 foreign cores in a
  window or 0.5 in a session, and no more than 10% and 5% on the sibling of any worker. A worker may
  wait for its CPU for at most 1% of the time.
- **A change before any result.** The first draft of the driver sampled every half second, also inside a request and
  while a model loads. Its first hold, on 2026-12-22 at 14:21, was rejected after 3 and 9 seconds, before any ratio existed:
  one process of 60 ms on one of 16 siblings fills 10% of such a window. At 14:27 the driver went back to the
  [protocol](README.md#host-activity), which samples between blocks. All limits stayed as they were. A short burst
  inside a long request now counts for less.
- **Two sessions**, on different days or after a restart, at one revision. No outlier is removed.
- **Parts.** A session has three parts, each with its own quiet hold: the 8B model with 8 threads,
  the other groups with 8 threads and one, and the groups with 16 threads. From the exploratory times each takes about
  8 minutes, and none may take more than 13. A part holds whole groups. The parts of a
  session may run in different holds of one day. Every comparison lies inside one group, so no ratio crosses a hold.
  The reader compares the words across parts and sessions.
- **Repeats.** A group is repeated only if the driver rejects it or the hold ends early. The same command then runs
  the groups that are missing. The driver keeps each earlier attempt under another name, and all are listed.

```sh
benchmarks/llama_batch/build.sh LLAMA IK
python3 -B tests/kernels/llama_batch.py kernel
python3 -B tests/kernels/llama_batch.py defects
record=.local/results/llama-batch-grid.json
python3 -B tests/kernels/llama_batch.py grid --save $record --models .local/refs/smol-{bf16,f16,q8_0,q4_0}.gguf
python3 -B tests/kernels/llama_batch.py grid --save $record --few --positions 400 --arms stock one-order minimal --models .local/refs/qwen2.5*.gguf
python3 -B tests/kernels/llama_batch.py grid --save $record --few --positions 400 --models .local/refs/Qwen3*.gguf
python3 -B benchmarks/llama_batch_time.py --check
# Per session, each command in a quiet hold of its own
python3 -B benchmarks/llama_batch_time.py --part 1 --out .local/results/llama-batch-1
python3 -B benchmarks/llama_batch_time.py --part 2 --out .local/results/llama-batch-1
python3 -B benchmarks/llama_batch_time.py --part 3 --out .local/results/llama-batch-1
python3 -B benchmarks/llama_batch_evidence.py --save --show --grid $record .local/results/llama-batch-{1,2}
```

## Decisions

- **Primary, words**: in the grid of [`llama_batch.py`](../tests/kernels/llama_batch.py) every logit of
  `one-order` is equal in every batch shape, for all six files, and stock differs in at least one shape
  of each.
- **Primary, the property**: `one-order` against `stock` in the 8 cells of the two larger models with 8 threads. It holds if
  the 95% interval of each lies above 0.95 in both sessions.
- **Second claim, the kernels**: the four of these cells with 512 or 2,048 tokens. It holds if each interval lies
  above 1.15 in both sessions.
- A comparison is a loss if its median is below 0.95 in either session. All are listed.
- **What blocks graduation**: one changed word of `one-order`. A primary interval that reaches 0.95 or less. A loss against
  `stock` for a larger model in any accepted group, also with 1 or 16 threads. An unexpected loss against `stock` for a small
  model, until its cause is known and named. A failure of the second claim blocks only that claim.
- **Expected losses.** Against `ik`, prompts of 512 and 2,048 tokens: about 0.75 on the 1.5B model and 0.85 to 0.9 on the 8B
  model. Decoding against `ik`: about 0.98 with 8 threads, which is no loss by the rule, and 0.93 with 16. Against `stock`
  with 8 threads or 1: **none**. With 16 threads: decoding of BF16, about 0.92, and the 135M model in Q8_0 for `p40` and
  `decode`, about 0.91 to 0.96. That model is so small that waiting for the other threads decides.
- **Not measured**: the 8B model with one thread, other micro-batches than 512, several sequences at once (the grid
  checks their words, not their speed), experts, other CPUs.

## Numbers that guided this plan

All are exploratory and none is evidence. "Limits" says what the host checks of the driver would have decided.

| Run | Limits | Result, stock's time divided by the time of this work |
|---|---|---|
| 8B, 8 threads, 2 blocks, 2026-12-22 16:16 | Kept | `p40` 1.78, `p512` 2.13, `p2048` 2.08, `decode` 1.005. Against `ik`: 1.86, 0.86, 0.90, 0.98 |
| 8B, 8 threads, 7 blocks, 16:04 | **Exceeded**, 3 of 30 windows | `p512` 2.11, `decode` 1.006 |
| 8B, 16 threads, 7 blocks, 16:03 | **Exceeded**, 21 of 30 windows | `p512` 1.94, `decode` 0.998 |
| 135M, 8 threads, 20 blocks, 16:14 | **Exceeded** in each group | `decode`: Q8_0 0.994, Q4_0 1.11, BF16 1.015, F16 1.03. Prompts 1.04 to 2.15 |
| 1.5B, `llama-bench`, two runs of an earlier build | Not checked | 8 threads: prompts 1.83 to 1.93, `decode` 1.00. 16 threads: prompts 1.54 to 1.92, `decode` 0.97 and 0.98. 1 thread: prompts 1.93 to 1.98, `decode` 1.72 and 1.76 |
| 1.5B, `ik` in the same runs | Not checked | This work is at 0.73 to 0.78 of `ik` for `p512` and `p2048` with 8 and 16 threads |
| 135M, 16 threads, the same runs | Not checked | Q8_0 `p40` 0.94 and 0.91, `decode` 0.96 and 0.95. BF16 `decode` 0.92, after a repair between the runs |
