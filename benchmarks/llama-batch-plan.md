# One order for every batch in llama.cpp: plan

Written on 2026-12-22, before the runs. Changed on 2026-12-23, after six groups of the first session and before
every other run, as [What changed](#what-changed) says. Exploratory screens on the same machine guided it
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

A round with 16 threads gets at most 20 tries in each session. When one has used them up, its group ends there.
This rule was [added later](#what-changed). If a group is not complete in both sessions, the study says that it was not
completed, names the number of tries, and gives no time.

## Protocol

- **Blocks.** A block runs every request once in each arm. The order of the requests and of the
  arms is drawn from a fixed seed. Every 5 blocks, or fewer where a comparison has fewer or a round is split,
  start fresh processes from fresh copies of the programs.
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
- **Two sessions**, on different days or after a restart, at one revision except for the six groups that were
  accepted before the [change](#what-changed). No outlier is removed.
  The reader compares the last `utc_end` of a group in session 1 with the first `utc_start` in session 2. The second must lie
  on a later day in Pacific Standard Time (UTC−8), the time of the host. The manifests hold UTC and do not name the zone.
  Neither whole groups nor rounds record when the host was started. So no manifest can show a restart, and the reader
  refuses two sessions on one day, also after a restart.
- **Rounds.** The blocks that share their processes are one round. A round is a session of its own, with its own
  manifest, all limits above and its raw rows. A group is complete with all its rounds, and the
  [reader](llama_batch_evidence.py) joins their rows in the order of this plan before it computes a median or an interval.
  Every ratio is taken inside one block. The reader compares the words of all rounds, groups and sessions.
- **Repeats.** A round is repeated only if a limit of the host rejects it or the hold ends inside it. The driver prints
  no time, so nobody can choose. Any other failure, such as a changed word, stops it until the cause is known.
  Each rejected try is kept, and the reader counts them all.

```sh
benchmarks/llama_batch/build.sh LLAMA IK
python3 -B tests/kernels/llama_batch.py kernel
python3 -B tests/kernels/llama_batch.py defects
record=.local/results/llama-batch-grid.json
python3 -B tests/kernels/llama_batch.py grid --save $record --models .local/refs/smol-{bf16,f16,q8_0,q4_0}.gguf
python3 -B tests/kernels/llama_batch.py grid --save $record --few --positions 400 --arms stock one-order minimal --models .local/refs/qwen2.5*.gguf
python3 -B tests/kernels/llama_batch.py grid --save $record --few --positions 400 --models .local/refs/Qwen3*.gguf
python3 -B benchmarks/llama_batch_time.py --check
# One session. Repeat the command, each time in a quiet hold, while it ends with status 3.
python3 -B benchmarks/llama_batch_time.py --out .local/results/llama-batch-1 --seconds 600
python3 -B benchmarks/llama_batch_evidence.py --save --show --grid $record .local/results/llama-batch-{1,2}
```

## What changed

Changed on 2026-12-23. The models, the baselines, the requests, the number of blocks, the seeds, the order of the arms, the limits
of the host, the primary cells and every decision below are those of 2026-12-22. New are the unit that the host accepts or
rejects, and the tries of the groups with 16 threads.

**Why.** The first plan accepted or rejected whole groups. Session 1 at `0e335e8e` accepted `8b-8`, `1.5b-1`, `q8_0-8`,
`q4_0-8`, `bf16-8` and `f16-8`. It rejected 23 tries:

| Groups | Rejected | Reason |
|---|---:|---|
| `1.5b-8` | 7 | Five windows with a busy sibling, two workers that waited for their CPU for 1.9% and 3.8% of a request |
| `bf16-8`, `f16-8`, `q4_0-8`, each accepted later | 4 | A window with a busy sibling |
| `8b-16`, `1.5b-16`, `q8_0-16`, `bf16-16` | 12, three each | A window with a busy sibling, and in one case also 1.39 foreign cores |

The busy windows lasted 0.5 to 4.2 seconds. With 8 threads the host rejected a try after 64 seconds on average (11 in 704 s), and
`1.5b-8` needs more than four minutes by estimate. With 16 threads it was 2.9 seconds (12 in 34 s).

**What was known.** No rejected try had finished a comparison, so none has a ratio, a median or a row of times. Two reasons
name the length of a single request, because the first driver wrote a wait as a part of it: a `decode` of `one-order` with
654 ms and one of `stock` with 645 ms. They were read when these reasons were counted. The new driver writes such a wait in percent.
The lengths of the windows were read too. A window can be one long request, but its record does not name the arm.
The results of the six accepted groups are known. Only the length of their blocks was used here, to choose the size of a round.

**Rounds.** One round has the blocks that shared their processes before, usually five. Three kinds are longer than about
40 seconds and are split. The order of the arms depends on group, baseline and block only, so it does not change.

| Rounds | Blocks in each | Seconds |
|---|---|---|
| 8B, all baselines | 1 | 31 and 21 with 8 threads |
| 1.5B, one thread | 3, then 2 | 30 and 22 |
| 1.5B, `single` | 2 | About 26 |
| 1.5B, other baselines | 5 | About 21 to 35 |
| 135M | 5 | 4 to 7 |

The first, second and last row follow from the accepted groups, without the loading of the models. The others are estimates.

**The warm-up.** In every round each new process answers one `p512` before the first block. It is not recorded,
and its window counts for the limits. So a split round has a warm-up of its own, where five blocks shared one before.
More blocks now start from fresh processes, which adds the differences between processes to an interval that hardly saw them.

**Which form counts.** The six accepted groups of session 1 stay whole, at `0e335e8e`. `1.5b-8` of session 1, all of session 2 and
all groups with 16 threads consist of rounds, at one later revision. The reader accepts no other mix.

**16 threads. A rule added later.** The first plan gave these groups three tries, and session 1 had used them up. As rounds
they get 20 tries for each round, at least two seconds apart. The rule was added after those tries and confirmed on 2026-12-23. They stay secondary.
At 2.9 seconds between rejections a round of the 135M model passes about once in six tries, and one of the larger models of
20 seconds or more about once in a thousand. So `8b-16` and `1.5b-16` will be measured only if the host is much quieter.
In session 1 the first round of `8b-16` then had seven rejected tries, and an eighth ended with its hold. Since then
`8b-16` and `1.5b-16` are not tried again unless the other work of this project on the host is paused.

**Days.** Session 1 of `1.5b-8` was completed as rounds on 2026-12-23, from 01:03 to 01:09. So its session 2 waits for 2026-12-24.
The check of the days in the reader was added after that, and the driver did not change.

**The driver's own load.** In one of the twelve tries with 16 threads the only busy sibling was CPU 31, on which the driver itself sleeps.
What ran there is not recorded. A rehearsal with programs that only sleep shows less than 0.5% of a CPU for the driver.
Now every window records the processor time of the driver. A limit that it breaks alone is a failure, and no repeat follows.
The copies of the programs are written before a round starts. `--check` rehearses the first block of each baseline as a
real round with every limit. The driver has no mode without them.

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
