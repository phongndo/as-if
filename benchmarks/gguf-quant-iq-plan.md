# llama-quantize for IQ types with the scale search in lanes: plan

Written on 2026-12-23, after one screen of the final patch on the full model and one exploratory block on the quarter, and before any official run.
This plan extends the [plan for the K types](gguf-quant-plan.md). Builds, workload, protocol, pins, link orders, parts and exclusions are
the same unless this page says otherwise. One [driver](gguf_quant_time.py) and one [reader](gguf_quant_evidence.py) serve both.

**Question.** For the types IQ2_XXS, IQ2_XS, IQ2_S, IQ3_XXS and IQ3_S llama.cpp tries 13 to 31 scales for each block of 16 or 32 weights. For
every scale it looks for the best of several neighbours in a table of allowed points. The [patch](gguf_quant/iq/lanes.patch) handles
eight scales at once and writes the same file, byte for byte. How much faster is the whole tool?

## Arms

| Arm | Meaning |
|---|---|
| `clones-gcc` | **The baseline**: stock with the patch for the K types and its AVX2 copies. An IQ file holds K-quant matrices too, so a comparison with plain stock would count the gain of that patch again |
| `iq-lanes-gcc` | **The patch**: plain C on top of `lanes`, no flag, no intrinsics |
| `iq-clones-gcc` | **The patch with copies**: the same on top of `clones`. The searches get the attribute that `clones` has |

The stock sources hold llama.cpp's pull request 31910, a cache for the IQ2 search, so the baseline has it too.

**The program under test must be the new build.** An early check of this work compared stock with itself: a compiler had failed, a copy of stock lay
under the candidate's name, and equal bytes looked like a pass. So [`iq/build.sh`](gguf_quant/iq/build.sh) deletes its programs before it starts. And before any test or
timing [`gguf_quant_iq.py`](../tests/kernels/gguf_quant_iq.py) requires that every program has the hash in the record that the build wrote last, that no two
programs are equal, and that the functions `iq2_scale_search` and `iq3_scale_search` are in every patched program and in no other. The reader requires different programs in every part.
[Unit tests](test_gguf_quant_iq_evidence.py) plant stock under the candidate's name, with a valid record, and must be refused.

## Workload

The model of the K plan, cut to **a quarter**, and its whole importance matrix. The quarter holds these tensors, with unchanged weights:

- every tensor of the layers 0 to 6, of 28 layers,
- the first 37,984 of the 151,936 rows of `token_embd.weight`,
- `output_norm.weight`. The model has no output matrix of its own.

That is 25.0% of the weights. The [driver](gguf_quant_time.py) makes the file with `cut` of the K plan's test and checks its SHA-256.

**Why not the full model.** A block of three runs takes 47 to 61 seconds with it (table at the end). A part should last 20 to 30 seconds, because this host voids about one session a minute.

**The quarter should favour the baseline.** Some work does not shrink with the model: reading the vocabulary and building the tables of neighbours for each type. Both arms do it, the patch
does not make it faster, and it weighs four times as much. One exploratory block on the quarter agrees: all six factors are smaller than on the full model (second table at the end). The times of the full model at the end of this page are a **screen**, one run each, and no evidence.

**The mix of types.** With a matrix, `llama-quant.cpp` chooses the types of IQ3_XXS and IQ3_S files without looking at the number of the layer, so every layer of the quarter gets the types it has in the full model.
An IQ2_S file differs: the first eighth of the `ffn_down` matrices becomes IQ3_S. That is 3 of 28 in the full model and none of 7 in the quarter.

| Cell, most important first | Threads | Arms | Parts | Role |
|---|---:|---|---:|---|
| `iq3_xxs-matrix` | 8 | all three | 15 | **Primary** for both patched arms |
| `iq3_s-matrix` | 8 | all three | 15 | **Primary** for both patched arms |
| `iq2_s-matrix` | 8 | all three | 15 | **Secondary**. The study states its number whatever it is |

Each part has two blocks. By the exploratory block a part runs the programs for 33, 24 and 28 seconds in the order of the table, and the 45 parts of a session for 21 minutes. All three cells have the matrix, because without one
`llama-quantize` refuses IQ3_XXS and IQ2_S. IQ3_S works without one too, and only its bytes are checked.

**IQ2_XXS and IQ2_XS were measured in the screen below and are not claimed.** Each type had to reach both 1.5 times in plain C and 2.0 times with the copies there, and they did not.
**IQ2_S passed closely**, with 1.54 times in plain C. Its tables of neighbours take the longest to set up, so in the quarter it may fall below 1.5. One exploratory block there gave 1.49. That is why it is secondary.

## Decisions

- **Primary, bytes**: every file has the SHA-256 of the baseline's. That covers the timed files, and the file types with IQ matrices of a small model (one layer, 4,096 rows of the embedding), with 1 and
  16 threads, from all ten programs, stock among them.
- **Primary, time**: in both sessions and for each primary cell the lower end of the 95% interval, and the median of each link order, lie above **1.5** for
  `iq-lanes-gcc` and above **2.0** for `iq-clones-gcc`. These limits were set before the final patch was timed.
- **Losses**: the rule of the K plan, for each patched arm by itself. Two of the six groups of a session with a median below 0.95 block graduation. `iq2_s-matrix` has one link order and so three groups, and there two of the three block.
- **Exploratory only**: the full model, 1, 16 and 32 threads, Clang's build, AVX-512 copies, and versions with intrinsics.
- **Not measured**: other CPUs, Arm, other models.

```sh
nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/gguf_quant/build.sh LLAMA
nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/gguf_quant/iq/build.sh
for check in kernel defects objects sanitizer; do python3 -B tests/kernels/gguf_quant_iq.py $check; done
record=.local/results/gguf-quant-iq-files.json
python3 -B tests/kernels/gguf_quant_iq.py files --save $record
python3 -B benchmarks/gguf_quant_time.py --check --iq
python3 -B benchmarks/parts.py .local/results/gguf-quant-iq-1/iq3_xxs-matrix 30 -- python3 -B benchmarks/gguf_quant_time.py iq3_xxs-matrix
python3 -B benchmarks/gguf_quant_evidence.py --iq --files $record --save .local/results/gguf-quant-iq-{1,2}
```

## 2026-12-24: the options of the build

The programs of this study come from `build.sh` and `iq/build.sh` in this repository's Nix shell, whose compilers add options that a release of llama.cpp does not have. The K study stopped a session
[for that reason](gguf-quant-plan.md#2026-12-24-the-first-session-does-not-count). The same rule, set before the test, holds here: if the options move a ratio by more than 3%, the first session does
not count. An exploratory test ran three blocks for each cell with every program built twice, with equal files. [`hardening.json`](evidence/hardening.json) holds every time:

| Baseline's time / the patch's time, GCC | `iq-lanes-gcc` | without the options | `iq-clones-gcc` | without the options |
|---|---:|---:|---:|---:|
| `iq3_xxs-matrix` | 2.074 | 2.086, +0.6% | 2.680 | 2.705, +0.9% |
| `iq3_s-matrix` | 2.088 | 2.114, +1.2% | 2.747 | 2.764, +0.6% |
| `iq2_s-matrix` | 1.487 | 1.527, +2.6% | 2.033 | 2.068, +1.7% |

No ratio moves by more than 3%, so the first session counts and the second one runs the same programs. All six ratios are larger without the options, so the options make the measured gains
smaller. By CPU time in place of wall time the largest change is 1.8% in the primary cells and 2.9% for `iq-lanes-gcc` in IQ2_S. So IQ2_S, the secondary cell, lies at the limit: in one of its three blocks
the ratio moved by 3.2%, and three blocks cannot separate 2.9% from 3%. Other work ran on the host during one block of IQ2_S. Its times do not stand out.

The same job with Clang's builds was disturbed: the same program ran for 6.3 to 7.9 s in different blocks. The record holds it, and no conclusion rests on it. No session times these builds.

The reader takes only parts of this build. It refuses a part whose programs come from [`release.sh`](gguf_quant/release.sh), as it refuses a part of the K study whose programs do not.
The checks of the code (`kernel`, `defects`, `sanitizer`) compile the patch with the options of a release, and the checks of whole programs (`objects`, `files`) use the programs of the study.

## 2026-12-24: rules settled before the second session

The [rules that the K plan settled](gguf-quant-plan.md#2026-12-24-rules-settled-before-the-first-session-that-counts) on this day hold here too: another day, the 45 minutes, the losses and the interval. Session 1 ran on 2026-12-23, and no time of it was used for them.
All or nothing means here: if one of the two patched arms misses its limit in one primary cell in one session, the claim fails as a whole, for both arms. The page keeps the numbers.

## 2026-12-24: after the second session

- The command above says 30 parts for `iq3_xxs-matrix`. The cell has 15, as the table of the cells says, and both sessions ran 15.
- The second session ran in two leases, 42 parts from 16:00 and the last three from 17:00 (UTC-8), as the K plan allows. One try was excluded for another process, and the part ran again.
- The reader has one more check since then: no cell may start before the one before it has all its parts. Both sessions pass it, and its output did not change.
- The [results](../docs/gguf-quant.md#the-iq-types) hold all limits of this plan.

## Numbers that guided this plan

Exploratory, one run each of the whole tool on the **full** model with the importance matrix, 8 threads (not archived). None is evidence.

| File type | `clones-gcc` | `iq-lanes-gcc` | `iq-clones-gcc` | In the study |
|---|---:|---:|---:|---|
| IQ3_XXS | 33.98 s | 15.18 s, 2.24 times | 11.47 s, 2.96 times | primary |
| IQ3_S | 25.94 s | 12.09 s, 2.14 times | 9.06 s, 2.86 times | primary |
| IQ2_S | 24.39 s | 15.79 s, 1.54 times | 11.25 s, 2.17 times | secondary |
| IQ2_XS | 22.65 s | 15.63 s, 1.45 times | 11.07 s, 2.04 times | not claimed |
| IQ2_XXS | 16.77 s | 11.22 s, 1.495 times | 9.04 s, 1.86 times | not claimed |

One exploratory block on the **quarter** with the programs of this plan, one run each (not archived):

| File type | `clones-gcc` | `iq-lanes-gcc` | `iq-clones-gcc` |
|---|---:|---:|---:|
| IQ3_XXS | 8.95 s | 4.31 s, 2.08 times | 3.36 s, 2.67 times |
| IQ3_S | 6.60 s | 3.14 s, 2.10 times | 2.36 s, 2.80 times |
| IQ2_S | 6.36 s | 4.27 s, 1.49 times | 3.11 s, 2.05 times |

For each type the three arms have the same order as on the full model. The two IQ3 types change places: on the full model IQ3_XXS gains a little more, on the quarter IQ3_S.
The limits stay as they were set before these runs.

An earlier version of the patch with AVX2 intrinsics needed 10.20 s for IQ3_XXS, and one with AVX-512 intrinsics 8.42 s.
