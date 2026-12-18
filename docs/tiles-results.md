# BF16 tiles in SmolLM2: fixed pitches and larger batches

On one Ryzen 9 9950X core, the 4×3 assembly kernel took **44.70–44.99 ms**
for 64-token prefill, down from **124.86–126.37 ms** with ggml's forced
row fallback. Both arms used vector attention, reproduced the final logits of
sequential evaluation byte for byte and returned the same greedy choice.
The paired speedup was **2.78–2.81×**. Relative to our fixed 4×3 intrinsics
control the speedup was **1.10–1.11×**.

Stock batching uses a different reduction order and can
[change the greedy choice](matrix.md). Preserving that order instead,
the 6×4 intrinsics path took **36.21–36.41 ms**, a **1.27×** speedup
over stock. The two speedups answer different questions.

## What was compared

* [Frozen plan and amendment](../benchmarks/tiles-plan.md), revision
  `736b5ab286d1523fb320fac7de84f8fed8fb0b0f`. The [pinned model and
  unmodified shared libraries](llama.md) stayed fixed. One worker,
  teacher-forced token IDs, stock BF16 conversion. The driver times
  `llama_process`, synchronization and the logit copy. It excludes load,
  tokenization, KV clear, transport, monitoring and verification.
* Each command checks every requested binary32 logit against a separate
  process running the corresponding original calculation. The 41-token
  seed-29 case preserved choice 2049. The [trace and graph tests](matrix.md#extended-tests)
  check intermediate matrices, shapes and fallbacks separately. The timed
  builds check aggregate dispatch counts against the pinned model's
  shapes and reject recomputation. The NaN test runs on the intrinsics
  paths. These sequences stay below the 512-position threshold for
  [split-KV attention](matrix.md#where-the-calculations-differ). No result
  here establishes agreement when the reference splits the KV reduction.
* The [machine-code theorems](x86.md#from-individual-tiles-to-whole-matrices)
  cover decoded assembly tiles composed with a modeled panel traversal
  and decoded `ggml_vec_dot_bf16` calls. The proof requires exact pitches,
  shapes, memory regions and floating-point controls. The compiled caller,
  intrinsics, attention and end-to-end logit comparisons have test evidence.
  These runs exercise pitches 576 and 1,536. The additional pitch 64 has
  separate proof, hardware and graph checks.
* Linux 6.18.67, microcode `0xb404035`, `amd-pstate-epp` with the existing
  `performance` governor. Clang 23.1.5, `-O3 -march=native -fno-fast-math
  -ffp-contract=off -fno-lto`. For the two link orders the same driver,
  interposer, products and assembly are linked in opposite order. The
  [build rules](../benchmarks/llama.mk) list the complete commands.

Each row below spans six separate estimates: seeds 11, 29 and 47 in both
layouts. Times are medians per sequence. Speedup is the median of 30 paired
baseline/candidate ratios, randomized within each block. Values below one
mean a slower candidate. The ranges show variation over configurations.
Use the [mode key](matrix.md#fixed-pitch-and-larger-tiles) for dispatch
details. Prefixes have 64 tokens and return final logits unless specified.

### Primary comparison

The [primary archive](../benchmarks/evidence/tiles-repro.tar.gz) compares
forced fallback (2) with 4×3 assembly (C). These are the six individual
paired medians with 95% percentile intervals from 10,000 block resamples:

| Seed | First link order | Reversed |
|---|---:|---:|
| 11 | 2.8083 [2.8062, 2.8141] | 2.7926 [2.7888, 2.7949] |
| 29 | 2.8049 [2.8010, 2.8104] | 2.7844 [2.7807, 2.7898] |
| 47 | 2.7914 [2.7784, 2.8047] | 2.7911 [2.7886, 2.7939] |

All other comparisons are secondary. Intervals assume independent blocks,
with no adjustment for multiple comparisons. This study covers one machine,
one model and one CPU worker.

## Sequential arithmetic, batched execution

| Suite | Modes | Baseline ms | Candidate ms | Paired speedup |
|---|---|---:|---:|---:|
| `repro` | 2 → C | 124.864–126.375 | 44.704–44.990 | 2.7844–2.8083× |
| `direct` | 7 → C | 112.609–115.015 | 44.616–45.372 | 2.5059–2.5354× |
| `prior` | 6 → C | 52.053–52.660 | 44.270–44.732 | 1.1723–1.1784× |
| `merge` | 5 → A | 52.949–53.482 | 50.869–51.598 | 1.0333–1.0438× |
| `pitch` | A → B | 51.258–51.657 | 48.478–48.882 | 1.0563–1.0591× |
| `shape` | B → C | 48.943–49.288 | 44.387–44.761 | 1.0993–1.1029× |
| `six` | B → D | 48.431–48.783 | 47.437–47.897 | 1.0177–1.0213× |
| `equal` | D → C | 47.637–48.084 | 44.240–44.631 | 1.0767–1.0801× |
| `trees42` | G → B | 51.869–52.362 | 48.566–49.083 | 1.0661–1.0688× |
| `trees43` | H → C | 48.747–49.488 | 44.280–44.650 | 1.1042–1.1074× |
| `trees62` | I → D | 49.799–50.329 | 47.654–48.114 | 1.0433–1.0476× |
| `short` | L → C | 53.616–54.641 | 44.513–45.633 | 1.1968–1.2042× |
| `tall` | M → C | 57.146–57.772 | 44.951–45.560 | 1.2678–1.2743× |
| `aligned` | B → C | 48.515–49.011 | 42.926–43.393 | 1.1272–1.1289× |
| `overlap` | B → C | 49.974–50.574 | 44.625–45.112 | 1.1180–1.1197× |
| `odd` | 2 → C | 80.974–81.632 | 29.403–29.545 | 2.7522–2.7738× |

Calling the linked row dot directly (7) improves on fallback, but
processing several outputs per call still buys over 2.5× relative to
that control. Most of the primary improvement is already present in
the [earlier 4×2 intrinsics](matrix.md#whole-model-timing) (6).
The narrow merge retains the positive-zero addition. The `pitch` pair
also changes the register layout. The `trees` comparisons change the
reduction code, instruction scheduling and NaN check together.

4×3 beats 6×2 despite computing an extra 303,744 discarded dots. Both
tiles produce twelve results per call. At widths 63 and 65 (`aligned`,
`overlap`) 4×3 discards zero and one column respectively per last tile
and also beats 4×2. `odd` uses 41 tokens. Changing only the panel height
in the 4×3 path has a large effect: using one tile row (L) or all rows (M)
costs more than the default of four tile rows for 576 and two for 1,536.

For code size, `llvm-nm -S build/fixed.o` gives 916, 916 and 922 bytes
for the three 4×3 symbols at pitches 64, 576 and 1,536. The corresponding
`plain_as_if_bf16_4x3_*` symbols in `build/product.o` use 1,533, 1,582 and
1,588 bytes. Across all 15 symbols, totals are 12,684 and 20,776 bytes
respectively, excluding the interposer and shared caller. The compiled
`fixed` dispatch and panel code itself occupies 12,679 bytes.

## Single columns and combined policies

| Suite | Modes | Baseline ms | Candidate ms | Paired speedup |
|---|---|---:|---:|---:|
| `one` | 2 → F | 6.423–6.493 | 5.650–5.689 | 1.1325–1.1490× |
| `linked` | O → F | 5.934–6.146 | 5.623–5.765 | 1.0485–1.0752× |
| `height` | E → F | 5.503–5.530 | 5.682–5.716 | 0.9626–0.9706× |
| `trees8` | J → E | 6.281–6.823 | 5.678–6.183 | 1.1020–1.1092× |
| `trees12` | K → F | 6.214–6.552 | 5.633–5.799 | 1.1025–1.1288× |
| `decode` | 2 → F | 49.873–51.431 | 44.737–45.033 | 1.1091–1.1439× |
| `decode8` | E → F | 43.016–46.485 | 44.727–45.284 | 0.9586–1.0311× |
| `combo` | 2 → N | 58.603–59.978 | 37.050–37.277 | 1.5764–1.6114× |
| `mix8` | U → N | 36.169–36.362 | 37.115–37.321 | 0.9727–0.9786× |
| `mixtree` | V → N | 41.499–42.497 | 37.251–37.682 | 1.1147–1.1328× |
| `mixed` | 2 → N | 125.286–126.245 | 44.575–45.159 | 2.7860–2.8144× |
| `last` | C → N | 44.222–44.865 | 43.981–44.587 | 1.0051–1.0062× |
| `serial` | S → N | 404.178–429.605 | 54.597–54.891 | 7.3845–7.8589× |

The first five rows use one token. The 12×1 kernel (F) improved on the
original row fallback, but one interval against direct calls (O) includes
parity. **8×1 (E) beat 12×1** in all six single-token comparisons. Over
eight single-token calls (`decode`, `decode8`) four intervals favor 8×1
and two include parity in the head-to-head comparison.

For 16 tokens followed by four individual steps (`combo`, `mix8`,
`mixtree`), the 8×1 policy U beat the 12×1 policy N every time. Both use
4×3 on wide products. `mixed` and `last` use the usual 64-token prefix.
Updating the four remaining single-column products in mode C buys only
about half a percent (`last`).

The [all-position comparison](../benchmarks/evidence/tiles-serial.tar.gz)
returns 64 × 49,152 logits per arm, matching all 12,582,912 bytes each
time. Its 7.38–7.86× gain includes batching and weight reuse. It applies
when all input IDs are already known. Autoregressive generation depends
on previous outputs, so these timings cannot predict that speedup for
generating 64 new tokens.

## Stock batch arithmetic

| Suite | Modes | Baseline ms | Candidate ms | Paired speedup |
|---|---|---:|---:|---:|
| `stock46` | 0 → P | 45.979–46.161 | 36.963–37.228 | 1.2374–1.2486× |
| `stock64` | 0 → Q | 46.068–46.222 | 36.212–36.407 | 1.2689–1.2724× |
| `batch46` | 8 → P | 38.667–39.038 | 36.880–37.229 | 1.0477–1.0566× |
| `batch64` | 8 → Q | 38.836–39.242 | 36.147–36.427 | 1.0722–1.0772× |
| `pack44` | 9 → 8 | 40.568–40.681 | 38.755–39.061 | 1.0412–1.0493× |
| `pack46` | R → P | 40.635–40.732 | 36.810–37.020 | 1.1000–1.1051× |
| `pack64` | T → Q | 38.347–38.511 | 36.005–36.178 | 1.0601–1.0663× |

All seven pairs keep the library's usual attention decision. The 4×6 (P)
and 6×4 (Q) implementations use one accumulation chain per output. Both
improve on stock and the earlier packed 4×4 (8). All three packed paths
improve on their separate-tree controls. Q and T need the
[multiple-of-twelve row guard](matrix.md#a-guard-that-depends-on-the-reference).

## Replay and exclusions

```sh
python3 -B benchmarks/tiles_evidence.py --show
python3 -B benchmarks/record.py benchmarks/evidence/tiles-repro.tar.gz --show
```

Select any `tiles-<suite>.tar.gz` in the second command for the six
individual estimates. The [study checker](../benchmarks/tiles_evidence.py)
replays all 6,480 randomized pairs and checks 14,256 inference-thread
observations, including setup commands. It checks all 48 reference hashes
and the 14-artifact map against the frozen values. The archives record
observations; replaying them cannot authenticate the host or the code.

Two initial `repro` sessions exceeded the controller's 1% runnable-wait
threshold while sharing CPU 11 with the child. Both were discarded in full.
The [amendment](../benchmarks/tiles-plan.md#controller-placement-amendment)
moved the controller to CPU 6 before restarting. Inference stayed on CPU 11
(sibling 27), and controller activity counted against the original foreign
load limits. All 36 restarted suites passed on their first attempt. Maximum
wait fractions in complete windows were 0.526% for the controller and
0.040% for inference. Maximum off-target load was 0.831 cores in a window
and 0.112 cores across a session.
