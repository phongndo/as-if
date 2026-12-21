# Which BF16 conversion does llama.cpp run?

## Reproduction

Linux x86-64, AVX-512 BF16. These optional targets use external data.
The first line fetches pinned public inputs into `.local/`, builds
unmodified shared libraries in `build/llama` and retains the upstream
license. No remote inference or model-supplied code is involved.

```sh
make llama-build smol-fetch
make ggml-rows schedules smol-check
```

* llama.cpp [9f7ebbcb92](https://github.com/ggml-org/llama.cpp/tree/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567),
  ggml 1.3.0, MIT. Source archive SHA-256
  `f3b12de7745eba590efba5f025769c93b289393d8d79f1cd6de1ca216eb4b787`.
  The extracted archive lacks `.git`, so ggml reports its commit as
  `unknown`. [The fetcher](../tools/reference.py) checks the archive
  and selected Git blob IDs.
* [SmolLM2-135M-Instruct](https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct),
  [Alcoft BF16 GGUF](https://huggingface.co/Alcoft/SmolLM2-135M-Instruct-GGUF/tree/bd2155e8c614fea6765fb5fc014d8ca99e4c746e),
  Apache-2.0 per both model cards. 270,885,856 bytes, SHA-256
  `bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca`.
* Ryzen 9 9950X, microcode `0xb404035`, Clang 23.1.5,
  `-O3 -DNDEBUG -march=native -fno-fast-math -ffp-contract=off -fno-lto`,
  CPU only, no OpenMP or external BLAS. [Build recipe](../benchmarks/llama.mk).
  `build/llama/compile_commands.json` records each compilation.

## Library paths

The [row test](../tests/kernels/ggml.c) places `0x00010000` at both
ends. The public `ggml_fp32_to_bf16_row` uses `VCVTNE2PS2BF16` in full
groups and a separate remainder. Each reference and CPU result was
`0001`. Public results, first/last:

| length | 31 | 32 | 33 | 63 | 64 | 65 |
|---|---|---|---|---|---|---|
| public | 1/1 | 0/0 | 0/1 | 0/1 | 0/0 | 0/1 |

All three entry points matched their respective expectations on the
393,217-word corpus. The CPU backend has [its own converter](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/ggml-cpu.c#L3776-L3781)
in the [BF16 type table](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/ggml/src/ggml-cpu/ggml-cpu.c#L404-L408).
The CPU function and `ggml_fp32_to_bf16_row_ref` each compiled to
686 bytes with packed integer operations. The public function occupied
784 bytes. Inspect `build/ggml-{base,cpu}.dis`.

## Dynamic counts and output checks

[The driver](../benchmarks/llama.c) sets one worker, a 256-token context,
`n_batch = n_ubatch = 128` and zero GPU layers. The trace executable
defines symbols for the three converters, calls the original through
`RTLD_NEXT` or selects a candidate at the CPU entry, and asserts the
type-table binding. A separate executable has no overrides. Counts refer
to intercepted calls; direct internal calls or inlining may be invisible.
The trace checks each CPU output word against an independent oracle.

First test on the 9950X with the `pair64` [assembly schedule](../experiments/bf16/schedule.S),
three input sequences per configuration (seeds 11, 29, 47). Counts per
sequence were identical for stock and candidate and across the seeds.

| phase | CPU calls | FP32 elements | observed row lengths |
|---|---:|---:|---:|
| prefill 16 | 3,316 | 2,356,416 | 576–1,536 |
| following 4 decode steps | 844 | 601,344 | 576–1,536 |
| prefill 64 | 13,252 | 9,415,872 | 576–1,536 |

No public or reference calls were observed. No zero, subnormal or
nonfinite inputs appeared at the CPU converter. The logit bytes matched
the unmodified executable after every batch (983,040 bytes for 16+4 and
196,608 for 64; final token of each batch). [Replay](../benchmarks/llama.py)
prints every token and logit SHA-256. For seed 11, 64-token input
`313cb99a96d06510a782b871ae0e5b81d7b5aeaa91c0e10b098aa0f4e17ba233`
gave logits `84c0acbd756eead14dce4c3622b5dbd6b943b3e3185833019444584b8132e4da`.

Replay the initial schedule with `make build/smol-trace-pair64` followed
by `python3 -B benchmarks/llama.py --check --pair64`. `make smol-check`
now uses the [selected assembly function](x86.md#316-byte-packed-bf16-function)
and checks the linked and mapped bytes in both interposing executables.

These observations establish a live optimization site. They provide
no evidence of subnormal loss on this inference path. See the separate
[timing plan](../benchmarks/smol-plan.md).

[A separate experiment](matrix.md) traces BF16 matrix dispatch and CPU
attention. It includes a next-token change with identical input IDs and
weights when switching from one-token to batched evaluation.

## Time saved by conversion alone

On the [planned whole-model tests](../benchmarks/smol-plan.md), the fast
row conversion saved about two tenths of a percent on 64-token prefill.
The trace establishes frequent use, but each row is short relative to
the work of multiplying the matrices. Both arms keep the same indirect
call, stock matrix dispatch and attention. The times below are median
ms per sequence. Brackets are [per-cell bootstrap intervals](../benchmarks/README.md#statistics)
for the paired ratio. They assume independent blocks.

| Tokens | Seed | Stock | Candidate | Stock / candidate |
|---|---:|---:|---:|---:|
| 64 | 11 | 46.448 | 46.355 | 1.0018 [1.0006, 1.0027] |
| 64 | 29 | 46.294 | 46.187 | 1.0025 [1.0017, 1.0029] |
| 64 | 47 | 46.110 | 46.032 | 1.0023 [1.0013, 1.0029] |
| 16+4 | 11 | 40.669 | 40.629 | 1.0017 [0.9993, 1.0032] |
| 16+4 | 29 | 41.028 | 41.002 | 1.0007 [0.9997, 1.0029] |
| 16+4 | 47 | 40.381 | 40.316 | 1.0017 [1.0010, 1.0038] |

[Raw paired blocks](../benchmarks/evidence/smol.tar.gz), revision
`7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c`. One executable layout,
30 pairs per case. Two earlier sessions were excluded on host activity
(peak 88% of one other CPU, then 2.20 other CPUs combined). Two of
the three 16+4 intervals include parity. The [matrix trials](matrix.md#whole-model-timing)
retain this stock converter to isolate changes elsewhere in inference.
