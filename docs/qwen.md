# Where Qwen3 changes its mind

[Replay](#replay) · [Schedule evidence](../tests/inference/qwen/evidence/index.json) · [SmolLM2 single-key experiment](inference-audit.md#an-invisible-rotary-key-can-change-a-later-decision) · [Exact decision bounds](exact-head.md)

## A changed decision after the cache was built

CLM-027, reproduced under stated assumptions. A Qwen3-8B
continuation on the Ryzen 9 9950X changes when only the prefill attention
implementation changes. The first two greedy choices agree. The third
choice differs even though both runs now use the same decoder. Exact sums
of the final dot products separate a change in hidden state from a
second change due to ties at the output precision.

The [input](../tests/inference/qwen/prompts.json) named `sequence` is
a 26-token arithmetic completion. In BF16 with PyTorch 2.16.0+cpu and
one thread, compare explicit attention with PyTorch
[scaled dot product attention](https://docs.pytorch.org/docs/2.16/generated/torch.nn.functional.scaled_dot_product_attention.html)
during prefill. The API and mask are fixed. The dispatcher's choice of
internal kernel is not identified. Resume from both
caches with explicit attention and identical next tokens. The first
two IDs, 2619 and 525, decode to ` There are`. Both paths choose these
greedily. The remaining comparisons in the log force the baseline choices
once the paths diverge.

| Decision | Explicit prefill | SDPA prefill | Top margin on each side | Full softmax TV |
|---|---:|---:|---:|---:|
| Last prompt position | 2619 | 2619 | 5.25 | 0.001036 |
| After 2619 | 525 | 525 | 9.25 | 0.000000531 |
| After 525 | 220 | 1124 | 0 | 0.069930 |

All 151,936 logits enter the comparison, including output rows outside the
tokenizer vocabulary. TV is half the sum of absolute probability differences,
computed in binary64 at unit temperature. Each tie uses the lowest index.
Different next tokens here say little about the probability of different
final answers. No answers were scored.

### Did final accumulation error cause the switch?

Use the actual final 4,096 BF16 activations from each run and the same
BF16 output matrix. The [readout check](../tests/inference/qwen/readout.py)
sums every product exactly as an integer. For a finite BF16 word, let
`e` be the stored exponent and `m` its signed mantissa including the
implicit bit for normals. Its value is `m × 2^(max(e−1,0)−133)`. Each
product contributes at shift 0 through 506 in units of 2⁻²⁶⁶. In
[the C accumulator](../tests/inference/qwen/readout.c), split the shift
at multiples of 32. The magnitude of any coefficient, even before
cancellation, is at most `4096 × 255² × 2³¹ < 2⁵⁹`. Recombine the
16 signed coefficients using arbitrary precision integers. The Python
check uses a second decoding via `struct` and a direct sum on the leaders,
selected exceptions and spread controls. See [the exact score record](../tests/inference/qwen/evidence/readout.txt).

| Prefill | Exact top two, in order | Exact gap | Top after one BF16 rounding | Actual BF16 top |
|---|---|---:|---|---|
| Explicit | 220, 7436 | 0.0239823761 | 220 and 7436 tie | 220 and 7436 tie |
| SDPA | 7436, 1124 | 0.1313547442 | 1124 and 7436 tie | 1124 and 7436 tie |

Both exact winners are unique, and they differ. With the hidden vectors
fixed, exact dots change the decision from 220 to 7436 across prefills.
Rounding the two SDPA leaders to BF16 ties them, so the index rule
selects 1124. The observed switch is therefore 220 to 1124.
The computed BF16 scores differ from once-rounded exact scores at 18 and
36 indices respectively. The discrepancies do not explain the winning
ties. This oracle judges only the readout from the two observed hidden
vectors. It does not evaluate exact real-valued transformer layers.

One SDPA row, index 38632, also shows genuine double rounding. Its exact
dot is `10435428085 × 2^-31`. This lies `267 × 2^-31` below `311/64`,
the midpoint between BF16 `409b` and `409c`. Half a binary32 step here
is `512 × 2^-31`. Rounding first to binary32 gives `409b8000` and then
to BF16 gives the even `409c`. Direct rounding gives `409b`. The measured
output is `409c`. Other accumulation errors could produce that word too.
No conclusion about the library's internal arithmetic follows from this
one match.

### What if the exact head chooses all the inputs?

[The follow-up](../tests/inference/qwen/paths.py) starts each CPU run
from the prefill's last hidden vector and feeds back the greedy winner
of the exact dot products, without rounding the output scores. Each
new hidden vector still comes from the BF16 decoder. In
[the record](../tests/inference/qwen/evidence/paths.txt), all five
paths agree with the corresponding BF16 choices until the last position
tested for each. Exact scoring preserves the first two common choices
on `sequence`. The exact third choice changes from 220 to 7436 when
prefill switches from explicit attention to SDPA.

Two other decision changes disappear with exact readouts. They
come from `held`, a 22-token prose completion, identified by inspecting
the schedule logs. This is exploratory evidence. The label does not
make these two comparisons independent validation data.

| Prefill change | Common IDs | BF16 next IDs | Exact next IDs | Exact margin on changed path |
|---|---|---|---|---:|
| Last token split | 14283, 518, 432 | 13 → 11 | 13 → 13 | 0.02801118 |
| SDPA | 14283 | 518 → 432 | 518 → 518 | 0.02077781 |

On each changed path both candidate scores round to the same maximum in
BF16. The lower index wins. Exact scoring can resolve these ties without
undoing hidden-state changes. It cannot restore general invariance.
No inference about the quality of the completions follows.

## What the model and schedule controls establish

The study uses the Apache-2.0 [1.7B](https://huggingface.co/Qwen/Qwen3-1.7B),
[4B](https://huggingface.co/Qwen/Qwen3-4B) and
[8B](https://huggingface.co/Qwen/Qwen3-8B) dense checkpoints described by
the [Qwen3 report](https://arxiv.org/abs/2505.09388).
[The manifest](../tests/inference/qwen/models.json) pins repository
revisions, byte lengths and SHA-256 digests, including tokenizer and
license. [Inspection](../tests/inference/qwen/checkpoint.py) checks tensor
sets, types, shapes, offsets, shard boundaries and index totals.

| Scale | Parameters excluding tied copies | Width | Q heads × 128 | Layers | Output |
|---|---:|---:|---:|---:|---|
| 1.7B | 1,720,574,976 | 2,048 | 16 | 28 | Two byte-identical copies |
| 4B | 4,022,468,096 | 2,560 | 32 | 36 | Only the embedding is stored |
| 8B | 8,190,735,360 | 4,096 | 32 | 36 | Distinct output and embedding |

The [probe](../tests/inference/qwen/sequence.py) uses eight KV heads,
128-wide Q and K normalization, half-split rotary pairs, base one million,
no position scaling, RMS epsilon 10⁻⁶, and a SiLU-gated MLP.
Inputs are raw completions without chat formatting or extra BOS.
The CPU verifies tokenization in both directions with `tokenizers`
0.21.4. All experiments consume the fixed IDs. There is no claim that
the prompts exercise a chat template, reasoning mode or benchmark task.

[The differential control](../tests/inference/qwen/verify.py) compares all
BF16 weights and inverse frequencies with the official
[Transformers 4.51.3 implementation](https://github.com/huggingface/transformers/blob/v4.51.3/src/transformers/models/qwen3/modeling_qwen3.py).
On all three CPU models, explicit attention matched on a 26-token single
prefill, a two-request 22-token code prefill with reversed-ID companion
and one cached step after each. Checks include all K/V, all vocabulary
scores at every position, and selected module outputs on the first
request at each layer. The [record](../tests/inference/qwen/evidence/transformers.txt)
retains the implementation identity and score digests. Both implementations
use PyTorch. The shared linear algebra and normalization primitives limit
independence. This control projects every position, whereas the schedule
study projects just the last position of each call. Those matrix shapes
can affect results.

### Comparing shapes within one execution environment

CLM-028 is refuted for general equality under ordinary batching and
chunking. Each entry below compares against the same model, precision,
device, driver and library in a single-request prefill. The second
request contains the same IDs in reverse order. The split feeds all
but the last token first. The table uses `sequence`. Each cell gives
the number of changed score words and the number of changed cache words
(K plus V). A score row contains 151,936 words. The caches contain
1,490,944 words at 1.7B or 1,916,928 at 4B and 8B.

| Execution | Add request | Split last token |
|---|---:|---:|
| 1.7B Zen 5 BF16 | 27 / 0 | 149,045 / 40,235 |
| 1.7B Zen 5 FP16 | 0 / 0 | 0 / 0 |
| 1.7B T4 FP16 | 150,397 / 1,237,390 | 149,996 / 49,339 |
| 4B Zen 5 BF16 | 75 / 0 | 150,679 / 59,032 |
| 4B T4 FP16 | 148,461 / 1,569,792 | 143,796 / 61,645 |
| 8B Zen 5 BF16 | 68 / 0 | 143,041 / 60,197 |

All first greedy IDs in this table agree within each comparison.
The 1.7B BF16 CPU batch effect was confined to the readout. Repeating
the same final hidden vector in a projection of 2, 3, 4, 8, 16
or 32 rows reproduced the two-request logits at every index. On the
T4, the first different recorded tensor for both 1.7B and 4B batching
was the layer-zero K projection. Unrecorded internal operations may
already have differed. The experiment compares schedules. Differences
across rows cannot be attributed solely to hardware. T4 used PyTorch
2.14.1+cu130 and FP16 casts of BF16 weights. The BF16 CPU runs retained
the checkpoint precision.

### Fixing projection dimensions alone

CLM-029, reproduced under stated assumptions for one batch control. The
T4 4B run changed every projection to process groups of 32 rows with zero
padding, using groups of two for the readout. Repacking may move the
target to a different offset and even split its rows across two calls.
Compare with this algorithm's own single-request result. On `sequence`,
`code` and `story`, adding the companion in either order changed no
observed activation, logit or K/V word. Switching from ordinary single
prefill to the fixed version itself changed many words. The first recorded
changes in those original probes were after SiLU and gating, without
separate observations of gate and up projections.

The same approach failed for last-token splits in all three cases.
On `code`, the first recorded discrepancy was a single layer-zero
attention output at flat index 86500 of 90112, `a30c` versus `a30d`.
After 36 layers 130,771 logits differed. A record of the first
discrepancy is weaker than a one-variable causal intervention. In
particular, the split also changes later attention calls directly.
No throughput advantage or universal invariance follows.

### Pinning attention as well

The L4 BF16 comparison uses the 8B model and PyTorch 2.14.1+cu130.
The ordinary prefill changes 151,243 logits and 1,534,165 cache
words for `sequence` in either batch order. Splitting off the last token
changes 150,587 logits and 61,531 cache words. Repeating the unsplit
single request changes no observed words. The first two greedy choices
match. The third is 220 alone, 1124 in either batch, and 7436 after
splitting, using the same one-request decoder for all continuations.
The first two alternatives have tied leaders.

With fixed linear dimensions the last-token split still changes the
layer 11 attention output on `sequence`. The first change is one ULP,
`37ae` to `37ad`, at flat index 104410. The final scores and K/V
all agree. In contrast, on `code` the split first changes one word of
layer 3 attention and ends with 143,993 different logits.

A further control anchors each block of 32 query positions to an absolute
multiple of 32, masks out future keys, and pads both matrix products
to the same dimensions within a block. This can duplicate work.
For `sequence`, `code`, `repeat` and `held` the observed activations,
cache and last logits of this algorithm agreed on the L4 with both
batch orders and with a last-token split, relative to its own unsplit
single-request result. The same comparisons passed on the CPU
relative to its own result.

The control fails for arbitrary chunking. With chunks of seven, the first
different observation on the L4 was the output of the input RMSNorm in
layer 22 for `sequence` and layer 14 for `repeat`. All indices are zero
based. The respective previous hidden tensors were equal, 49 and 20
normalization words changed, and 136,734 and 52,721 final score words
changed. The first changed `sequence` word is `bec2` versus `bec1` at
flat index 73803. Both schedules chose the same first ID. Neither
`code` nor `held` showed this effect. Seven-token chunks passed the
same within-device comparisons on the CPU. This locates a boundary of
the control. It does not identify the internal reduction instructions.

## Crossing the cache and decoder

CLM-030 is refuted for the implication from matching native decisions
to interchangeable caches. In this 8B BF16 test both systems start
from the same token IDs, checkpoint and explicit attention algorithm.
The CPU and L4 each choose 2619, 525, 220 in their native execution.
After prefill, 144,217 logits and 1,561,569 of 1,916,928 K/V words
differ. Exchange the entire prefix state before consuming 2619.
All four continuations agree on 525. Here is the next decision, using
smallest vocabulary index to break ties.

| Decoder | Prefix | Actual leaders at maximum | Exact winner | Exact margin over runner-up | BF16 scores different from once-rounded exact |
|---|---|---|---:|---:|---:|
| CPU | CPU | 220, 7436 | 220 | 0.02398238 | 18 |
| CPU | L4 | 220 | 220 | 0.15399102 | 34 |
| L4 | CPU | 7436 | 7436 | 0.03320465 | 27 |
| L4 | L4 | 220, 1124, 7436 | 220 | 0.02997313 | 24 |

Each exact evaluation uses the corresponding recorded final BF16
hidden vector. In every row, rounding the exact sums once to BF16
gives the same set of maxima as the actual output. Changing cache
origin changes 147,914 logits on the CPU and 150,367 on the L4.
Only on the L4 does it change the winner. The effect survives
removing rounding in the readout. Both the decoder stack and the cache
origin matter for this observation. Hardware, PyTorch versions and
selected kernels are confounded across stacks.

The [exchange](../tests/inference/qwen/exchange.py) stores little-endian
BF16 words in layer, K after RoPE then V, position, KV head and channel
order. There are no uninitialized or inactive slots. RoPE position is
the number of live rows. It checks the typed frame and byte digest,
transposes back on each device, and checks both the original prefix
and the imported cache for changes. Repacking the native cache gave
identical hidden vectors, scores and new cache words on all four steps.
The fixed input series is 2619, 525, 220, 17. After the changed decision
the remaining steps are teacher-forced diagnostics.

The frames use detached records of the actual source cache in each
continuation. Both returned files were joined to these records, the CPU
origin and the native runs, with a check of all four native score rows per
device against their digests. The [comparison](../tests/inference/qwen/evidence/exchange.txt)
contains all six pairings and exact readout checks. The [return log](../tests/inference/qwen/evidence/reverse.txt)
records the CPU import. The GPU import is in `l4-8-bf.gz`.
The raw model states remain private. The logs support consistency checks.
Reproducing the computations requires the weights and execution stacks.

## Replay

`make check-dot16 qwen-ledger` checks the retained logs. `ledger.py --sources` also
checks embedded file hashes against the historical commits, which must be present. The
early CPU BF16 runs at all sizes are attributed to `8f338233` and have no embedded
hashes, so that attribution is unchecked. The 1.7B FP16 CPU and T4 bundles use
`8f338233`, the T4 4B bundle `98286f1e` and the later CPU and L4 8B bundles `e610c80a`.
A valid log does not show that a probe ran. The offline
[score checker](../tests/inference/qwen/score_records.py) can recompute
reported gaps and the rounding of retained leaders. A new all-row
comparison needs the output weights and the hidden states. Testing the
cache exchange again also needs both decoder environments.

Running the probes needs about 29 GB of public weights, CPython 3.14.6, NumPy 2.5.5,
PyTorch 2.16.0+cpu, tokenizers 0.21.4 and Transformers 4.51.3 in a separate
environment. Use that environment's Python. Omit `--fetch` when the files are cached.

```sh
q=tests/inference/qwen; base=.local/refs; out=.local/qwen-run
umask 077; mkdir -p .local; mkdir "$out"
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 TOKENIZERS_PARALLELISM=false
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
for scale in 1.7B 4B 8B; do
  python3 -B $q/checkpoint.py "$scale" --base "$base" --fetch
  python3 -B $q/verify.py "$scale" --base "$base"
done
python3 -B $q/study.py 4B cpu bf16 --base "$base" --prompts sequence code
python3 -B $q/readout.py --base "$base"
python3 -B $q/paths.py --base "$base" --save "$out/paths"
python3 -B $q/study.py 8B cpu bf16 --base "$base" --export "$out/prefix.bin" --tile 32 --aligned \
  --prompts sequence code repeat held --plans repeat batch reverse split sdpa >"$out/host.log"
```

The [exact head](exact-head.md) screen reads the saved states:

```sh
make head-test
python3 -BO $q/screen.py --base "$base" --states "$out/paths" --frame "$out/head-16.bin" >"$out/screen.txt"
cmp $q/evidence/screen.txt "$out/screen.txt"
```

The [conditional draw data](sampling-paths.md) also needs `build/sampled.bin` from the
[SmolLM2 paged replay](running.md#smol-paged-replay):

```sh
make build/bf16-readout build/smol-law build/smol-seeds
python3 -BO tests/inference/law.py --smol build/sampled.bin --all-rows --qwen "$out/paths" >"$out/draws.txt"
cmp "$out/draws.txt" tests/inference/evidence/draws.txt
python3 -B $q/branch.py --base "$base" --out "$out/first" --steps 4
python3 -BO tests/inference/joint.py "$out/tree.gz" --capture "$out/first" --steps 4 --certify-all
python3 -B $q/seeded.py --base "$base" >"$out/seed6.txt"
cmp "$out/seed6.txt" $q/evidence/seed6.txt
```

The GPU runs need an authenticated Colab account and cost compute units. Check usage
before and after, and confirm that the runtime is gone. The L4 run takes the CPU prefix.

```sh
python3 -B tests/colab/bundle.py qwen >"$out/gpu.py"
colab run -s asif-small --gpu T4 --timeout 480 "$out/gpu.py" 1.7B cuda fp16 \
  --fetch --prompts sequence code >"$out/t4-small.log"
colab run -s asif-medium --gpu T4 --timeout 480 "$out/gpu.py" 4B cuda fp16 \
  --fetch --tile 32 --prompts sequence code story >"$out/t4-medium.log"
python3 -B tests/colab/bundle.py exchange "$out/prefix.bin" >"$out/transfer.py"
(
  set -eu
  colab new -s asif-cross --gpu L4
  trap 'colab stop -s asif-cross' EXIT
  colab upload -s asif-cross "$out/prefix.bin" asif-origin.bin
  timeout 825 colab exec -s asif-cross --timeout 240 -f "$out/transfer.py" >"$out/gpu.log"
  colab download -s asif-cross asif-report.bin "$out/gpu.bin"
)
python3 -B $q/study.py 8B cpu bf16 --base "$base" --exchange-only \
  --foreign "$out/gpu.bin" --export "$out/cpu.bin" >"$out/return.log"
python3 -B $q/exchange.py "$out/prefix.bin" "$out/cpu.bin" "$out/gpu.bin" \
  --logs "$out/host.log" "$out/return.log" "$out/gpu.log" --base "$base"
```

The last step requires both native greedy paths to match the fixed continuation IDs. A
different software stack can legitimately fail it.

## Interpretation and prior work

This is a targeted counterexample search. The arithmetic prompt already
had a small decision margin on the CPU. It cannot estimate a failure
rate or a change in task performance. Cloud elapsed times include weight
retrieval and instrumentation. They do not measure serving throughput.

[Thinking Machines](https://thinkingmachines.ai/blog/defeating-nondeterminism-in-llm-inference/)
describes batch-dependent reductions, including RMSNorm and attention.
[BlockLock](https://arxiv.org/html/2611.06977v1) explores enforcing
geometry for a protected request. [Vosti](https://arxiv.org/html/2609.38981v1)
gives a stronger systems result under a fixed deployment, including
a Verus proof about prefix sharing and scheduling. [LLM-42](https://arxiv.org/html/2601.17768v1)
investigates deterministic inference through verified speculation.
[Same Request, Different Answer](https://arxiv.org/html/2609.04748v1)
studies cache reuse and amplification by quantization. Cache-sensitive
decisions and fixed-shape controls are known phenomena. The empirical
contribution here is the specific crossed transfer, combined with
an exact audit of all vocabulary rows. Priority for this combination
is unresolved. Neither the experiments nor the cited fixed-deployment
guarantees establish general interoperability across devices.

### Two holes in the first audit

Both reproduce at `38cc4a20`. With BF16 input `0001` and a two-row,
one-column matrix `8001`, `0000`, the exact dots are −2⁻²⁶⁶ and zero.
Nearest BF16 yields `8000` and `0000`. The readout report ranks
the measured zeros numerically, yet lists just row 0 among the
once-rounded maxima, because it compares their words. The maximum
here is shared. The model examples above have positive maxima.

The offline ledger checked the compressed schedule records but missed
changes to the plain text all-row findings. Copy `tests/inference/qwen`
into a temporary folder. In the copy of `evidence/exchange.txt`, replace
`582082633601*2^-34` with `580082633601*2^-34` and run the copied
`ledger.py --sources` from the repository root. This reversed the
reported exact ordering of 7436 versus 220 on the L4 with the CPU
cache while leaving the earlier audit green. Direct examination of
the original two logits gives a positive gap of `570451475*2^-34`.

The signed-zero regression also checks more than ten tied rows. The
[offline checks](../tests/inference/qwen/score_records.py) pin the plain
logs, reconstruct exact rational gaps, search IEEE neighbours for direct
and via-binary32 rounding, check leaders against the reported subset,
and join the paired decisions and source hashes. Corruption tests bypass
the outer digest and require rejection. The [schedule checks](../tests/inference/qwen/ledger.py)
also inject contradictory ordered ties, nonfinite witnesses, incorrect
distances and inconsistent projection matches. These checks do not
re-evaluate the unpublished vectors or exclude unlisted larger scores.
