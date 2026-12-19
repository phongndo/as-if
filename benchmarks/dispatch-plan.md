# Width-One Policy Dispatch Plan

Pre-registered follow-up to [benchmarks/team-plan.md](team-plan.md) resolving
the single-token (`n = 1`) regression observed in [docs/team-results.md](../docs/team-results.md)
(`0.9163–0.9200×` at 4 workers, `0.9286–0.9326×` at 8 workers).

## Hypothesis & Mechanism

For `n = 1`, the `8×1` fixed-pitch tile (`mode = 'U'`) has zero weight reuse
across columns while increasing per-worker row-stride and panel overhead.
Mode `'W'` (`hybrid`, compiled into `build/dispatch`, `build/dispatch-alt`, and
`build/dispatch-sanitize` with `-DAS_IF_DISPATCH`, leaving the archived `team`
binaries untouched):
- Dispatches `n = 1` BF16 products (`llamafile_sgemm` returning `false`) to
  ggml's own row-streaming `ggml_vec_dot_bf16`, which is already the exact
  row-order specification proved bit-for-bit identical in `AsIf/X86/FixedProduct.lean`.
- Dispatches all `n > 1` products to the Lean-verified fixed-pitch assembly
  tiles (`4×3`, `4×2`).

## Planned Suites (10 suites × 2 layouts × 3 seeds = 60 comparisons × 30 blocks)

| Suite | Workers | Workload | Baseline | Candidate | Purpose |
|---|---:|---|---|---|---|
| `decode4` | 4 | `1+7` single-token | `plain` (`U`) | `hybrid` (`W`) | Direct width-1 recovery vs `8×1` tile |
| `decode4-rows` | 4 | `1+7` single-token | `rows` (`2`) | `hybrid` (`W`) | Parity check vs forced `rows` |
| `decode8` | 8 | `1+7` single-token | `plain` (`U`) | `hybrid` (`W`) | Direct width-1 recovery at 8 workers |
| `decode8-rows` | 8 | `1+7` single-token | `rows` (`2`) | `hybrid` (`W`) | Parity check vs forced `rows` at 8 workers |
| `mixed4` | 4 | `16+4` prefill+decode | `plain` (`U`) | `hybrid` (`W`) | Combined prefill+decode improvement |
| `mixed4-rows` | 4 | `16+4` prefill+decode | `rows` (`2`) | `hybrid` (`W`) | Combined gain over forced `rows` |
| `repro4` | 4 | `64+0` final-only | `plain` (`U`) | `hybrid` (`W`) | Effect of `n = 1` readout (4 final products) |
| `eight` | 8 | `64+0` final-only | `plain` (`U`) | `hybrid` (`W`) | Same at 8 workers |
| `edit4` | 4 | 3 edit prompts | `hybrid_plain` | `hybrid_adjust` | Adaptive proposals vs fastest single-token baseline |
| `question4` | 4 | 3 question prompts | `hybrid_plain` | `hybrid_adjust` | Adaptive proposals vs fastest single-token baseline |

## Protocol & Exclusion Rules

Identical to [benchmarks/team-plan.md](team-plan.md):
- Controller on CPU 6 (separate L3 CCD `0–7, 16–23`), workers pinned to CPU 15
  (`15, 12–14` for 4 workers; `15, 8–14` for 8 workers, L3 CCD `8–15, 24–31`).
- Both link layouts (`build/dispatch`, `build/dispatch-alt`), 3 seeds
  `(11, 29, 47)`, 30 randomized pairs per comparison, SHA-256 check on all
  logits and serialized KV cache, per-worker `/proc/self/task/TID/schedstat`
  wait budget `< 1%`, and `benchmarks/trial.py` host-activity gates.
- `make bench-dispatch` (including `check_fixed.py`, `check_library.py`, and
  `dispatch-sanitize` ASan/UBSan checks) must pass on a clean committed `jj`
  revision before running confirmatory timing trials.
