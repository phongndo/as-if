# How much does exact greedy verification save?

On one Ryzen 9 9950X core, the three [preselected edit requests](../benchmarks/greedy-plan.md)
ran **1.71×, 2.39–2.40× and 1.43×** faster with speculative
verification than with the same optimized target generating one ID at a
time. Only the middle request cleared 2×. **SmolLM2 failed all three
edits.** It copied `total`, `Friday` and `London` into its responses.
Preserving that behavior makes copying cheap. It does not establish a
speedup on successful edits.

The [individual observations](greedy-data.md) give the two link layouts,
both intervals, token rates, proposals, rollbacks and acceptance by guess
position. Each input number below identifies a different prompt. Each
range spans the two measured medians for that prompt. Ratios above one
favor the second arm. No prompts or layouts are pooled.

## Same target, with and without drafting

Both `plain` and `adjust` use one batched prompt and [mode U](matrix.md):
an 8×1 assembly tile for one column, 4×2 for two and 4×3 for wider
products, with vector attention. `adjust` adds [history lookup](greedy.md#search-and-rollback),
using longer proposals after longer matches. Each call starts with a
known next ID and can include up to eleven guesses. Count all offered
guesses, including any after the first rejection. Each rollback discards
one suffix. Calls plus accepted guesses equals generated IDs.

| Input | Prompt + generated IDs | Calls with drafts | Accepted/offered | Rollbacks | Request speedup | Generation speedup |
|---|---:|---:|---:|---:|---:|---:|
| Edit 11, variable | 72 + 64 | 25 | 39/50 | 5 | 1.7125–1.7141× | 1.8983–1.8986× |
| Edit 29, weekday | 70 + 41 | 5 | 36/43 | 1 | 2.3916–2.4028× | 3.3857–3.4064× |
| Edit 47, city | 82 + 64 | 31 | 33/57 | 9 | 1.4341–1.4347× | 1.5391–1.5400× |
| Question 11, spoons | 26 + 64 | 63 | 1/20 | 10 | 0.9704–0.9908× | 0.9692–0.9898× |
| Question 29, train | 37 + 64 | 49 | 15/37 | 7 | 1.1359–1.1364× | 1.1482–1.1485× |
| Question 47, primes | 28 + 24 | 24 | 0/4 | 2 | 0.9729–0.9735× | 0.9691–0.9696× |
| Code 11, duplicates | 27 + 64 | 52 | 12/23 | 2 | 1.1387–1.1534× | 1.1481–1.1631× |
| Code 29, longest word | 30 + 64 | 14 | 50/52 | 1 | 2.7560–2.8328× | 3.0694–3.1656× |
| Code 47, SQL | 40 + 64 | 49 | 15/22 | 4 | 1.1906–1.2094× | 1.2101–1.2283× |
| Pattern 11, colors | 39 + 64 | 6 | 58/58 | 0 | 3.4245–3.4404× | 4.2269–4.2353× |
| Pattern 29, directions | 68 + 64 | 6 | 58/58 | 0 | 2.9864–3.0154× | 4.0231–4.0723× |
| Pattern 47, clock | 52 + 64 | 6 | 58/58 | 0 | 3.2118–3.5393× | 4.1449–4.6012× |

For the weekday request, median time fell from 284.2–284.9 to
118.4–119.2 ms. Generation took 235.2–235.5 versus 69.1–69.7 ms.
The same prompt work still cost about 49 ms. The 41 committed IDs include
an end marker, and the text exactly repeats the original notice. Code
29 also repeats the input signature and docstring without implementing
the function. The three patterns are deliberate repetition controls.

Question 47 shows the price of failed speculation. All four guesses
were rejected, and both request intervals lie below parity. For question
11, both point estimates are below one but both intervals include
parity. In layout A the separate time medians actually favor `adjust`
slightly: 423.9 versus 421.9 ms. The statistic is the median of the
**paired ratios**, 0.9908, with a 95% bootstrap interval of
[0.9744, 1.0131]. The deliberately bad `repeat` policy, which fills
the proposal by repeating the known token, accepted 1/300, 2/299 and
0/115 guesses on questions 11, 29 and 47. Relative to `plain` it gave
0.6592–0.6617×, 0.6626–0.6645× and 0.6134–0.6137× respectively.

## Which changes matter?

The following are separate paired tests on the same edit requests.
Each column shows the complete request ratio. Limits on proposal width
include the known token.

| Baseline → candidate | 11 | 29 | 47 |
|---|---:|---:|---:|
| Upstream `ngram-simple` 12/48 → `adjust` | 1.1005–1.1010× | 1.3118–1.3186× | 1.4305–1.4499× |
| Upstream `ngram-simple` 2/5 → `adjust` | 1.1471–1.1482× | 1.0496–1.0498× | 1.0910–1.0946× |
| Fixed width 3 → `adjust` | 1.1868–1.1877× | 1.3177–1.3221× | 1.0669–1.0681× |
| Fixed width 6 → `adjust` | 1.1040–1.1040× | 1.0454–1.0492× | 1.1056–1.1067× |
| Fixed width 12 → `adjust` | 1.0621–1.0651× | 0.9520–0.9524× | 1.1468–1.1474× |
| Iterative width 6 → `adjust` | 1.1034–1.1036× | 1.0469–1.0484× | 1.1023–1.1038× |
| `serial` → `adjust` | 3.5961–3.6402× | 6.0939–6.1251× | 3.1473–3.2360× |
| Forced rows → U, both target only | 1.2079–1.3281× | 1.4249–1.4321× | 1.2889–1.3577× |
| Forced rows → U, both adaptive | 1.8209–1.8278× | 2.3727–2.3825× | 1.7495–1.7644× |
| Compiler V → assembly U, both adaptive | 1.1313–1.1340× | 1.1130–1.1145× | 1.1415–1.1458× |

Fixed width 12 beats the adaptive rule on the weekday request, finishing
in four calls with 37/44 accepted. On the city request it saves three
calls but evaluates 117 guesses for just 36 accepted, losing to the
adaptive rule. Among the two upstream controls, the smaller window
helps on the latter two prompts. On the patterns, adaptive versus
the short upstream policy gave 1.6214–1.6219×, 1.2017–1.2030× and
1.2815–1.2834×. These controls run the pinned upstream proposal routine
inside the same verifier, including a wrapper copying history. No
upstream server throughput was measured.

The large `serial` gains include both batched prompt processing and
different matrix kernels. The timed `serial` uses pass-through hooks,
dispatch checks and vector argmax. A separate executable without hooks
uses a scalar selector and one token per call as the correctness
reference. Stock batching [changes decisions](greedy.md#executing-the-protocol).
The forced-row and compiler comparisons hold the draft sequence fixed.
Compiler V uses 12×1 for one column, unlike U's 8×1, plus separate
reduction trees and a NaN check. Their difference includes tile choice.

## Reproduction and limits

The prompts and arms were frozen in `61aad024e3e8196469a337561d141e9da9eae662`.
All 16 sessions used clean revision `d9266d772531545cce5b83c6b55ae0f6456008d4`,
the [pinned binaries and input digests](../benchmarks/greedy-plan.md#preflight-record),
Linux 6.18.67, microcode `0xb404035` and Clang 23.1.5. Inference ran on
CPU 11, its SMT sibling was 27 and the controller ran on CPU 6. All
sessions passed on the first attempt. Across 2,861 activity windows the
maximum foreign load was 0.75 cores combined, 36.0% on one CPU and 3.6%
on the sibling. Maximum window runnable wait was 0.120% for the
controller and 0.820% for inference (rounded up). The limits and sampling
rules are in the [protocol](../benchmarks/README.md). Activity checks
cannot rule out frequency or memory effects. Layout A and B varied
appreciably in some cases.

The model, weights, context and persistent worker are resident. The
request clock includes clearing, tokenization, prompt processing,
generation and detokenization. Generation starts after copying the last
prompt scores. It includes the first decision, drafting, all evaluations,
retaining every committed logit row, verification and rollback. The
terminal or final ID is processed too. Final finiteness checks, sequence
serialization, transport and hashing are outside the clock. Every
measured request had to reproduce the reference output hash and the
expected proposals. See [correctness checks and scope](greedy.md).

```sh
python3 -B benchmarks/greedy_evidence.py --verify docs/greedy-data.md
python3 -B benchmarks/greedy_evidence.py --details
python3 -B -m unittest discover -s benchmarks -p test_greedy_evidence.py
```

The [checker](../benchmarks/greedy_evidence.py) reads each
`benchmarks/evidence/greedy-*.tar.gz` directly. It reconstructs
proposals with forward searches, checks accepted and discarded IDs
against the reference, verifies the arm order and phase clocks and
recomputes both sets of intervals from 30 randomized pairs using 10,000
bootstrap draws. The 96 comparisons cover 2,880 pairs, 6,336 command
samples including warmups, and 60 different input/arm trajectories.
Intervals describe repeated executions in one session under the
independent-block assumption. They do not quantify uncertainty across
prompts, models, machines or sampling policies.
