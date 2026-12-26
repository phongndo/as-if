# Where an Inkling 2 Mini decision changes

On one arithmetic prompt the M5 Pro CPU and Metal runs both continued
with `/7`. The next greedy choice was one newline on CPU and two on Metal.
The fraction itself was supplied through the `5`. The distinction is
between continuations of the **same** answer. This is an adversarial
numerical example with no measured effect on task quality.

[Capture and replay](running.md#inkling-2-mini) ·
[Recorded summaries and file commitments](../tests/inference/inkling/study.json) ·
[Reconstruction](../tests/inference/inkling/study.py)

The tracked summary records the measured contrasts. Regenerating the
full logits and serialized states needs the model and the Apple
environment. `make inkling-portable` exercises [synthetic state
controls](../tests/inference/inkling/test_state.py) and
[observation checks](../tests/inference/inkling/test_observation.py)
without running the original device experiment.

## What ran

The [publisher's model card](https://thinkingmachines.ai/model-card/inkling-2-mini/)
reports 26.4B parameters including vision. The three visits to the loop
give 5.4B parameter activations per token, counting repeats. We ran the
[text GGUF](https://huggingface.co/ggml-org/Inkling-2-Mini-GGUF/tree/0bdc580634ceac4c4d921f452777bf44228de9af)
with 26,070,390,272 parameters. The label NVFP4 applies to the routed
expert matrices in blocks 0 through 19. The output projection uses
Q8_0. This experiment does not test the original server implementation
or FP4 activation quantization.

* Hardware was one Apple M5 Pro with 64 GiB, macOS 27.2.1 build 26B131,
  Metal family Apple10. Both backends used llama.cpp 1.1.1, build 12977
  (`1579b02`, Clang 21.1.8). The driver program used Apple Clang 21.0.0.
  Offload logs reported 0/49 on CPU and 49/49 on Metal. Some Metal graph
  nodes, including embedding lookup, still ran on CPU.
* One sequence, fresh contexts of length 512, batch and microbatch limits
  64, one CPU thread, F16 K and V, flash attention disabled. The
  [driver](../tests/inference/inkling/trace.cpp) requests both Metal
  operation and cache offload on that path. It checks two serializations
  into differently initialized buffers, reload length, position and
  byte identity on resume.
* There are 24 parameter blocks, 48 cache slots, 24 query heads, 8 KV
  heads, head width 128, model width 2304 and eight of 128 routed experts.
  The GGUF specifies zero rotary dimensions, RMS epsilon 10⁻⁶, a
  1,024-token local window and every sixth attention global. Physical
  slots are visited in order 0–17, 24–47, 18–23. This short experiment
  never evicts a position. The [layout reader](../tests/inference/inkling/state.py)
  checks one specific contiguous serialization including transposed V
  and recurrent (`R`) records.
* Tokenize `Reduce 35/49 to its simplest form.\nAnswer: 5/7` as raw text
  with an actual LF, no chat template. [All 18 IDs](../tests/inference/inkling/experts.py)
  and the relevant token bytes are checked. Prefill ends after 16 tokens.
  Feed `/` (14) at `d0` and `7` (22) at `d1`. We call the predictions
  after prefill, `d0` and `d1` respectively `p`, `d0` and `d1`.
  Use the first maximizer, temperature one for probability comparisons,
  no sampling. The forced tokens coincide with greedy choices in the
  base runs.

## A large bit count can have a small probability effect

[The reader](../tests/inference/inkling/capture.py) compares all 200,058
finite binary32 scores per output, with zero signs distinct. The separate
projection tensor has 201,024 rows. Absolute differences and temperature-one
softmax total variation use binary64. The stored relative metric divides
by the larger magnitude. `max_steps` counts adjacent finite encodings
across zero, so it can be huge even for a small change of sign.

| Comparison | Changed words | Max absolute | Total variation | Winners |
|---|---:|---:|---:|---|
| CPU vs Metal, `p` | 200058 | 0.61642 | 0.0022733 | 14, 14 |
| CPU vs Metal, `d0` | 200058 | 0.37513 | 0.0002776 | 22, 22 |
| CPU vs Metal, `d1` | 200058 | 0.82857 | 0.0182303 | 198, 68014 |
| Metal, request last vs all outputs, `p` | 172448 | 0.00000668 | 0.000000005454 | 14, 14 |

A repeat matched all retained bytes per backend. Changing only the
number of requested prefill outputs from 1 through 16 produced one final
row on CPU and three distinct rows on Metal (1, 2–8, 9–16). Every
serialized prefix matched within each backend. For 1 vs 16 both subsequent
logit vectors and the final state matched too. The final input row to
`output.weight` matched, then the observed `MUL_MAT` differed on Metal.
All other retained tensors earlier in that comparison matched.
Reserving space for 64 output rows failed to remove the effect.

This isolates an output-width dependence even with the same prompt,
prefill chunk, output position and incoming row. In contrast, prefill in
chunks of one or three changes Metal state as well. CPU matched the base
case at these sizes. There is no sweep over unrelated concurrent requests.

## Which state carries the decision?

At each of `p` and `d1`, all 48 K payloads, all 48 V payloads and all
48 recurrent payloads differed between CPU and Metal. Exchange each
whole group independently at `p`. Both backends accepted all eight
combinations, with ordinary reload and cross-device reload matching the
corresponding endpoints. At `d1`, 198 vs 68014 always followed the V
donor, even when both other groups came from the other device. This
truth table is specific to these two prefixes.

Starting from the CPU prefix, replace only V with Metal values in
serialized order. Traverse each binary16 encoding in adjacent steps,
including the two zero signs. The path has 254,308,271 edges.
[Bisection](../tests/inference/inkling/path.h) maintains different
decisions at the ends. It needs no monotonicity and finds **one**
boundary, with no claim about the first. [Independent checks](../tests/inference/inkling/controls.py)
reconstruct both final path locations. All search probes still favored
22 at `d0`. Repeating both boundary points in reverse order reproduced
their logits.

| Decoder | Left path index | V slot, channel, position | Half bits | `d1` gap before → after |
|---|---:|---|---|---|
| CPU | 66836727 | 10, 609, 4 | `aa65 → aa64` | +0.020470 → −0.022266 |
| Metal | 80361675 | 13, 1000, 8 | `34eb → 34ec` | +0.007071 → −0.008841 |

The gap is logit 198 minus logit 68014. Both pairs contain synthetic
states. Only the CPU pair is a one-bit edit. Applying a one-rank increment
at these coordinates to either original donor instead changed **no**
CPU logit at either step. The cell still differed in both final states.
Metal logits were sensitive to all four controls. Thus neither coordinate
alone predicts the effect of the intervention.

## How the effect survives a round of decoding

For the CPU pair, the first observed difference is three values of the
attention result `kqv` at slot 10. The maximum absolute difference there
is about 1.51 × 10⁻⁶ at `d0`. At the slot's output projection exactly
one Q8 activation code changes, index 1889 from −113 to −112, with equal
stored scales. This changes 2,285 of 2,304 projection values. At `d1`
three inputs still differ but **no** code or projection value changes.
The divergence of all 200,058 final logits therefore calls for an
additional explanation.

The [CPU projection replay](../tests/inference/inkling/project.py)
recomputes all eight captured frames from the weight bytes. It rounds
both divisions and the multiply during activation quantization, stores
the half scale separately and computes the ordered FMA numerators with
integers. Changing the same cell on the original CPU donor alters three
inputs but no code on either step. This replay conditions on the observed
projection inputs. It is not a derivation from the prompt.

To separate paths, resume just **after** `d0`. [Check](../tests/inference/inkling/carry.py)
that removing the last K/V position reconstructs each prefix, including
the changed V stride. Independently take four parts from the left or right
run. Let `K` and `V` select the newly written keys and values, `R` the
entire recurrent payload and `X` the earlier edited cell. All 16 starting
states were distinct per backend. Both endpoints, including the final
serialized states, matched the uninterrupted continuations and repeated
in reverse order.

| Tested boundary | Exactly when 68014 wins, right = true | Effect of toggling X with K,V,R fixed |
|---|---|---|
| CPU | `R ∧ (¬K ∨ V)` | Eight pairs with zero changed logits. Only X differed in the final state. |
| Metal | `V ∧ (K ∨ R)` | Between 196,751 and 199,094 logits changed per pair. The winner stayed fixed. |

These are complete descriptions over the **16 tested interventions**
each, on different starting pairs. In particular CPU `R` alone flips the
decision, adding `K` cancels it and adding `V` restores it. The previous
step can mediate the entire observed CPU logit effect although the old
edit is still present. Exchanging every prefill V and exchanging newly
written V at the next step answer different questions. Most mixtures
may be unreachable through ordinary prompts.

## Measuring can change the answer

The first instrumentation attempt used graph ordinals. Ordinal 19 on
one scheduler identified a zero-sized copy on the other. The replacement
matches operations, roles and shapes. A more subtle control failed on
Metal. Reading all 15 layer roles changed logits and outgoing states
at both steps on both sides of the boundary. Even placing graph cuts
without copying data reproduced this change. Among the singleton cuts
only those at `ffn_moe_probs_biased` and `ffn_moe_argsort` did so.
The tested CPU cuts preserved the observed outputs and states.
The full-cut log loaded separate sort pipelines. The restricted log
loaded `kernel_topk_moe_f32`. Pipeline loading alone cannot establish the
instructions executed.

Omitting those two cuts recovered all endpoint and state bytes. Read
the actual eight indices consumed by `ffn_moe_gate_up` in both runs.
[The reader](../tests/inference/inkling/layers.py) distinguishes a new
expert from reordering the same set. On CPU at `d0` only the ordering
at slot 30 changed. At `d1` the first set change was slot 15. On Metal
at `d0` the first observed change was three `kqv` values at slot 13,
then expert 72 left and 14 entered at that same slot. These are measured
sites of divergence. An intervening operation may also differ.

An earlier expert check could accept relabeling experts and permuting
their rows together. [Swapped-row controls](../tests/inference/inkling/test_experts.py)
now require a second observer with the same incoming bytes and the same
consumed order. The [expert replay](../tests/inference/inkling/experts.py)
checks expert 47 for the CPU intervention pair and CPU donor, two steps
and three visits to block 6, including the outer scale. All 18 captured
CPU rows of both matrices match the arithmetic model. The Metal captures
establish routing and observed values only. [Container checks](../tests/inference/inkling/weights.py)
compare selected weights with the [publisher checkpoint](https://huggingface.co/thinkingmachines/Inkling-2-Mini/tree/5703cc202c340ac1bfcaa761345d5fd4cfc1d21c)
after unpacking and row permutation, restricted to block 6 experts 0 and
47 plus the two complete outer-scale vectors.

## Optimization consequences and prior work

* A runtime that only owes the next greedy decision may be able to omit
  unwanted readout rows. To preserve logit bits it must also fix the
  final row's arithmetic or certify equivalence. The shape effect here
  agrees with the general mechanisms in [Thinking Machines' batch invariance
  study](https://thinkingmachines.ai/blog/defeating-nondeterminism-in-llm-inference/)
  and [Detent](https://arxiv.org/abs/2611.10611). The local experiment varies
  output selection within one request.
* For repeated evaluation against the **same** weights and operation
  order, equality of the complete quantized input is a sufficient reuse
  condition for a pure quantized projection. A matching greedy token or a
  matching projection gives no such certificate for all later cache reads.
  A useful comparison would include the cost of finding and storing
  reusable rows. No inference speedup was measured here.
* [LLM-42](https://arxiv.org/abs/2601.17768) uses fixed-shape verification
  of speculative work. [Vosti](https://arxiv.org/abs/2609.38981) addresses
  scheduler and prefix-cache invariants. These interventions concern
  arithmetic inside a particular model and are compatible with those
  methods. [Causal tracing](https://arxiv.org/abs/2202.05262) already uses
  controlled activation replacements. The contribution here is a set of
  empirical counterexamples and controls for one pinned implementation.
  Priority and prevalence remain unresolved.
