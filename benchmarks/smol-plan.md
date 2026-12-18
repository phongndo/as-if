# BF16 CPU inference: plan before timing

The question is how much replacing **only** the FP32 to BF16 converter in
the CPU type table affects complete forward passes. A separate instrumented
run established that this path executes, including 13,252 calls for 64
input tokens. Prediction: a substantial row throughput improvement may
have very little effect on model latency. Matrix-vector and matrix-matrix
products still read the same weights and compute the same dot products.

* Use [these fixed artifacts](../docs/llama.md) on z, one CPU thread,
  same compiler flags for every arm. Load one model in a process per
  configuration and seed. Pin the process before creating the context.
  Warm both arms. For each pass clear the KV cache outside the timer.
  Inside: call `llama_process`, synchronize and copy the final logits
  from each batch. Exclude model loading, tokenization, input assembly,
  hashing, tracing and all pipe traffic. Perform no sampling.
* Primary: prefill 64 tokens in a single batch. Secondary: 16 tokens
  followed by four teacher-forced single-token batches. Use deterministic
  sentence selection seeds 11, 29, 47, record token and logit digests,
  check every output byte against the noninterposed executable and
  require finite logits. Compare stock with the exact converter selected
  in [the row experiments](bf16-plan.md), frozen before timing. Verify
  the CPU type-table pointer; count calls and check each converted row
  in a separate trace build. Retain the same extra indirect call for
  both timed arms. Keep the stock shared library untouched.
* Follow [the paired protocol](README.md), 30 random-order paired blocks
  per seed and workload, `CLOCK_MONOTONIC_RAW`, no trimming. Report
  elapsed ms per sequence, baseline/candidate paired median and 95%
  block bootstrap interval (10,000 resamples). Single shared-library
  layout, same process and call sites. Record CPU pin, activity,
  revisions and library hashes. Exclude entire runs on an incorrect
  binding, hash mismatch, CPU migration, competing heavy work or timer
  failure, keeping the reason. No inference beyond these workloads.

Frozen path: [the selected 316-byte converter](bf16-plan.md#selection-and-confirmation-matrix).
`make smol-check` verifies linked and mapped candidate bytes for trace
and timing builds. Then use `python3 -B benchmarks/llama.py --cpu 11
--out DIR`. Apply [the host checks](README.md#host-activity) to the
entire six-configuration session.
