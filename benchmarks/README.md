# Measuring a speedup

Write down the workload, correctness checks, compiler options, planned sample
count, exclusions and primary metric before timing. Save this plan as a jj
revision. Report exploratory runs separately. `make exhaustive` is a correctness
test; timing that loop does not estimate the performance of an encoder.

**Tensor rows.** Start with [the BF16 contract and ggml pin](../docs/bf16.md).
Record the actual scalar, vector, tail and dispatch paths. Separate
bit-exact comparisons from comparisons with relaxed subnormal behavior.
Benchmark packed rows, recording ns/element and effective GB/s (six bytes
per element for a contiguous FP32 read and BF16 write). Cover short,
cache-resident and streaming sizes, odd lengths and misaligned vector
starts. Include a witness at the vector/tail boundary. Count model-path
calls and time full workloads with the same weights and input tokens.
Record traffic eliminated by fusion, separating measured counters from
estimates. Report a negative result if the path is cold or absent.

**GPU.** Measure kernel time with device timestamps after warmup, and
separately measure launch, synchronization, transfer and total latency.
Record device, driver, dispatch dimensions, queue, buffer residency and
workgroup size. Match formats and transfer sizes. The current Vulkan
smoke test expands outputs to 32 bits and uses host-coherent buffers;
it is unsuitable for throughput comparisons with packed device kernels.

**Image workload.** Use the pinned ImageMagick revision in
[the evidence guide](../docs/evidence.md), Q16 HDRI, single-threaded. Start
with in-memory RGB8 encoding. Include a matched RGB16 control, a decode plus
encode measurement and an additional unseen image. Specify input hashes,
dimensions, color depth, enabled delegates, allocator, target CPU, compiler
flags and exactly which stages are timed. Measure how many replacements
actually execute in a separate instrumented build.

**Pair the trials.** Compare stock and candidate built from the same sources,
flags and toolchain. Check every byte before timing. Pin a physical core,
warm up, alternate order randomly within each paired block, save the seed,
and pause other heavy jobs. Aim for ≥30 independent blocks per configuration
and three seeds. Count a block once regardless of how many loop iterations
it contains. For short jobs, batch enough iterations to dominate timer noise.
Repeat with matched layout or relinking controls; record text size and the
runtime of the optimization pass. Keep regressions and the raw timings.

**Analyze.** Supply one CSV per workload, layout, seed and machine. Include
one row per block, with columns `block,baseline_ns,candidate_ns,baseline_hash,candidate_hash`.
Use actual SHA-256 output digests. Store order, input ID and other metadata
in additional columns or a sidecar. Run:

```sh
python3 benchmarks/pairs.py .local/results/rgb8.csv
```

The script rejects repeated block IDs, unequal hashes and nonpositive or
non-finite times. It reports median paired `baseline_ns / candidate_ns`
and a deterministic percentile interval from 10,000 block resamples.
The interval assumes independent blocks and says nothing about other CPUs.
Report elapsed times and speed ratios separately for each configuration.
Keep the input manifest, small raw CSVs, commands and result summary in
the reviewable evidence. Keep binaries and large datasets out of Git.
