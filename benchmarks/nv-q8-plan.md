# Can a faster x86 dot keep the existing result?

This plan precedes timing. The deployment question is a single CPU
thread computing one dense expert projection for one token. Preserve
the raw binary32 row output of llama.cpp `1579b02`. Start with the
same Q8_0 activation bytes and the same GGUF NVFP4 rows in all cases.
The vendor-specific activation encoder, routing, allocation, tensor-wide
multiply and remaining model are outside the measurement.

## Work and controls

Use z, Ryzen 9 9950X, logical CPU 14, sibling 30, nearest-even,
masked exceptions, FTZ and DAZ clear. Flags and errno are unobserved.
Measure both 2304-by-2304 gate/up and 2304-by-1152 down matrices of
physical layer 6, expert 47 of Inkling 2 Mini. Input packet SHA-256
`7aeb6e4c3face46b0ad9a462fda87921f71d36379bb364ed94744b892a3c7bc2`.
For seeds 11, 29 and 47 use respectively donor-d0-6, donor-d0-36
and donor-d1-36. These are captures from one unmodified CPU prompt
state. Keep the last case where the selected expert is fourth.
The six inputs are observations on one conditional continuation.

The primary comparison is the **x86 eight-lane result**, gate/up,
one reused matrix. Load the actual GCC 16.2 Zen 4 CPU backend on z,
check its hash and dispatch table, and call its row kernel directly
from C. Compare to the Clang 23 VNNI implementation with 16 interleaved
rows and separate groups of four signed-byte dots. Include per-vector
preparation in every tiled call. Retain the state of the art here as
the specific released ggml implementation, without assuming optimality.
Time the down projection and these controls as secondary comparisons.

- Repeat both widths over a sequence of 64 independently backed copies
  of the weight matrix (95.6 or 191.1 decimal MB). Write and consume 64
  separate result vectors. This exceeds one CCD's L3. It is a streaming
  proxy with repeated values. Do not equate it to 64 expert selections.
- For the reused case compare the same ggml baseline to packing once
  **per invocation** plus the same VNNI call. Include scale validation
  and layout conversion. Report the first-call loss and estimate the
  reuse required to amortize it. Both layouts keep nine bytes per 16
  weights. The packing process itself uses a second matrix buffer.
- Under the **Arm four-lane result** compare two VNNI scale decoders
  on the same packed data. The control converts shifted tags as halves
  and multiplies by the ordinary Q8 scale. The candidate shifts tags
  to float bit positions and lifts the activation scale by 2¹¹².
  Both include activation preparation. Run reused and streaming.
  Report absolute latency of the Arm order on x86. Never divide
  latencies from different output contracts to claim a speedup.

Do not tune or select variants on the confirmatory blocks. Later
attempts to improve the tile or layout get separate evidence.

## Admission and inference

Build the wrappers with Clang 23 at `-O3 -march=znver5 -fno-fast-math
-ffp-contract=off -fno-lto`. Use separate translation units for the
repetition loop and the kernels. Link a reversed-order control.
Inspect the actual instructions, libraries and repetition loop.
Differences between the installed vendor build and local flags are
part of the implementation comparison. The scale decoder comparison
uses matched flags.

Require the portable and native controls, including the two minimal
separation cases and the full scale-pair grid. Bind the physical
captures from both libraries and check the timed answers separately
with the integer oracle. Verify both layouts before measurement.
Validate every output word of each arm, including preflight,
calibration, warmup and all timed blocks. Poison output between calls
and check immutable inputs before and after each comparison. Retain
input, output, compiler and artifact hashes.

Apply the [paired protocol](README.md) including quiet-host, pinned
thread and scheduler exclusions. One session per layout. Use 30
randomly ordered pairs per seed, with repetitions calibrated to at
least 0.5 ms per arm. Warm once after calibration. A primary win
requires each layout and seed's paired median ratio and its bootstrap
95% lower endpoint to exceed one. Show median ns per matrix, ranges
of the per-seed estimates and intervals. Use 10,000 bootstrap draws.
Blocks estimate noise on this host. Seeds and layouts do not supply
independent samples of prompts, hardware or production traffic.
Report all admitted cases including losses. Keep excluded attempts
out of the speed estimates.
