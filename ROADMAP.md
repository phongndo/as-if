# Open problems

Listed by how much an answer would change what this project can claim. Each
item names the first concrete step. The [claim register](docs/claim-register.md)
holds the current status of every result mentioned here.

1. A second reference for the elementary functions. All 100 scalar
   functions match one interval oracle, and 36 of them also match
   [CORE-MATH](docs/math-audit.md). An error shared by the kernel and the
   oracle's formula for one of the other 64 would go unseen.
   *Next step:* give each of the 64 a second formula from a different
   identity, and compare the two on the [fixed corpus](tests/oracle/cases.py)
   before attempting a full sweep.

2. Vector functions on Arm and GPUs. The 100 AVX-512 functions match the
   scalar core on [every input](tests/oracle/vector_sweep.c). The NEON, Metal
   and CUDA sweeps predate later corrections and have no tracked log.
   *Next step:* build the same sweep driver for NEON and archive its record.

3. Poison and undef in the LLVM passes. [Alive2](docs/refinement.md) proves the
   scalar square-root fold and `x/y > 1` up to binary32. The binary64 queries and
   the binary32 quotients that use a wider product timed out. The other passes
   have not been checked.
   *Next step:* split the binary32 `x/y >= 1` query by exponent, then ask the
   same questions of `as-if-cuts`.

4. LLVM's conversion of loaded BF16 values. LLVM 23.1.5 can flush a
   subnormal while lowering a `freeze`. The passes decline such inputs. LLVM
   alone still returns wrong words for some of them.
   *Next step:* reduce the
   [two examples](docs/compiler-audit.md#bf16-loads-that-llvm-flushes) to an
   upstream report. Sending it needs the maintainer's approval.

5. Timings on a second CPU. Nearly every measured ratio comes from one
   Zen 5 machine.
   *Next step:* find an Intel AVX-512 host and run the
   [prepared comparison](benchmarks/folds-plan.md) of the root and quotient folds.
   The first attempt got a CPU without AVX-512. Then plan the guarded RMSNorm.

6. When a rewrite should not fire. The staged inverse root is faster on
   hot arrays and slower on short ones, on subnormals and in a
   [force kernel](docs/staged-root.md).
   *Next step:* replay the archived losses as a fixed test set, and accept a
   cost rule only if it declines all of them and keeps the hot gain.

7. Guards that reject. The [guarded mean](docs/ordered-mean.md) replays a
   serial loop when it cannot decide, and then loses badly to exact tiles.
   The [signed sum](docs/ordered-sums.md) has no timing under the protocol.
   *Next step:* replace the serial replay with the eight-row tile, and
   measure the share of rejected rows on several models.

8. Stronger baselines for quantized dots. The [NVFP4](docs/inkling-dot.md)
   and [Q4 column](docs/q4-columns.md) gains are against the project's own
   kernels or a ggml path without VNNI.
   *Next step:* time them against ggml's repacked kernels with packing cost
   included.

9. The one-FMA BF16 rule in a compiler. [LLVM #131531](https://github.com/llvm/llvm-project/issues/131531)
   already discusses a correction from one FMA.
   *Next step:* compare its instruction count and latency with the
   [integer rule](docs/bfone.md) on x86, AArch64 and RISC-V code generation.

10. Physical RISC-V. The vector leaves have run only under
    [QEMU](docs/multi-arch.md).
    *Next step:* run the [leaf driver](tests/cross/leaves.py) natively on a
    board with RVV 1.0.

11. Unresolved priority. Four results have no settled origin: the upward
    reciprocal schedules, the direct inverse root, the tree probes and the
    bound on signed sums.
    *Next step:* obtain the papers listed as
    [not confirmed](docs/claim-register.md#prior-art) and compare the exact
    statements.

Small gains without a clear next user, such as the
[single byte permute](docs/byte-lookup.md) and its prefetch hints, are not
planned.

To work on one of these, see [Contributing](CONTRIBUTING.md).
