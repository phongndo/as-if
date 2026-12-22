# Open problems

Listed by how much an answer would change what this project can claim. Each
item names the first concrete step. The [claim register](docs/claim-register.md)
holds the current status of every result mentioned here.

1. Proofs of the elementary functions. All 100 scalar functions match two references on
   every input: [CORE-MATH](docs/math-audit.md) or a
   [second MPFR reference](docs/math-audit.md#a-second-reference-for-the-other-64-functions),
   besides the interval oracle. Lean proves [two of them](docs/math-core-lean.md),
   `cbrtf` and `exp2f`.
   *Next step:* prove `expf`, whose core more than 40 of the functions share, the
   logarithms and the other roots with the same checkers.

2. Vector functions on Arm and GPUs. The AVX-512, NEON and Metal versions and the
   CUDA build return the scalar words on [every
   input](tests/oracle/evidence/ports-full.json), for one device and build each. CI
   runs none of them.
   *Next step:* repeat the NEON sweep on a core from another vendor.

3. Poison and undef in the LLVM passes. [Alive2](docs/refinement.md) proves the
   scalar square-root fold and `x/y > 1` up to binary32. The binary64 queries and
   the binary32 quotients that use a wider product timed out. The other passes
   have not been checked.
   *Next step:* split the binary32 `x/y >= 1` query by exponent, then ask the
   same questions of `as-if-cuts`.

4. LLVM's conversion of loaded BF16 values. LLVM 23.1.5 can flush a
   subnormal while lowering a `freeze`. The passes decline such inputs. LLVM
   alone still returns wrong words for some of them.
   *Next step:* send the [draft report](docs/upstream/llvm-bf16-freeze.md). It needs
   the maintainer's approval.

5. Timings on a second CPU. Nearly every measured ratio comes from one
   Zen 5 machine. The root and quotient folds also have [exploratory
   runs](docs/folds-hosts.md) on a shared Intel host and an Apple M4 Max, where the
   binary64 quotient fold is slower than the division.
   *Next step:* let the pass decline that case on Apple CPUs. Then plan the guarded
   RMSNorm.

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
