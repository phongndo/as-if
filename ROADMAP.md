# Open problems

Listed by how much an answer would change what this project can claim. Each
item names the first concrete step. The [claim register](docs/claim-register.md)
holds the current status of every result mentioned here.

1. Proofs of the elementary functions. All 100 scalar functions match two references on
   every input: [CORE-MATH](docs/math-audit.md) or a
   [second MPFR reference](docs/math-audit.md#a-second-reference-for-the-other-64-functions),
   besides the interval oracle. Lean proves [all of them](docs/math-core-lean.md) as
   definitions translated from the C source. It also proves [38
   functions](docs/math64-lean.md) with at least 2⁶⁴ inputs, which no run can cover: five of
   two or three binary32 arguments, 28 of one binary64 argument and five of two or three
   binary64 arguments. For these 38 Lean also rules out the
   [listed undefined operations](docs/math64-lean.md#limits) in the
   translation. This relies on the translation, the list of hazards,
   separate memory checks and C Annex F semantics.
   The [linked CPU images](docs/machine-code.md) have separate proofs for the
   38 larger-domain functions and the 101 binary32 entry points on x86-64 and
   AArch64. The proof starts from those bytes and assumes the machine model.
   *Next step:* test the binary32 proofs with changed instructions, keeping
   decoded changes separate from unsupported instructions. The translation
   from C, other builds and the time spent on slow paths remain open.

2. Vector functions on Arm and GPUs. [AVX-512](tests/oracle/evidence/avx512-full.json)
   and [NEON](tests/oracle/evidence/ports-full.json) have lane comparisons
   against their own scalar references over all binary32 inputs in one
   layout. Metal and CUDA agree with the x86 reference on one 64-bit sum
   per function. [Compensating errors](docs/math-audit.md#what-the-vector-and-device-sweeps-observe)
   can preserve a sum. CI validates the records offline.
   *Next step* — compare GPU outputs directly, including NaN quietness,
   and repeat the NEON sweep on a core from another vendor.

3. Poison and undef in the LLVM passes. [Alive2](docs/refinement.md) proves
   `as-if`, `as-if-cuts` and the folds of `x/y` against 1 and ½ at the tested
   constants. For the passes with a fused operation, only poison is proved.
   *Next step:* formalize the argument that freezing each input once settles undef,
   which those passes rest on.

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
