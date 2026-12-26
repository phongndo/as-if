# Open problems

These questions are ranked by how much an answer would change the
[claims](docs/claim-register.md). The [method](docs/methodology.md)
asks what the caller observes, how little information can determine it
and which parts of a real implementation the evidence reaches. Each
item names an experiment or proof that could close one of those gaps.

1. The gap between a source program and its model. The recorded builds
   of [100 scalar functions](docs/math-core-cr.md) match two references
   on every input, [CORE-MATH](docs/math-audit.md) or a
   [second empirical reference](docs/math-audit.md#a-second-reference-for-the-other-64-functions),
   besides the interval oracle. Lean proves [all of them](docs/math-core-lean.md) as
   definitions translated from the C source. It also proves [38
   functions](docs/math64-lean.md) with at least 2⁶⁴ inputs. These include five of
   two or three binary32 arguments, 28 of one binary64 argument and five of two or three
   binary64 arguments. For these 38 Lean also rules out the
   [listed undefined operations](docs/math64-lean.md#limits) in the
   translation. This relies on the translation, the list of hazards,
   separate memory checks and C Annex F semantics.
   The [linked CPU images](docs/machine-code.md) have separate proofs for the
   38 larger-domain functions and the 101 binary32 entry points on x86-64 and
   AArch64. The proof starts from those bytes and assumes the machine model.
   The [cube-root shift](docs/math-core-cr.md#the-cube-root-shift) shows
   why source definedness still matters even with unchanged object bytes.
   The [raw comparisons](docs/scalar-words.md) include an instrumented
   build on every binary32 input. A compiler can eliminate a check or
   change the program before instrumentation.
   The [checked cube root](docs/checked-cbrt.md) keeps the typed
   operations and recovers the historical failure domain exactly.
   The [Payne–Hanek study](docs/reduction-windows.md) covers the two
   integer prefixes through the quadrant and fraction. It checks incoming
   guards separately and relates the word loops to arbitrary tables.
   [Bessel normalization](docs/shift-guards.md) already has separate
   bounds in the word model.
   *Next step* — compose those bounds with a typed check of the sign
   fold, normalization and stores through the output pointer. Then ask
   which table changes a caller could detect after rounding.

2. Vector functions on Arm and GPUs. [AVX-512](tests/oracle/evidence/avx512-full.json)
   and [NEON](tests/oracle/evidence/ports-full.json) have lane comparisons
   against their own scalar references over all binary32 inputs in one
   layout. The [word comparisons](docs/nan-messages.md#what-the-devices-did)
   go further. The Apple study puts each input in all four NEON lanes
   and checks every Metal reply. On the T4 the raw comparison covers
   logarithm and sine, plus input NaNs for the other functions.
   [Normalized sums](docs/math-audit.md#what-the-vector-and-device-sweeps-observe)
   cover the remaining CUDA inputs and can hide compensating errors.
   *Next step* — test whether the same message can recover host words
   for more CUDA functions. Look for an input outside the predicted
   exceptional set that returns the same marker. Repeat the lane study
   on an Arm core from another vendor.

3. Which uses of an LLVM operand must agree? For a [scalar comparison](docs/refinement.md#passes-with-a-fused-operation)
   with independent arguments, Lean reduces the choice of a source witness
   to an equation on defined words. Alive2 checks poison separately for
   the same fixtures. A caller that [combines two results](docs/choice-sharing.md)
   can rule out a pair even when each result is possible in isolation.
   *Next step* — check the joint result of two scalar calls that reuse an
   earlier freeze. Derive which choices can be made separately from the
   shared SSA definition and check the resulting pair against the IR.

4. LLVM's conversion of loaded BF16 values. LLVM 23.1.5 can flush a
   subnormal while lowering a `freeze`. The passes decline such inputs. LLVM
   alone still returns wrong words for some of them.
   *Next step* — send the [draft report](docs/upstream/llvm-bf16-freeze.md). It needs
   the maintainer's approval.

5. Timings on a second CPU. Nearly every measured ratio comes from one
   Zen 5 machine. The root and quotient folds also have [exploratory
   runs](docs/folds-hosts.md) on a shared Intel host and an Apple M4 Max, where the
   binary64 quotient fold is slower than the division.
   *Next step* — let the pass decline that case on Apple CPUs. Then plan the guarded
   RMSNorm.

6. When a rewrite should not fire. The staged inverse root is faster on
   hot arrays and slower on short ones, on subnormals and in a
   [force kernel](docs/staged-root.md).
   *Next step* — replay the archived losses as a fixed test set, and accept a
   cost rule only if it declines all of them and keeps the hot gain.

7. Guards that reject. The [guarded mean](docs/ordered-mean.md) replays a
   serial loop when it cannot decide, and then loses badly to exact tiles.
   The [signed sum](docs/ordered-sums.md) has no timing under the protocol.
   *Next step* — replace the serial replay with the eight-row tile, and
   measure the share of rejected rows on several models.

8. Stronger baselines for quantized dots. The [NVFP4](docs/inkling-dot.md)
   and [Q4 column](docs/q4-columns.md) gains are against the project's own
   kernels or a ggml path without VNNI.
   *Next step* — time them against ggml's repacked kernels with packing cost
   included.

9. The one-FMA BF16 rule in a compiler. [LLVM #131531](https://github.com/llvm/llvm-project/issues/131531)
   already discusses a correction from one FMA.
   *Next step* — compare its instruction count and latency with the
   [integer rule](docs/bfone.md) on x86, AArch64 and RISC-V code generation.

10. Physical RISC-V. The vector leaves have run only under
    [QEMU](docs/multi-arch.md).
    *Next step* — run the [leaf driver](tests/cross/leaves.py) natively on a
    board with RVV 1.0.

11. Prior results. The [comparison with earlier work](docs/claim-register.md#prior-art)
    leaves questions about the upward reciprocal schedules, the direct
    inverse root, the tree probes and the bound on signed sums.
    *Next step* — compare the hypotheses and cost models in the cited
    work with the corresponding statements here. Record derivations or
    counterexamples when an apparent difference could be a change of
    notation.

Small gains without a clear next user, such as the
[single byte permute](docs/byte-lookup.md) and its prefetch hints, are not
planned.

To work on one of these, see [Contributing](CONTRIBUTING.md).
