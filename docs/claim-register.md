# Claim register

[Research guide](README.md) · [Verification scope](../VERIFICATION.md) · [Counterexamples](review.md) · [Run the checks](running.md)

One row per claim, as it stands now. A row covers only the inputs, model and
machine it names. IDs are stable. A letter separates claims that share one
number. CLM-046 was never used.

## How to read a row

| Status | Meaning |
|---|---|
| Proved | A kernel-checked Lean theorem about the stated model. It does not cover a compiler, a driver or silicon. |
| Exhaustive | Every input in the stated domain ran on the stated build. |
| Sampled | Selected inputs, prompts or models. |
| Measured | Paired timings with a tracked archive. |
| Corrected | The claim failed as first stated. The row gives the failure and the repair. |
| Certified | A finite exact computation outside Lean, such as an integer case check. |
| Withdrawn | The claim is false or has no evidence. The row states what was shown instead. |
| Open | No conclusion. |

**Checked** says what was re-examined, and when: the theorem statement,
the raw timings, the code or the literature. `Carried` means the row rests on
its earlier evidence and was not repeated. `replayed` means that the listed
commands ran again and passed, and nothing more. Several of them read retained records.

Unless a row says otherwise:

- Rounding is to nearest, ties to even, with gradual underflow. Exception
  flags, traps and `errno` are outside the contract.
- Timings come from one Ryzen 9 9950X (Zen 5) with Clang/LLVM 23.1.5. A ratio
  is baseline time over candidate time, so below one is a loss. A range spans
  the medians of the recorded sessions. Intervals within a session understate
  the uncertainty, because blocks drift. Do not compare or multiply ratios
  from different rows.
- Machine-code theorems trust hand-written instruction models. They assume no
  faults, no address wrap and no overlap between code and data.
- Lean proofs use only `propext`, `Classical.choice` and `Quot.sound`.
  `make proof replay` checks all of them.

## Narrow formats

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-001 | Two monotone byte maps that cross every threshold at the same adjacent inputs agree on the interval. `257 × 0xff00ff = 2³² − 1` is the unique nearest multiplier on its grid. | Proved for the integer statements, exhaustive for the C functions | The link from C rounding to the grid is tested, not proved. | [Study](evidence.md), [Thresholds](../AsIf/Semantics/Thresholds.lean), [Quantize257](../AsIf/Optimizations/Quantize257.lean). `make ir exhaustive` | 2026-12-21: replayed |
| CLM-002a | Adding `0x7fff + (h & 1)` and taking the high half rounds every binary32 word to BF16, with NaNs handled separately. | Proved, exhaustive on x86-64 and Arm hosts | Quiets NaNs and keeps sign and high payload bits. | [Study](bf16.md), [proof](../AsIf/Kernels/BF16Correct.lean). `make cpu-all` | 2026-12-21: replayed |
| CLM-002b | `VCVTNEPS2BF16` differs from that contract exactly on `±[0x00008001, 0x007fffff]`. Lifting subnormals by one binade repairs it. | Proved in the model, exhaustive on Zen 5 | The sweep converts unlifted inputs with `VCVTNE2PS2BF16` only. The flush is documented by Intel and was already reported in other projects. | [Lift proof](../AsIf/Optimizations/BF16Lift.lean). `make packed packed-all` | 2026-12-21: code of the sweep |
| CLM-002c | The 39-byte scalar and 316-byte packed x86 routines meet the contract, return, and write only their output. | Proved from decoded bytes | Correct for every MXCSR, since the modeled conversion ignores it. | [Study](x86.md), [row proof](../AsIf/X86/BF16Row.lean). `make x86-text row-text` | 2026-12-21: statement, and an instance with subnormals and DAZ/FTZ set |
| CLM-003 | A 956-byte SPIR-V module and one 132-byte RADV executable compute the same conversion under any interleaving. | Proved for the captured bytes, exhaustive on one RDNA 2 GPU | One Mesa version and binary layout. The instructions the GPU fetches cannot be read back. | [Study](gpu.md), [proof](../AsIf/GPU/Comparison.lean). `make gpu-soft shader-check`; `make gpu-all` on hardware | 2026-12-21: statement |
| CLM-007a | Rounding a binary32 FMA to odd, built from two directed FMAs, gives the correctly rounded binary16 or BF16 FMA. | Proved | Round-to-odd is known. The theorem models the format conversions, not a compiler. | [Study](odd.md), [proof](../AsIf/Optimizations/OddFMA.lean). `make odd-proof odd-native` | 2026-12-21: replayed |
| CLM-007b | AVX-512F and FMA features are enough to lower `as-if-odd`. | Withdrawn | False with software floating point, and false when 512-bit vectors are not legal. See CLM-091. | [Compiler audit](compiler-audit.md). `make llvm-lowering` | 2026-12-21: code generation for seven x86 CPUs |
| CLM-008a | One nearest binary32 FMA and an integer test on the addend's exponent and sign give the correctly rounded BF16 FMA for all 2⁴⁸ triples. | Proved, and no error in an independent count over all finite triples | The hardware FMA is assumed to conform. NaN results agree by class. The one-FMA approach is [known](#prior-art); the integer-only rule and its proof are the contribution. | [Study](bfone.md), [proof](../AsIf/Optimizations/BFOne/Bits.lean). `make bfone-proof bfone-native`, `make bfone-recount` | 2026-12-21: statement, literature, separate C count |
| CLM-008b | Double rounding through binary32 errs on 732,836,715,056 of 278,189,309,952,000 ordered finite BF16 triples (0.263%). | Proved, and matched by an independent count | Uniform over encodings, not over real workloads. | [Census proof](../AsIf/Optimizations/BFOne/Census.lean). `make bfone-census`, [separate count](../tests/llvm/bfone_recount.c): `make bfone-recount` | 2026-12-21: separate C count |
| CLM-008c | A 261-bit intermediate is needed before double rounding is harmless for BF16 FMA. | Proved | The number was published first in [LLVM #131531](https://github.com/llvm/llvm-project/issues/131531). The sharpness proof is ours. | [Threshold proof](../AsIf/Optimizations/BFOne/Threshold.lean). `make bfone-precision` | 2026-12-21: literature |
| CLM-008d | On a hot row the packed one-FMA pass runs 1.581–1.591× as fast as the project's own round-to-odd pass. | Measured | The baseline is the project's earlier pass. A handwritten two-FMA kernel is faster (the candidate runs at 0.883–0.891 of its speed). Streaming gives 1.061–1.069. The elementwise pass loses (0.798–0.801). A [second session](retime.md) gave 1.575–1.600 hot and 1.021–1.025 streaming. | [Results](bfone-results.md). `make evidence-bf16` | 2026-12-21: raw timings, repeated |

## Comparisons without the operation

These rewrites keep the Boolean result of a comparison and drop the expensive
operation. The LLVM passes are C++ checked by tests. No Lean theorem covers
the C++.

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-004a | `RN(√x) < y` equals `x ≤ RD(a·y)`, where `a` is the word before `y`, for all binary32 and binary64 words. | Proved | The arithmetic is known (Tuckerman, Markstein). GCC folds such comparisons only under unsafe-math flags. LLVM 23.1.5 folds only a zero threshold. | [Study](root.md), [proof](../AsIf/Optimizations/RootCompare.lean). `make root-proof root-native` | 2026-12-21: literature, fuzzed pass |
| CLM-004b | A comparison of up to 32 rounded monotone steps in one variable has an exact preimage. | Proved per step, tested as a pass | The preimage idea is due to Michel and to Bagnara et al. | [Study](chains.md), [proof](../AsIf/Optimizations/Chain.lean). `make chain-proof chain-native` | 2026-12-21: literature, fuzzed pass |
| CLM-004c | The same method removes the square root in an RMS silence test. | Proved, measured on audio | One FFmpeg workload. | [Study](rms.md). `make rms-isa evidence-core` | 2026-12-21: replayed |
| CLM-005a | `RN(x/y) > c` can be decided without a division for a positive normal `c`. For `c` of ½ or 1, `RN(x/RN(y−x)) > c` needs one FMA. | Proved | The absence of a tie is known. The rewrite is a direct corollary. | [Quotients](divide.md), [differences](difference.md), [proof](../AsIf/Optimizations/Divide.lean). `make divide-proof difference-proof` | 2026-12-21: literature, fuzzed pass |
| CLM-005b | The `> 1` rewrite runs 2.260–2.291× as fast as a vector division. | Measured | Hot binary32 rows of 2,048 pairs only. The related `> 0.5` rule gives 1.03–1.18 at 257 pairs, 0.784–0.786 at 7, and 0.995–0.998 when streamed. | [Results](quotient-results.md). `make evidence-quotient` | 2026-12-21: raw timings |
| CLM-005c | The binary64 midpoint product for `> 0.3f` is about twice as slow as the division (0.506–0.508). | Measured negative result | Same conditions as CLM-005b. | [Results](quotient-results.md). `make evidence-quotient` | 2026-12-21: raw timings |
| CLM-005d | The literal root fold is about twice as fast as LLVM's loop on a Skylake-SP host and an Apple M4 Max. The `x/y > 1` fold helps on the first and, in binary64, hurts on the second. | Exploratory | 2,048 elements in cache. One session on a shared Intel VM, two on a laptop in use. Short rows lose. | [Results](folds-hosts.md). `make evidence-quotient` | 2026-12-21: new measurement |
| CLM-006a | A bit-vector non-maximum suppression with a sort bypass returns the same list as the scalar greedy algorithm. | Proved for the algorithm | Stable sorting is a premise. The C++, tensor layout and dispatcher are tested, by a target outside CI. | [Study](nms.md), [proof](../AsIf/Optimizations/NMS.lean). `make iou-isa`; `make nms-check` with torchvision | 2026-12-21: commands |
| CLM-006b | On three captured images the operator runs 13.537–13.964× as fast as torchvision. | Measured | The baseline is scalar. Vectorizing gives 6.74–7.27, skipping the sort 1.57–1.70, and the threshold arithmetic only 1.33–1.35. The reverse scan is faster than this candidate. | [Results](nms-results.md). `make evidence-vision` | 2026-12-21: raw timings |
| CLM-006c | The whole detector does not get faster (1.0001–1.0008; 69 of 180 blocks lose). | Measured negative result | Faster R-CNN on the same three images. | [Results](nms-results.md). `make evidence-vision` | 2026-12-21: raw timings |
| CLM-009a | `RN(hypot(x, y)) < r` can be decided by two FMAs with a certified guard and an exact fallback. Halfway cases exist in both parities. | Proved, with decoded x86 loops and one captured RDNA 2 binary | The binary64 form needs its exact path near the circle. The C wrapper, which computes the constants and settles unclear lanes, and the binary64 array routine are tested only. | [Study](hypot.md), [proof](../AsIf/Optimizations/HypotCompare.lean), [exact path](../AsIf/Optimizations/HypotExact.lean). `make hypot hypot-text` | 2026-12-21: scope |
| CLM-009b | Widening the squares to binary64 always gives the rounded binary32 norm. | Withdrawn | [Counterexamples and the exact hypotheses](hypot-audit.md). | `make hypot-widen` | 2026-12-21: two witnesses recomputed |
| CLM-009c | The AVX-512 binary32 radius test runs about 35–41× as fast as a scalar loop on hot rows. | Corrected | The earlier 35–143 range came from link order: the baseline took about 2.0 ns in one order and 7.7–8.1 ns in the other. The baseline is scalar. | [Results](hypot-results.md). `make evidence-math` | 2026-12-21: raw timings |
| CLM-010a | A comparison of `cbrt(x)` with a constant has an exact preimage. | Proved | Assumes a correctly rounded `cbrt`, so the pass needs the contract in CLM-011b. | [Study](cbrt.md), [proof](../AsIf/Optimizations/CbrtCompare.lean). `make cbrt-native` | 2026-12-21: replayed |
| CLM-011a | A comparison (`<`, `≤`, `>`, `≥`) of a nondecreasing function on a binary format with a constant folds to one or two comparisons of the input. | Proved | Hypotheses: the function is nondecreasing, and it returns NaN exactly below some point. | [Study](explog.md), [proof](../AsIf/Optimizations/MonotoneCompare.lean). `make explog-native` | 2026-12-21: statement |
| CLM-011b | The library-call passes preserve ordinary LLVM IR. | Withdrawn | A function's name does not fix its meaning. These passes now act only on calls marked `"as-if-math"="rne-v1"`, a promise of correct rounding that the caller must keep. | [Counterexamples](compiler-audit.md). `make math-contracts` | 2026-12-21: refusal without the marker, fuzzing with it |
| CLM-011c | Lean proves the comparison rules for the later special functions. | Withdrawn | For about a dozen families, from `lgamma` to `sech`, Lean proves only order facts about an arbitrary integer function, with the cut as a hypothesis. Those facts mention no rounding and no NaN. | [Compiler audit](compiler-audit.md), [math functions](math-core-cr.md) | 2026-12-21: statements |

## Roots and reciprocals

Two different targets appear here. The **staged** result rounds twice,
`RN(1/RN(√x))`. The **direct** result rounds once, `RN(1/√x)`.

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-018a | The staged and direct results differ on 556,013,448 of the 2,139,095,039 positive finite binary32 inputs. | Exhaustive | An earlier text treated them as equal. That is withdrawn. | [Study](rsqrt-cr.md), [counter](../tests/oracle/direct_count.cpp). `make direct-oracle` | 2026-12-21: recounted with exact integers |
| CLM-018b | The scalar and AVX-512 inverse-root kernels return the direct result. | Exhaustive on Zen 5 | The scalar kernel also matched CORE-MATH on every input. Timings and device claims from the original text are withdrawn. | [Study](rsqrt-cr.md). `make rsqrt-cr-full`; `python3 -B tests/oracle/core_math.py PATH --function rsqrtf` | 2026-12-21: CORE-MATH comparison |
| CLM-018c | The two binary32 terms used for a midpoint square are its exact value. | Withdrawn | The split loses bits on some inputs and still gives the right sign on all of them. | [Study](rsqrt-cr.md). `make rsqrt-split` | 2026-12-21: replayed |
| CLM-036 | One upward FMA update followed by one nearest update gives the correctly rounded reciprocal when the seed error is below `4097u − 4098u²`. | Proved, with a failing seed at each end | Normalized significands only. Operand conversion, the estimate and the instruction bytes are separate. The iteration is known; we did not find this schedule or bound elsewhere. | [Study](staged-root.md), [proof](../AsIf/Optimizations/UpInverse.lean). `make up-inverse-full` | 2026-12-21: statement, literature, all 2³² inputs of the pass |
| CLM-037 | One estimate and a fixed residual bias give the staged result with no square root and no division. | Exhaustive on Zen 5, certified bounds | Vectors with every lane in `[2⁻¹⁰², ∞)`. Any other lane sends the whole vector to the native root and division. A particular x86 estimate instruction. | [Study](staged-root.md). `make staged-full staged-grid` | 2026-12-21: code |
| CLM-038 | Replacing the division raises staged throughput by 1.240–1.333×. | Measured | 4,096 hot inputs. The upper end comes from slow baseline runs, so about 1.24 is the safe figure. Dependent chains lose. | [Study](staged-root.md), [records](../benchmarks/evidence/staged-root.tar.gz) | 2026-12-21: raw timings |
| CLM-039 | An opt-in LLVM pass gives the same staged words and 1.246–1.384× on hot arrays. | Exhaustive for the words, measured for speed | No gain when streamed (0.996–1.002). Losses on a force kernel (0.843–0.854), on subnormals (0.840–0.851) and at 16 elements (0.889–0.999). A [second session](retime.md) gave 1.232–1.307 on hot arrays and 0.800–1.127 at 16. There is no cost model. | [Study](staged-root.md), [records](../benchmarks/evidence/staged-late.tar.gz). `make up-inverse-native` | 2026-12-21: raw timings, generated code, repeated |
| CLM-040 | Lifting subnormal inputs by an exact conversion or subtraction keeps the staged result and avoids a slow path. | Proved for the two identities, exhaustive and measured on Zen 5 | All-subnormal input: 2.419–2.423× over the native root. Normal input pays for the lift. | [Study](staged-root.md), [records](../benchmarks/evidence/staged-lift.tar.gz). `make lift-full` | 2026-12-21: command |
| CLM-041 | Two upward FMAs and one nearest FMA finish the reciprocal below a sharp seed bound of about `2u`. | Certified | Kahan's notes give the iteration. Priority of this schedule is unresolved. | [Study](staged-root.md). `make staged-grid` | 2026-12-21: literature |
| CLM-042 | On a T4 one estimate can replace two and keep both roundings. | Exhaustive on one T4, measured | The guarded kernel was slower (0.910–0.923). On feedback chains, exposing only the final word gained 1.118–1.206×. Dropping the guards gained 1.311–1.342×, but is right only for this GPU's estimate table. Maps gained nothing. | [Study](staged-root.md), [records](../benchmarks/evidence/cubic/t4.txt). `make evidence-math` | 2026-12-21: archived ratios |
| CLM-048 | A binary64 square root, then a binary64 reciprocal, then one narrowing gives the direct result for every positive finite binary32 input. | Proved, including the decoded 41-byte x86 leaf | Needs the MXCSR condition in CLM-092. A sibling formula was already published without a proof. | [Study](direct-root.md), [proof](../AsIf/Optimizations/WideRoot.lean), [leaf](../AsIf/Optimizations/WideX86.lean). `make wide-root-text wide-root-full` | 2026-12-21: statement, 409 inputs, literature |
| CLM-054 | Narrowing `RN64(√x) · RN64(1/x)` also gives the direct result. | Proved, including the decoded 47-byte leaf | As CLM-048. CORE-MATH uses this arrangement. | [Proof](../AsIf/Optimizations/WideParallel.lean), [leaf](../AsIf/Optimizations/WideParallelX86.lean). `make wide-root-full` | 2026-12-21: statement, 409 inputs, literature |
| CLM-049 | Two seven-operation binary32 corrections give the direct result from any estimate within 2.5 U. | Proved | Positive finite inputs. The rounding mode of each step is part of the statement. | [Study](direct-root.md), [first](../AsIf/Optimizations/LateIEEE.lean), [second](../AsIf/Optimizations/HalleyIEEE.lean). `make proof` | 2026-12-21: statements |
| CLM-050 | Two affine finishing steps can replace the three in that correction at the PTX estimate bound. | Withdrawn | Three inputs need incompatible coefficients. | [Study](direct-root.md), [RootAffine](../AsIf/Optimizations/RootAffine.lean) | 2026-12-21: the three required answers only |
| CLM-051 | An estimate function that meets the PTX bound can be qualified for the shorter ending by 511 tests, and no fewer suffice. | Proved | Worst case over all functions that meet the bound. A known scaling law would need fewer. | [Study](direct-root.md), [proof](../AsIf/Optimizations/LinearPTX.lean) | 2026-12-21: statement |
| CLM-052a | On a T4 the direct root speeds up an all-pairs force kernel by 1.244× at 40,960 particles. | Measured | The ratio of medians is 1.218, and 13 of 90 blocks lose. At 20,480 particles the result is steadier (1.284–1.287). One allocation and one build. Streaming maps show no gain. | [Study](direct-root.md), [records](../benchmarks/evidence/force/t4.txt) | 2026-12-21: raw timings |
| CLM-052b | The first listing checkers rejected discarded results and overwritten counters. | Corrected | They accepted both. The repaired readers reject them and accept the two archived listings. | [Study](direct-root.md), [reader](../benchmarks/force_graph.py). `make bench-test` | 2026-12-22: replayed |
| CLM-053 | The reduced AVX2 and AVX-512 kernels return the direct result. | Exhaustive on Zen 5 with Clang and GCC | The AVX2 graph is proved given the seed bound. The AVX-512 argument still lacks a complete link to the word graph. | [Study](direct-root.md), [proof](../AsIf/Optimizations/DirectIEEE.lean). `make direct-full` | 2026-12-21: replayed |
| CLM-055 | The x86 kernels without exponent reduction return the direct result under their seed bounds. | Proved, exhaustive on Zen 5 | AVX2 subnormals are lifted first. | [Study](direct-root.md), [AVX2](../AsIf/Optimizations/UnscaledCubic.lean), [AVX-512](../AsIf/Optimizations/Plain14.lean). `make unscaled-full` | 2026-12-21: statements, command |
| CLM-056 | Removing exponent reduction makes the AVX-512 kernel faster. | Withdrawn | It runs at 0.939–0.952 of the reduced kernel's speed on hot rows. It is 4.428–4.490× as fast as a binary64 root and division, which is a weak baseline, and 1.267–1.273× when streamed. | [Study](direct-root.md), [records](../benchmarks/evidence/dx16-core.tar.gz) | 2026-12-21: raw timings |
| CLM-057 | Two exact lifts keep the AVX2 direct result on subnormals and beat the multiplying wrapper there. | Proved for positive lanes, exhaustive, measured | All-subnormal arrays only. Ordinary arrays do not change. The baseline is sensitive to link order. | [Study](direct-root.md), [proof](../AsIf/Optimizations/FastLift.lean), [records](../benchmarks/evidence/dx-lifts.tar.gz). `make direct-lifts-full evidence-math` | 2026-12-22: replayed |

## Elementary functions

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-025a | The 100 scalar binary32 functions in `math_core_cr.h` are correctly rounded. | Exhaustive against the project's interval oracle | One ledger per function, each for a recorded binary. Lean proves two of the functions, CLM-025g and CLM-025h. The original claim failed on [many inputs](math-audit.md) and was repaired. | [Ledgers](../tests/oracle/evidence/full/index.tsv), [audit](math-audit.md). `make oracle-coverage math-core-cr` | 2026-12-21: see CLM-025b |
| CLM-025b | 36 of those functions match CORE-MATH on all 2³² inputs. | Exhaustive | CORE-MATH commit `df4d068f`, nearest rounding, NaN by class. This is the only comparison with code written outside the project. CLM-025f covers the other 64 functions. | [Audit](math-audit.md). `python3 -B tests/oracle/core_math.py PATH` | 2026-12-21: new comparison, 0 mismatches |
| CLM-025c | The 100 AVX-512 functions return the scalar words. | Exhaustive on Zen 5 | One build with Clang 23.1.5. NaNs agree by class and are quiet. CI checks that the recorded sources are unchanged and does not repeat the sweep. | [Record](../tests/oracle/evidence/avx512-full.json), [driver](../tests/oracle/vector_sweep.c). `make oracle-vector-sweep` | 2026-12-21: full sweep |
| CLM-025d | The 100 NEON and 100 Metal functions, and the scalar header compiled for CUDA, return the scalar words. | Exhaustive on one Apple M4 Max CPU and GPU and one T4 | One build each. Agreement is by a 64-bit digest of all 2³² results per function, plus a direct comparison for NEON. NaNs agree by class and are quiet. The eight functions of the older CUDA file were not run. | [Record](../tests/oracle/evidence/ports-full.json), [reader](../tests/oracle/ports_record.py). `make oracle-coverage` | 2026-12-21: full sweeps |
| CLM-025f | The other 64 functions match a second reference on all 2³² inputs. | Exhaustive | Written in this project, from MPFR and other identities than the interval oracle. Its error margins are measured, not proved. Conventions at poles and infinities are shared. | [Record](../tests/oracle/evidence/second-full.json), [reference](../tests/oracle/second.h). `make oracle-second`; `make oracle-second-sweep` | 2026-12-21: new comparison, 0 mismatches |
| CLM-025g | `cbrtf` returns the correctly rounded cube root of every binary32 word. | Proved for the Lean definition generated from the C source | No hypotheses. NaN results are `0x7fc00000`, while C keeps a payload. The translation is trusted, compared with the source on every run and tested on a sample. The compiled code is covered by CLM-025a only. 98 functions are translated but not proved. | [Study](math-core-lean.md), [proof](../AsIf/MathCore/Cbrt.lean), [translation](../tests/oracle/lean_core.py). `make replay oracle-lean-source oracle-lean-core` | 2026-12-21: new proof |
| CLM-025h | `exp2f` returns the binary32 word nearest to the real number 2^x for every finite input, ties to even, with subnormal results and overflow. | Proved for the Lean definition generated from the C source | 2^x is Mathlib's real power. Infinities and NaN are stated separately. The limits of CLM-025g apply. The part with Mathlib is not in CI. | [Study](math-core-lean.md), [proof](../real/AsIfReal/Exp2.lean), [core](../AsIf/MathCore/Exp2Main.lean). `make replay proof-real oracle-lean-source oracle-lean-core` | 2026-12-22: new proof |
| CLM-025e | Lean proves the Payne–Hanek reduction and the exception tables. | Withdrawn | The Payne–Hanek lemma is linear arithmetic on the exponent. The table lemma assumes the function is right outside the table. | [MathCoreCR](../AsIf/Optimizations/MathCoreCR.lean) | 2026-12-21: statements |
| CLM-077 | One frozen scalar build returns the same words as the candidate of every ledger. | Exhaustive on Zen 5 | Transfers the comparison only. One function is its own control. | [Audit](math-audit.md). `make oracle-compare-control`; `python3 -BO tests/oracle/crosscheck.py --archived` | 2026-12-22: replayed |
| CLM-010b | The integer and binary32 cube root is correctly rounded on every binary32 input. | Exhaustive on Zen 5, one RDNA 2 GPU and one T4 | The kernel is not proved in Lean. The scalar version also matched CORE-MATH. | [Study](cbrt.md), [T4 log](../tests/colab/evidence/t4-pilot.txt). `make cbrt-all`; `make gpu-cbrt-all` on hardware | 2026-12-21: scalar, against CORE-MATH |
| CLM-010c | The original Vulkan cube root returns quiet NaNs. | Corrected | It returned signaling NaNs. The repaired shader passes on the tested AMD pipeline. | [Study](verification-tiers.md). `make gpu-cbrt-special` | 2026-12-22: replayed |
| CLM-078 | Two selections of glibc's scalar `expf` differ on exactly two inputs, through one FMA contraction. | Exhaustive under pinned x86 dispatch | Both inputs were reported publicly in 2020. | [Study](vector-exp.md). `make expf-ledger` | 2026-12-21: replayed |
| CLM-079 | Polynomial degrees 10, 8, 7, 6, 6 and 5 suffice for the six fitted table sizes. | Exhaustive on Zen 5 | Two compilers and two input layouts. | [Study](vector-exp.md). `make expf-ledger` | 2026-12-21: command |
| CLM-080 | Smaller degrees are impossible in that family. | Certified | One shared polynomial and three evaluation orders. Other reductions and scale rules are open. | [Study](vector-exp.md). `make expf-design` | 2026-12-21: command |
| CLM-081 | A vector cubic returns glibc's scalar `expf` words, and the eight-entry kernel runs 1.701–1.862× as fast as narrowed vector binary64. | Exhaustive for the words, measured for speed | glibc's 16-lane `expf` is faster and less accurate. The four-lane result is inconsistent. | [Study](vector-exp.md), [records](../benchmarks/evidence/xp-clang.tar.gz) | 2026-12-21: raw timings |

## Ordered sums and normalization

These results keep the answer of a *serial* loop while computing in
parallel. Reproducible-summation libraries define a different answer.

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-063 | Rounding a binary32 square before widening makes the narrowed mean independent of the summation order. | Withdrawn | Three terms suffice to change it: `3eaaaab3` becomes `3eaaaab2` when the first term moves last. | [Study](ordered-mean.md). `make mean-portable` | 2026-12-21: rerun with exact integers |
| CLM-064 | Two nonnegative sums of `n` equal terms in any order differ by at most `n − 1` representable steps. | Proved | Nearest-even sums. Within one binade this follows from Rump's Lemmas 1 and 2. The version across binades is ours. | [Study](ordered-mean.md), [proof](../AsIf/Optimizations/OrderDistance.lean) | 2026-12-21: statement, literature |
| CLM-066 | If both ends of that interval narrow to one word, a striped sum may replace the serial one. | Proved for lists without NaNs | The compiler match, memory accesses and poison are tested, not proved. | [Study](ordered-llvm.md), [proof](../AsIf/Optimizations/OrderedStripes.lean). `make ordered-llvm` | 2026-12-21: statement, fuzzed loops |
| CLM-067 | A short interval can also certify a function of the mean when two means are possible. | Proved | At most 2²⁷ terms and no NaNs. No consistent gain on the captured data. | [Study](ordered-llvm.md), [proof](../AsIf/Optimizations/CastWindow.lean) | 2026-12-21: statement |
| CLM-065 | A guarded RMSNorm runs 5.569–5.987× as fast as the installed ggml operator on recorded decode rows. | Measured | One core. ggml keeps a serial chain. Against 8-row exact tiles the gain is 4.760–5.112×. Short rows lose, and rows that fail the guard run at 0.173 of the tiles' speed. No effect on a whole model has been shown. | [Study](ordered-mean.md), [records](../benchmarks/evidence/mean.tar.gz) | 2026-12-21: raw timings |
| CLM-068 | An opt-in LLVM pass speeds up the same C loop by 5.706–6.212× over stock Clang. | Measured | Stock Clang keeps the serial chain. Against 8-row exact tiles the gain is 4.705–5.088×. When every row fails the guard it runs at 0.923 of stock and 0.173 of the tiles. Operator only. | [Study](ordered-llvm.md), [records](../benchmarks/evidence/ordered.tar.gz) | 2026-12-21: raw timings |
| CLM-069 | Two signed sums differ by at most the value of `n − 1` steps above a separately computed sum of magnitudes. | Proved for a finite upper end | Sharpness for two sums is open. | [Study](ordered-sums.md), [proof](../AsIf/Optimizations/SignedDistance.lean) | 2026-12-21: statement, literature |
| CLM-070 | A binary32 sum of magnitudes can certify a parallel binary64 sum for a loop that returns binary32. | Proved for lists, sampled on two CPUs | The guard rejects some rows, which then need the serial loop. | [Study](ordered-sums.md), [proof](../AsIf/Optimizations/SignedGuard.lean). `make signed-portable` | 2026-12-21: statement, an accepting instance |
| CLM-071 | The exact error bound is enough to round the radius before testing the two ends. | Withdrawn | It fails at overflow: both ends narrow to infinity while the sum narrows to `7f400000`. The representable bound is needed. | [Study](ordered-sums.md) | 2026-12-21: rerun with exact integers |
| CLM-072 | Guard decisions agree between x86-64 and Arm for a fixed contraction policy. | Sampled | Changing the policy changes some decisions even when the totals agree. CI pins both trace hashes and runs on x86-64 only. The Arm half is one archived run on an Apple M4 Max. | [Study](ordered-sums.md), [Arm log](../tests/kernels/signed_arm.txt). `make signed-portable` | 2026-12-21: Arm run archived |
| CLM-073 | On x86-64, `FLT_EVAL_METHOD == 0` is enough for each binary64 operation to round once. | Withdrawn | Clang 23.1.5 without SSE2 uses the x87 unit. Both passes now decline. | [Study](ordered-llvm.md). `make ordered-llvm signed-llvm` | 2026-12-21: commands |
| CLM-074 | An LLVM guard keeps ordered signed sums and two dot products unchanged. | Sampled | Two contraction policies. General IR refinement and speed are open. | [Study](ordered-sums.md). `make signed-llvm` | 2026-12-21: fuzzed loops |
| CLM-075 | Moving the target class together with its logit keeps the cross-entropy loss. | Withdrawn | The loss changes in both directions. MPFR and one ggml build agree on the dependence. | [Study](ordered-loss.md). `make loss-orders` | 2026-12-21: replayed |
| CLM-076 | Every ordered sum of 1 and up to 2²⁹ nonnegative terms under a common cap narrows to 1, exactly when two inequalities hold. | Proved | The cap must hold for the actual terms. When the inequalities fail, some sum misses 1, not all of them. | [Study](ordered-loss.md), [proof](../AsIf/Optimizations/OnePlus.lean). `make one-plus` | 2026-12-21: statement |
| CLM-062 | Changing only the square root or only the sum can reconcile the CPU and Metal RMSNorm outputs. | Withdrawn | Lean proofs exclude it for 7/16 and two observed lanes. One M5 Pro. | [Study](inkling-rms.md), [proof](../AsIf/Optimizations/ReciprocalGap.lean). `lake env leanchecker AsIf.Optimizations.ReciprocalGap` | 2026-12-22: replayed |
| CLM-016a | Fixed 32-lane RMSNorm does not depend on how the row is split into chunks of full blocks. Each of the two LayerNorm accumulations can also be split. | Proved for the scalar and streaming models | Full blocks only, at most 2²⁴ elements for RMSNorm. Its root and division round separately. No theorem covers a split of the whole LayerNorm row. | [RMSNorm](rmsnorm.md), [LayerNorm](layernorm.md), [RMSNorm proof](../AsIf/Optimizations/RMSArithmetic.lean), [LayerNorm proof](../AsIf/Optimizations/LayerNorm.lean). `make proof llm-rmsnorm llm-layernorm` | 2026-12-21: statements |
| CLM-016b | The original Vulkan RMSNorm returns the same row. | Corrected | It failed on sparse rows on a physical GPU and was repaired. The software renderer matched even the original. | [Study](inference-audit.md). `make gpu-rmsnorm` on hardware | 2026-12-21: command |
| CLM-016c | One-pass variance `E[x²] − E[x]²` can lose the whole result. | Sampled counterexample | It returns 0 on `[4096, 4097]`. | [Study](layernorm.md). `make llm-layernorm` | 2026-12-21: witness recomputed |

## Integer dots and byte lookups

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-017a | Integer Q4×Q8, MXFP4 and FP8 E4M3 block dots fit their accumulators, so splitting a block does not change them. | Proved | Integer identities. Only the Q4×Q8 kernels are decoded from bytes. | [Study](quantdot.md), [low precision](frontiers.md), [proof](../AsIf/Optimizations/FP8MXFP4.lean). `make llm-quantdot llm-frontiers` | 2026-12-21: MXFP4 and FP8 check rerun; Q4 carried |
| CLM-017b | Writing the Q4 recurrence with separate JAX primitives keeps each rounding. | Withdrawn | XLA contracted a multiply and an add. | [Study](inference-audit.md), [JAX words](jax-audit.md). [`tests/inference/check-jax.sh`](running.md#inference-words) | 2026-12-22: replayed |
| CLM-047a | The ordered Q4×Q8 update may use one FMA when every weight scale fits BF16 below 2 and the activation scale is a power of two up to 2¹¹². | Proved | Lean covers the recurrence, not packing, threads or generated code. | [Study](q4-columns.md), [proof](../AsIf/Optimizations/QuantScale.lean). `make q4-columns q4-limits` | 2026-12-21: replayed |
| CLM-047b | Guarded columns cut one-core prefill time by 1.339–1.343×. | Measured | The baseline is the project's own packed kernel. Decode gains 1.005–1.017 and 50 of 180 blocks lose. No comparison with llama.cpp's repacked kernels is archived. | [Study](q4-columns.md), [records](../benchmarks/evidence/columns-main.tar.gz) | 2026-12-21: raw timings |
| CLM-082 | Equal Q8_0 bytes imply equal expert dots across the two CPU libraries. | Withdrawn | Three products suffice to separate the orders (`00000000` against `3a800000`). Two products never do in the decoded trees. | [Study](inkling-dot.md). `make inkling-portable` | 2026-12-21: rerun with exact integers |
| CLM-083 | The activation alone can decide whether splitting an FMA is safe for all weights and accumulators. | Proved for the finite group model | The guarded kernel lost the exploratory timing. | [Study](inkling-dot.md), [proof](../AsIf/Optimizations/NVGuard.lean). `make nvfp4-portable` | 2026-12-21: replayed |
| CLM-084 | A uniform factor of 128 can be applied after the rounded dot instead of before it. | Proved | At most 64 horizontal levels. The largest safe shifts are 115 with gradual underflow and 92 when results must be normal or zero. | [Study](inkling-dot.md), [proof](../AsIf/X86/PinDelayed.lean). `make grid-scale` | 2026-12-21: replayed |
| CLM-085 | Both unused merge inputs of `VPINSRW` can change with no effect on the result. | Proved for the modeled bits | Exception flags can change on a finite seed. | [Study](inkling-dot.md). `make pin-decoded pin-status` | 2026-12-21: replayed |
| CLM-086 | Raw and packed NVFP4 dots keep one library's rounding order and run faster. | Measured | Packed and reused: 3.620–3.675× over ggml code without VNNI, a weak baseline. Packing on every call loses (0.711–0.819). Raw and grouped: 2.401–2.416× reused, 1.195–1.200× streamed. The grouping change loses with Clang. | [Study](inkling-dot.md), [packed](../benchmarks/evidence/nvq.tar.gz), [raw](../benchmarks/evidence/nvqs.tar.gz). `make nvfp4-portable` | 2026-12-21: raw timings |
| CLM-087 | One unmasked byte permute can replace a masked shuffle exactly when all positions agree on 32 probes. | Proved | Defined byte vectors only. Using `VPERMB` without the mask is known practice. The criterion is ours and is elementary. | [Study](byte-lookup.md), [proof](../AsIf/X86/ByteLookup.lean). `make byte-lookup-llvm` | 2026-12-21: statement, literature, fuzzed pass |
| CLM-088 | The synthesized permute beats stock Clang on a reused packed row. | Measured | The archive gives 1.038–1.052×, recorded while both arms were still speeding up. About 1.02–1.04 is defensible. It equals handwritten intrinsics (0.998–1.001) and gives 1.004–1.007 when streamed. | [Study](byte-lookup.md), [records](../benchmarks/evidence/nvb.tar.gz) | 2026-12-21: raw timings |
| CLM-089 | Two prefetch hints speed up the streamed raw projection. | Open | All three sessions were excluded. The proved address bounds say nothing about caches. | [Study](byte-lookup.md) | Carried |

## Machine-code models

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-024a | The decoded x86-64, NEON and RVV leaves compute the same lane functions. | Proved for finite inputs and results | Leaf kernels only. The NEON and RVV sides usually share one scalar definition, so that equality is immediate. NaN bits differ between the real ISAs. | [Study](multi-arch.md), [limits](cross-audit.md). `make multiarch-text riscv-rvv-text` | 2026-12-21: statements |
| CLM-024b | All 41 RVV and NEON leaf entry points match scalar C when executed. | Sampled under QEMU | RV64 at VLEN 128, 256 and 512 with two `vl` policies, and AArch64. Every single-instruction mutant the script builds is rejected. This is emulation. No physical RISC-V has run. | `nix develop .#cross --command python3 -B tests/cross/leaves.py` | 2026-12-21: new check |
| CLM-024c | The equivalence extends to arbitrary calls across these ISAs. | Withdrawn | Overflow, NaN propagation and the active vector length all separate them. | [Study](cross-audit.md). [Cross-CPU probes](running.md#cross-cpu-probes): `native.sh` on both hosts, `run-rvv.sh` | 2026-12-22: replayed |
| CLM-092 | The x86 leaf theorems hold for the hardware. | Corrected | They used to accept any MXCSR. With upward rounding or DAZ, the real 41- and 47-byte leaves returned other words. The machine state now requires nearest rounding with DAZ and FTZ clear. | [State](../AsIf/X86/ISA/State.lean), [model](x86-isa.md). `make x86-isa proof` | 2026-12-21: hardware counterexample, changed statement |
| CLM-093 | The TwoSum and TwoProd leaves return the exact error for all finite inputs. | Withdrawn | Overflow and underflow break them. The limits are known results. | [Addition](addition-errors.md), [products](product-errors.md), [scaled pairs](pair-scaling.md). `make scale-df`; [`native.sh` and `run-rvv.sh`](running.md#cross-cpu-probes) | 2026-12-22: replayed |

## Reproducible inference

These are observations about pinned builds, models and prompts. Most prompts
were chosen near a tie. They do not measure how often a decision changes in
use, or answer quality.

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-012a | Stock llama.cpp picks token 3711 after a 41-token batch and 2049 after the same tokens one at a time. | Sampled | SmolLM2-135M BF16, one CPU build, Zen 5. The two paths sum in different orders. | [Study](matrix.md), [build](llama.md). `make matrix-check` with weights. `make evidence-core evidence-vision` compares only the digests of the prompt and of the one-at-a-time scores | 2026-12-21: readers |
| CLM-012b | Fixed tiles return the one-token results for one to eight workers. Prefill runs 2.78–2.84× as fast as forced rows with one worker and 2.17–2.20× with eight. | Proved for the decoded tiles, sampled in the runtime, measured | An intrinsics control with the same 4×3 shape is only 1.10–1.11× slower. A 6×4 path is 1.27× faster than stock. Against forced rows, single-token decode gains 1.11–1.14× with one worker and loses with four or eight (0.916–0.933). Stock is outside the comparison with several workers. | [Tiles](tiles-results.md), [workers](team.md), [worker results](team-results.md). `make evidence-vision evidence-inference team-check` | 2026-12-21: archived ratios |
| CLM-013 | Asking for one more output row changes the next token on two short prompts, with identical caches. | Sampled, with certificates for 74 score rows | Prompts found by search. Single-coordinate swaps move the decision both ways. | [Study](readout.md). `make evidence-records`; `python3 -B tools/certify_readout.py --rows`; `make readout-certs readout-bindings` with the llama.cpp build and weights | 2026-12-21: commands |
| CLM-014a | Two prefill schedules give the same first token and different second tokens. | Sampled | One prompt on SmolLM2-135M. | [Study](retained.md). `make retained-check` with weights. `make evidence-records` replays only the exchanges of single cache values | 2026-12-21: readers |
| CLM-014b | Checking a draft in a batch and rolling back gives the scores and cache of one-token decoding. | Proved for the abstract model, measured | The proof assumes each position is independent of the batch shape. Three edit prompts ran 1.43–2.40× faster while the model failed all three edits. | [Study](greedy.md), [results](greedy-results.md), [proof](../AsIf/Optimizations/Greedy.lean). `make proof evidence-inference`; `make greedy-check` with weights | 2026-12-21: statement, commands |
| CLM-015a | Rescaling by a power of two gives the same fold as scaling every tile to the final peak. | Proved under `NormalSafe` | Every tile and prefix must stay normal at the final scale. That excludes zeros. | [Study](online-softmax.md), [proof](../AsIf/Optimizations/OnlineSoftmax.lean). `make llm-softmax` | 2026-12-21: statement, counterexample without the hypothesis |
| CLM-015b | That theorem makes tiled attention equal to one global pass. | Withdrawn | Rounding inside a tile already depends on the tiling. | [Study](attention-boundary.md) | 2026-12-21: one witness recomputed |
| CLM-019a | One fixed workload gives the same tokens, scores and caches on a Zen 5 CPU, an RDNA 2 GPU and a T4. | Sampled | SmolLM2-135M Q4_0, one 41-token prompt, 24 tokens, 1,928,472 words. Apple and TPU runs have no tracked log. | [Study](smol-4silicon.md), [T4 record](../tests/colab/evidence/t4-projection.txt), [replay](../VERIFICATION.md). `make inference-vulkan` | 2026-12-22: replayed |
| CLM-019b | The original JAX, Vulkan and CUDA checks established that match. | Corrected | They missed skipped rows, stale output and changed words. The repaired readers reject those cases. | [Study](inference-audit.md), [checks](verification-tiers.md). `make smol-trace-controls smol-cuda-controls gpu-model-controls`; [`tests/inference/history.sh`](running.md#inference-words) | 2026-12-22: replayed |
| CLM-019c | Lean proves the transformer layer end to end. | Withdrawn | Batch independence is a property of `List.map`. The composition theorems assume that each layer already agrees. | [Study](transformer.md), [TransformerCompose](../AsIf/Optimizations/TransformerCompose.lean) | 2026-12-21: statements |
| CLM-019d | The project's Q4_0 runtime is faster than llama.cpp. | Withdrawn | The timing was not archived, and the two use different activation scales. | [Study](smol-4silicon.md) | 2026-12-21: archive search |
| CLM-020a | A one-ULP change in a cumulative probability can change the Top-P set. | Proved on one example | No claim about how often this occurs. | [Study](sampling.md), [proof](../AsIf/Optimizations/Sampling.lean). `make llm-sampling` | 2026-12-21: shipped sampler, planted defects |
| CLM-020b | The Philox list identity certifies sampling under concurrency. | Withdrawn | It filtered a list by a constant. The shared-counter model replaces it. | [Study](sampling.md), [model](../AsIf/Sampling/NucleusPhilox.lean) | Carried |
| CLM-021a | The corrected paged path returns the scores and child cache of a contiguous one. | Sampled on two CPUs | One small model. The Lean pool model is abstract. | [Study](paged-attention.md). `make llm-paged-attn`; `make llm-smol-serve` with weights | 2026-12-21: fork inside a page, planted defect |
| CLM-021b | The original page walk picks the right row for every page size. | Corrected | Clang vectorized it into a wrong result for a two-token case. | [Study](inference-audit.md). `make page-order`; `make page-compiler-repro` exits nonzero while the fault exists | 2026-12-22: replayed |
| CLM-021c | Paging saved the stated memory and time. | Withdrawn | The two loops did different work. The Lean savings lemma is arithmetic on three numbers, and the sharing lemma did not use its sharing hypothesis. | [Study](paged-attention.md), [PagedAttention](../AsIf/Optimizations/PagedAttention.lean) | 2026-12-21: statements |
| CLM-026 | Two Q4_0 prefixes with identical logits can be swapped for all later tokens. | Withdrawn | Changing one rotary key changes a later choice. | [Study](inference-audit.md). `make smol-intervention` | 2026-12-22: replayed |
| CLM-027 | Changing only the prefill attention kernel can change a later Qwen3-8B token. | Sampled | One prompt, BF16, PyTorch on CPU, exact final dots. | [Study](qwen.md). `make qwen-ledger` | 2026-12-22: replayed |
| CLM-028 | Ordinary Qwen3 execution does not depend on batching or prompt splits. | Withdrawn | Counterexamples on three model sizes. | [Study](qwen.md). `make qwen-ledger` | 2026-12-22: replayed |
| CLM-029 | Fixing the projection and attention shapes is enough for any split. | Withdrawn | Feeding two of four prompts in seven-token chunks changes the scores on the L4. The same split passes on the CPU. | [Study](qwen.md) | 2026-12-21: study |
| CLM-030 | Equal decisions mean that two BF16 prefix caches can be exchanged. | Withdrawn | Crossed CPU and L4 continuations differ. | [Study](qwen.md). `make qwen-ledger` | 2026-12-22: replayed |
| CLM-031 | An integer residual bound keeps the exact BF16 dot winner, with ties to the lowest index. | Proved for the algorithm, sampled for the C | The packing contract is a premise. | [Study](exact-head.md), [proof](../AsIf/Optimizations/HeadSelect.lean). `make head-test` | 2026-12-21: replayed |
| CLM-032 | From sequential binary32 partial sums alone, an exact decision may need every weight after the first in each row. | Proved | Positive BF16 inputs, at least two rows and three columns, no preprocessing. | [Study](exact-head.md), [proof](../AsIf/Optimizations/HeadAccess.lean) | 2026-12-21: statement |
| CLM-033 | Two samplers can have equal token frequencies and disagree on every shared draw. | Proved by construction, sampled on two CPUs | A 24-bit uniform grid. | [Study](sampling.md), [proof](../AsIf/Optimizations/SamplingPair.lean). `make smol-coupled`; `lake env leanchecker AsIf.Optimizations.SamplingPair` | 2026-12-22: replayed |
| CLM-034 | For one Qwen3-8B prompt, seeded disagreement over four tokens (35.6%) is far above the distance between the two distributions (6.1%). | Exhaustive over 32-bit seeds, for one prompt | No quality measure. | [Study](sampling-paths.md). `make smol-seeds`; `python3 -BO tests/inference/joint.py tests/inference/evidence/held.json.gz` | 2026-12-22: replayed |
| CLM-035 | Adding one constant to all logits keeps Top-P membership. | Withdrawn | Two proved counterexamples. | [Study](sampling.md), [proof](../AsIf/Optimizations/SamplingShift.lean). `make smol-translation`; `lake env leanchecker AsIf.Optimizations.SamplingShift` | 2026-12-22: replayed |
| CLM-043 | Two summation orders reproduce every T4 Qwen3-8B score at the tested shapes. | Sampled | Agreement does not identify the cuBLAS code. The target checks both orders on synthetic rows. Replaying the captured scores needs the weights. | [Study](projection-order.md), [T4 record](../tests/colab/evidence/t4-projection.txt). `make reduction-order` | 2026-12-21: different queries, planted defect |
| CLM-044 | ⌊(n−1)/2⌋ queries with at most four active inputs are needed, and suffice, to verify a proposed binary reduction tree. | Proved | The lower bound assumes access through the pruned tree and is a corollary of Böcker, Dress and Steel. That every tree attains it, and the binary32 probes, were not found elsewhere. | [Study](projection-order.md), [proof](../AsIf/Optimizations/ReductionProtocol.lean). `make reduction-order` | 2026-12-21: literature |
| CLM-045 | Changing only the query count flips a decision on a synthetic matrix with nonzeros in three columns. | Sampled | One T4 with cuBLAS SGEMM, 151,936 × 4,096. | [Study](projection-order.md), [outputs](../benchmarks/evidence/cubic/). `make evidence-math` | 2026-12-21: study |
| CLM-058 | Asking Inkling 2 Mini for more output rows keeps the final logits. | Withdrawn on Metal, sampled on CPU | One M5 Pro. The changes were small. | [Study](inkling.md) | Carried |
| CLM-059 | Exchanging only the prefill values can change a later greedy token on either backend. | Sampled | One prompt. | [Study](inkling.md) | Carried |
| CLM-060 | The edited cache cell must still act directly at the step where the token changes. | Withdrawn | Earlier writes carry the effect at this boundary. | [Study](inkling.md) | Carried |
| CLM-061 | A tensor observer that copies nothing is harmless. | Withdrawn on Metal, sampled on CPU | The requested graph cut changed the result. | [Study](inkling.md) | Carried |

## Training and scientific kernels

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-022a | Breaking score ties by the lowest index makes Top-K routing independent of scan order. | Proved for any scan order, C code sampled | Entries with the same index must be equal. Without the rule a tie changes the result. | [Study](frontiers.md), [proof](../AsIf/Optimizations/MoETopK.lean). `make llm-frontiers` | 2026-12-21: new theorem, rerun on Zen 5 |
| CLM-022b | A fixed-point gradient sum does not depend on worker order. A binary32 sum does, on 619 of 1,024 synthetic entries. | Proved for integers, sampled | Gradients must fit the fixed-point range. | [Study](frontiers.md), [proof](../AsIf/Optimizations/DetTraining.lean). `make llm-frontiers` | 2026-12-21: rerun on Zen 5 |
| CLM-023a | The fixed training and solver problems give the same words on Zen 5, M5 Pro and Metal, and match a separate MPFR model of each operation (52,352 words). | Sampled | Small fixed inputs. The Apple runs have no tracked log. Reproducible does not mean accurate. | [Audit](training-audit.md), [kernels](sci-linalg.md). `make scientific-cpu scientific-reference` | 2026-12-21: commands |
| CLM-023b | Lean proves those kernels across three ISAs. | Withdrawn | The statements are mostly list indexing and congruence. The two composition theorems relate RVV and x86 scalar functions only. | [SciLinAlg](../AsIf/Optimizations/SciLinAlg.lean), [SciLinComposition](../AsIf/Optimizations/SciLinComposition.lean) | 2026-12-21: statements |
| CLM-023c | The dense experiment implements FlashAttention-2. | Withdrawn | It stores full square matrices. | [Audit](training-audit.md) | Carried |

## Compiler and test infrastructure

| ID | Claim | Status | Scope and limits | Evidence and replay | Checked |
|---|---|---|---|---|---|
| CLM-090 | The comparison passes return the original Boolean for BF16 values loaded from memory. | Corrected | On AVX512-BF16 targets `as-if` and `as-if-cuts` changed 119 of 65,536 results, the first at `0x0009`. LLVM 23.1.5 lowers a new `freeze bfloat` through a conversion that flushes subnormals. `as-if-divide` failed on one-lane vectors. All three now decline these inputs. The FMA passes decline one-lane loads too, where LLVM alone stays wrong. | [Audit](compiler-audit.md). `make llvm-lowering` | 2026-12-21: found and fixed |
| CLM-091 | Every rewrite can be compiled for any target with AVX-512F. | Corrected | `as-if-up-inverse` and `as-if-odd` made `llc` abort when 512-bit vectors were not legal. They now record the need for 512-bit registers. The cost on such CPUs is unmeasured. | [Audit](compiler-audit.md). `make llvm-lowering` | 2026-12-21: found and fixed |
| CLM-094 | The arithmetic of the rewrites is right at the IR level. | Sampled | Fuzzing found no wrong result apart from CLM-090. Its log is not tracked. Poison and undef are checked only for the folds in CLM-097. | [Audit](compiler-audit.md). `make math-contracts llvm-lowering` | 2026-12-21: new fuzzing |
| CLM-097 | `as-if` and `as-if-cuts` refine the source when inputs may be undef or poison, and so do the folds of `x/y` against 1 and ½. | Proved by Alive2 with z3 or Bitwuzla, in binary16, BF16, binary32 and binary64 | The listed constants only. BF16 roots and chains need `noundef` inputs. The pass declines `x/y >= 1` in binary64. Three of four quotient predicates at 0.3 are unknown in binary32. For the fused quotient and root passes and `as-if-divide-difference`, only poison is proved and undef rests on an informal argument. The BF16 FMA passes create no poison, and their values are unknown here. Alive2 cannot model `as-if-up-inverse`. | [Study](refinement.md). `make evidence-records` | 2026-12-22: new queries, second solver |
| CLM-095 | A test that exits with zero covered its inputs. | Corrected | Failed or skipped worker threads once reported complete sweeps. Drivers now check that each worker finished. | [Counterexamples](review.md). `make oracle-thread-errors` | 2026-12-21: drivers run again |
| CLM-096 | The main checks fail when a known defect is planted. | Sampled | A fixed list that covers kernels, proofs, passes, guards and evidence. Other defects may pass. | [Script](../tests/mutations.py). `python3 -B tests/mutations.py` | 2026-12-21: new check |

## Negative results

These are kept because they limit the positive ones.

- A 13.5× faster suppression operator leaves the detector unchanged (CLM-006c).
- The exact rule for `x/y > 0.3f` is slower than dividing (CLM-005c).
- One FMA does not beat two in the best handwritten BF16 kernel (CLM-008d).
- Fast speculative decoding accompanied failed edits (CLM-014b).
- Fixed tiles slow down single-token decoding with four or eight workers
  (CLM-012b).
- The unscaled inverse root is slower than the reduced one on AVX-512 (CLM-056).
- The staged pass has no gain on streams and loses on short or subnormal
  inputs (CLM-039).
- Guarded parallel sums lose when rows fail the guard (CLM-065, CLM-068).
- Packing a matrix for one use costs more than it saves (CLM-086).

## Prior art

"Not found" means only that a limited search did not find it.

| Topic | Known before | What this project adds |
|---|---|---|
| BF16 FMA (CLM-007, 008) | Round-to-odd: [Boldo and Melquiond](https://doi.org/10.1109/TC.2007.70819). The 261-bit figure and a correction from one binary32 FMA: [LLVM #131531](https://github.com/llvm/llvm-project/issues/131531). A halfway test in [musl `fmaf`](https://git.musl-libc.org/cgit/musl/tree/src/math/fmaf.c). | The integer-only exponent and sign rule, its proof, sharpness of 261, and the error count |
| Subnormal lift (CLM-002) | The flush and packed fallbacks are discussed in [LLVM #221052](https://github.com/llvm/llvm-project/pull/221052) and [BFloat16s.jl #125](https://github.com/JuliaMath/BFloat16s.jl/issues/125). | The exact mismatch set and proofs about the machine code |
| Comparison rewrites (CLM-004, 005) | Tuckerman's test and Markstein's proofs. GCC folds under unsafe-math flags. Preimages: Michel, and [Bagnara et al.](https://arxiv.org/abs/1903.06119) | Exact rules on all words without a fast-math flag, and tested passes |
| Norms and cube roots (CLM-009, 010) | Sterbenz, Dekker, Knuth, Borges, [CORE-MATH](https://core-math.gitlabpages.inria.fr/) | The guarded comparison and its proof |
| Reciprocal (CLM-036, 041) | Markstein; [Harrison](https://www.cl.cam.ac.uk/~jrh13/slides/sri-13jan00/slides.pdf); [Kahan's notes](https://people.eecs.berkeley.edu/~wkahan/CS279/recip.pdf) | The upward schedules and sharp seed bounds. Priority unresolved |
| Direct inverse root (CLM-048, 054) | [Iordache and Matula](https://search.isc.ac/inventory/49/2780281.htm) on the precision needed; a [sibling formula](https://gist.github.com/Marc-B-Reynolds/9fb24a7a4ee915e6e973bf9f4d08c404) by Marc Reynolds; CORE-MATH's arrangement | Proofs under nearest rounding. Priority unresolved |
| Elementary functions (CLM-025) | CORE-MATH, CRLibm, RLIBM, MetaLibm; Payne and Hanek; Karp and Markstein | Versions without binary64 and their ledgers |
| Ordered sums (CLM-064 to 070) | [Rump's Lemmas 1 and 2](https://www.tuhh.de/ti3/paper/rump/Ru14c.pdf); Ziv's rounding test; [Kapre and DeHon](https://nachiket.github.io/publications/fp-accum_arith-2007.pdf) on parallel sums with the serial answer; [CertiSum](https://arxiv.org/abs/2611.21584) on certified native sums. ReproBLAS and ExBLAS target another result | The bound across binades and the test for a narrowed serial result |
| Tree checks (CLM-044) | [Böcker](https://bio.informatik.uni-jena.de/wp-content/uploads/2025/07/Boecker_UnrootedSupertrees_CompBiolBookSeries_2004.pdf), with Dress and Steel, for the lower bound | A matching set of binary32 probes. Priority unresolved |
| Byte lookup (CLM-087) | Unmasked `VPERMB` in a [Stack Overflow answer](https://stackoverflow.com/a/53823757) | The 32-probe criterion, which is elementary |
| Compensated and sliced products (CLM-023) | Ogita, Rump and Oishi; Ozaki et al. | Fixed-order test problems |
| Attention, paging, sampling (CLM-015, 020, 021) | FlashAttention (Dao et al.); PagedAttention (Kwon et al.); Philox (Salmon et al.) | Counterexamples and conditional theorems |
| Batch-dependent output (CLM-012 to 014, 027 to 030) | Reported by the llama.cpp community and by Thinking Machines | Isolated causes on pinned builds |
| Verified machine code (CLM-002, 024) | CompCert, CakeML, Sail, Jasmin, Vale | Numerical leaf kernels in Lean |

Not confirmed: the Borges, Jeannerod and Muller statement about
`12196067 × 2⁻²²`; the wording of Theorem 3 in Steel (1992); the full text of
[Graillat and Muller](https://doi.org/10.1007/s00211-025-01487-2) on FMA
emulation.

## What the claims depend on

| Dependency | Claims | How to test it |
|---|---|---|
| Hand-written instruction models | CLM-002, 003, 009, 024, 048, 054 | `make x86-isa` replays recorded Zen 5 output. `tests/cross/leaves.py` executes the Arm and RISC-V leaves. |
| The project's interval oracle | CLM-025a | Compare against another library, as in CLM-025b. |
| LLVM's x86 lowering | CLM-004, 005, 007, 008, 039 | `make llvm-lowering` |
| One CPU | Every measured row except CLM-042 and CLM-052a | Repeat the [benchmark protocol](../benchmarks/README.md) on another machine. |
| Private or missing logs | Apple M5 Pro and TPU results | Rerun the drivers in [Apple](apple-silicon.md) and [accelerator](accelerators.md) notes. |
| External weights and builds | CLM-006, 012 to 014, 019 to 021, 026 to 030, 034, 043, 058 to 061 | The archives replay offline with `make evidence`. Live runs need the files named in each study. |
