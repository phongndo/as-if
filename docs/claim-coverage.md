# Which code does the evidence cover?

Use the [claim register](claim-register.md) for the actual statement, conditions,
counterexamples and replay commands. Find its number here to see where the
evidence stops. A row groups claims with the same review question. The last
column is a challenge for the reviewer, never a report that a check passed.

**No timing in this index carries a verified link from the theorem to the path
executed during measurement.** A speedup and a proof in the same row can concern
different code. For example, the RMSNorm guard has a proof about sums. Timing the
optimizing pass also exercises code generation, memory accesses and fallback
decisions. The [comparison with eight rows in parallel](ordered-llvm.md) includes
cases where redoing the work loses.

## Reading the columns

- **Proof** names the object covered. Model includes arithmetic and algorithms.
  Translation uses Lean definitions generated from C and trusts the translation.
  Bytes means a decoded image or leaf under its machine model. IR covers an
  intermediate representation. Certificate means a separate finite check.
- **Execution** records the extent cited for the claim. Exhaustive means the
  specified finite domain, with the reference and exceptions in the register.
  Sample covers selected cases. Mixed means exhaustive for one subset and
  sampled for another. Census counts equivalent cases together. Emulation
  has no physical device guarantee. Timing by itself gives no correctness coverage.
- **Timing** identifies a performance comparison. Measured includes losses.
  Trial covers exploratory work. Excluded means no accepted timing.
- **None** means no support of that kind credited here. History points to a
  correction, withdrawal or counterexample. It gives no clearance to reuse the
  original statement. A claim can be useful with a missing layer.

## Review by claim

Numbers omit the common `CLM-` prefix. Read each number with its own limits
in the register. The [review procedure](../VERIFICATION.md#reviewing-a-finding)
explains what to do when a result changes.

| Claims | Proof | Execution | Timing | What to challenge |
| --- | --- | --- | --- | --- |
| 001 | Model | Exhaustive | None | Does C rounding put every input on the grid used in the proof? |
| 002a, 002b | Model | Exhaustive | None | Distinguish lifted inputs from the unlifted hardware sweep. Check both signs near the flush threshold. |
| 002c | Bytes | None | None | Change the tie constant and the row tail separately. Check the return and write bounds. |
| 002d | Bytes | Sample | None | Change the mapped routine or the selected address in the [dispatch replay](bf16.md#which-routine-was-timed). The original timer has no call trace. |
| 003 | Bytes | Exhaustive | None | Can a different driver select different instructions after capture? |
| 007a, 008c | Model | None | None | Challenge each rounding step at an exact midpoint. Separate the known precision bound from its sharpness. |
| 007b | History | None | None | Try software floating point and a target without legal vector widths. |
| 008a, 008b | Model | Census | None | Recount finite triples independently. Check exceptional inputs against the theorem separately. |
| 008d | None | None | Measured | Compare with the best handwritten two-FMA loop and change row length. |
| 004a, 004b, 005a, 010a, 011a | Model | None | None | Move the comparison by one representable value. Check signed zeros, infinities and unordered comparisons. |
| 004c | Model | Sample | Measured | Check the silence decisions and the time of the whole audio workload. |
| 005b, 005c | None | None | Measured | Change the constant and row length. Compare with vector division and retain slowdowns. |
| 005d | None | None | Trial | Repeat on a second host with the original vector width. |
| 006a | Model | None | None | Reverse tied boxes and verify every retained index. |
| 006b, 006c | None | Sample | Measured | Compare the operator and the whole detector on the same inputs. |
| 009a | Bytes | None | None | Exercise the exact fallback and the wrapper at both halfway parities. |
| 009c | History | None | Measured | Alternate link orders and use a vector baseline before generalizing. |
| 009b, 011b, 011c, 018c | History | None | None | Replay the counterexample or identify the missing theorem before reusing the rule. |
| 018a, 018b | None | Exhaustive | None | Compare rounding once with rounding at each step over the same domain. |
| 036, 049, 051 | Model | None | None | Inject estimates just outside each endpoint of the permitted error. |
| 037 | Certificate | Exhaustive | None | Mix a lane outside the fast range into an otherwise accepted vector. |
| 038 | None | None | Measured | Compare cache-resident and streaming inputs with the native operation. |
| 039, 042 | None | Exhaustive | Measured | Check the pass or device build that produced the numbers and the cost of rejected inputs. |
| 040, 057 | Model | Exhaustive | Measured | Mix normal and subnormal values and reverse link order. |
| 041 | Certificate | None | None | Recompute the seed bound with an independent counter. |
| 048, 054 | Bytes | None | None | Check the rounding and flush settings required by 092. |
| 050, 052b, 056, 092 | History | None | None | Reproduce the rejected shortcut, bad listing or changed floating-point state. |
| 052a | None | None | Measured | Change the particle count and report losses across blocks. |
| 053, 055 | Model | Exhaustive | None | Check the actual seed instruction. Keep the AVX2 proof separate from AVX-512 tests. |
| 025a | Translation | Exhaustive | None | Compare each translated function and its exceptional branches with the source and independent oracle. |
| 025b, 025f | None | Exhaustive | None | Verify which functions use CORE-MATH and which use MPFR. |
| 025c, 025d | None | Exhaustive | None | Repeat on different vector lengths and devices. Agreement with the scalar code can preserve a shared bug. |
| 025g, 025h, 025i, 025j, 025k, 025l, 025m, 025n, 025o, 025p, 025q, 025r, 025s, 025t, 025u, 025v | Translation | None | None | Compare special cases and hard rounding boundaries with a separately derived reference. |
| 025e, 010c | History | None | None | Recover the original missing reduction or NaN case and check the revised scope. |
| 110a, 110b, 110c, 110d, 110e, 110f, 110g, 110h, 110i, 110k, 110l, 110m, 110n, 110o, 110p | Translation | None | None | Audit translation and slow paths. Multi-argument binary32 functions also have large domains. |
| 110j | Translation | None | None | Plant each kind of undefined operation and review whether the generator lists all such operations. |
| 010b, 077, 078, 079 | None | Exhaustive | None | Vary compiler, dispatch and contraction settings while keeping the input words fixed. |
| 080 | Certificate | None | None | Challenge the restricted polynomial family before claiming a lower bound. |
| 081, 101 | None | Exhaustive | Measured | Match the accuracy contract, lane count and library version of the baseline. |
| 063, 071, 073, 075, 062, 016b, 016c | History | None | None | Preserve failing order, precision and device state in the reproducer. |
| 064, 066, 067, 069, 076, 016a | Model | None | None | Test a bound just beyond its hypothesis and an incomplete block. |
| 065, 068 | None | None | Measured | Identify the executed vector path and measure a workload where every guard rejects. |
| 070 | Model | Sample | None | Force both guard outcomes and compare the narrowed word. |
| 072, 074 | None | Sample | None | Change evaluation precision, target and summation order independently. |
| 017a, 047a, 083, 084 | Model | None | None | Exceed the accumulator or scale bound by one and inspect the rounding order. |
| 017b, 082 | History | None | None | Keep the scale and packed bytes fixed while changing the reduction. |
| 085, 087 | Model | None | None | Vary unused operands, disabled lanes and exception flags separately. |
| 047b, 086, 088 | None | None | Measured | Include packing cost, repacked competitors and a second session for small gains. |
| 089 | None | None | Excluded | Check the exclusion rule before opening a new timing session. |
| 024a | Bytes | None | None | Challenge finite-input restrictions, memory bounds and calling convention separately. |
| 024b | None | Emulation | None | Repeat with physical hardware before making a hardware claim. |
| 024c, 093 | History | None | None | Check the caller and intermediate errors outside the leaf contract. |
| 012a, 014a, 019a, 021a, 027, 043, 045, 059 | None | Sample | None | Change only batch shape, cache position or reduction order. Compare logits before choosing tokens. |
| 012b | Bytes | Sample | Measured | Verify that the runtime dispatches the decoded tile for the measured shape and worker count. |
| 013 | Certificate | Sample | None | Swap a single coordinate and repeat on unseen prompts. |
| 014b | Model | Sample | Measured | Break the batch-independence hypothesis and check the rolled-back cache. |
| 015a, 020a, 032, 044 | Model | None | None | Check the exact precondition or witness without inferring a frequency. |
| 015b, 019b, 019c, 019d, 020b, 021b, 021c, 026, 028, 029, 030, 035 | History | None | None | Reproduce the failure with the same cache state, runtime and sampling rule. |
| 031, 033 | Model | Sample | None | Change the residual bound or the coupling while holding marginal frequencies fixed. |
| 034 | None | Exhaustive | None | Count the seed space independently and keep the prompt fixed. |
| 058, 060, 061 | History | None | None | Test whether adding the observer changes the execution being observed. |
| 022a, 022b | Model | Sample | None | Force a tie or approach the accumulator limit under a different worker order. |
| 023a | None | Sample | None | Repeat the complete solver or training step on a new input. |
| 023b, 023c | History | None | None | Check the actual algorithm and allocations before naming the implementation. |
| 090, 091, 095 | History | None | None | Require failure on a missing input, illegal lowering or empty test run. |
| 094, 096 | None | Sample | None | Compare generated IR to an independent reference and plant a defect that still builds. |
| 097 | IR | None | None | Exercise poison and undef separately and check which constants the solver covered. |
| 098, 099, 100, 102, 103 | Model | Sample | Measured | Verify pass selection in the real application and compare with the strongest vectorized baseline. |
| 104, 105 | Model | Sample | Measured | Test empty arrays, shared storage, alternate types and small losing workloads. |
| 106, 109 | Model | Sample | Measured | Change sort stability, key width and null placement on the target GPU. |
| 107, 108 | Model | Sample | Measured | Vary missing values, block edges and contraction settings. Keep slow tables in the results. |
| 111 | None | Sample | Measured | Change error handling, locale and duplicate dates as well as valid strings. |
| 112, 113 | Model | Sample | Measured | Change ties, group boundaries, index limits and score distributions. |
| 114 | None | Sample | Measured | Compare every logit with serial execution on new batch shapes and model formats. |
| 115 | Model | Sample | Measured | Compare installed SciPy with the patched binary under different strides and boundary modes. |
| 116 | None | Sample | Measured | Try overlapping outputs and inspect the fallback and signed-zero behavior. |
| 117 | Model | Sample | Measured | Check generator state, fork behavior, denormal modes and error propagation. Keep the known faults visible. |
| 117b | Model | Sample | Measured | Compare the release wheel and unmodified source compiled the same way. Check state, exception flags, subnormals, rejected ranges and behavior after fork. |
| 118 | Model | Sample | Measured | Compare whole files, include plain stock in a follow-up and challenge session order and exclusions. |
| 119 | None | Sample | Measured | Vary strides, mask aliasing, dimension count and structure. Compare the same operation with OpenCV and both SciPy builds. |
| 121 | None | Sample | Measured | Exercise widths, unfamiliar locales, time zone transitions and the cutoff at the end of 2037. Compare with formatting one value per distinct day. |
| 122 | Model | Sample | Measured | Test overlapping views, extreme strides, NaN selection and integer conversion. Compare with and without the prefilter and keep build losses visible. |
| 123 | Model | Sample | Measured | Challenge strict ties, range checks and direct calls with NaNs. Check both link orders, the Q3_K bypass and both matrix choices against stock. |
| 120a | None | Mixed | None | Match PTX, driver, device and launch. Keep samples separate from full input sweeps. |
| 120b | Bytes | Sample | None | Check both decoders and challenge allocation, stack, rounding and library assumptions. |
| 120c, 120d | IR | None | None | Check the TPU flags and PTX termination assumptions. Neither theorem covers device machine code. |
| 120e | None | Exhaustive | None | Check image digests and the separate sincos comparison. NaN payloads and flags remain open. |
| 120f, 120i | Bytes | Sample | None | Match the patched loops, boundary conditions and the scalar reference. Check the wrapper separately. |
| 120g | Bytes | Sample | None | Vary scale and row length. A sweep of one block leaves longer rows open. |
| 120h | None | Mixed | None | Count unexecuted slow paths separately. Recheck the shared reference independently. |
| 120j | Bytes | Exhaustive | None | Compare the header, theorem set and linked images with 120e. Corrupt a byte in the actual proof input. |
| 120k | Bytes | Sample | None | Change a scale, a tile boundary and the number of tokens. Check the caller separately. |
| 120l | Bytes | Sample | None | Compare missing values and final counts with the caller. The samples cover x86 only. |
| 120m | Bytes | Sample | None | Trace the selected branch. The portable row proof leaves AVX2 and AVX-512 execution open. |

## Pages outside the register

These pages have a narrower purpose or still need a verdict. Listing a page
here confers no independent clearance. Add a register row before promoting an
exploratory observation to an established result.

| Pages | Why they are separate |
| --- | --- |
| [Research questions](research.md) | Synthesis of CLM-063 through CLM-068, CLM-115 and CLM-120. Check each original study before citing it. |
| [Ordered reduction](upstream/ordered-reduction.md), [filtering lines](upstream/ndimage-lines.md), [IQ3 files](upstream/gguf-iq.md) | Draft discussions for CLM-066, CLM-068, CLM-115, CLM-118 and CLM-120i. No upstream acceptance or release is implied. |
| [Activation gates](actgate.md) | Conditional arithmetic and counterexamples. No archived timing. |
| [Exp2](exp2-rounding.md), [normal CDF](gaussian-rounding.md), [tails](math-tails.md), [small sine](tiny-sinpi.md) | Boundary cases and supporting arguments. Check the stated domain and reference for each witness. |
| [Greedy decoding](greedy-data.md), [multicore](team-data.md) | Measurement appendices. The reports define the baselines. |
| [LightGBM](lightgbm-predict.md) | Rejected. The model misses a counter overflow in the timed implementation. Keep the failing sizes. |
| [Stable argsort](stable-argsort.md) | Exploratory. Model proofs leave dispatch, storage and finite counters open. |
| [SciPy boolean distances](boolean-distances.md) | Rejected after two failed confirmation runs on small tables. The counting proofs cover the formulas. The C++ comparison used samples. |
| [BF16 freeze](upstream/llvm-bf16-freeze.md), [negated FMA](upstream/llvm-aarch64-fnmadd.md), [PTX parameters](upstream/llvm-nvptx-selp-param.md) | Compiler reproducers. Repeat with the named flags and check prior reports before claiming novelty. |
| [Proof editing](lean-beam.md), [optimization portfolio](optimization-portfolio.md) | Workflow and synthesis. Follow the underlying claims for evidence. |
