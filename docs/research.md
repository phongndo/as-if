# How to review an optimization from its contract to a measurement

The [method](methodology.md) asks what a caller can distinguish and how
much information determines that answer. This page looks for the places
where a correct mathematical result can stop applying to a program.

A reviewer can reproduce the main comparisons without training a model,
downloading weights or trusting a timing printed in a table. Start in the
[pinned environment](running.md) at the revision under review. Save the commit
ID and the output of each command. The [register](claim-register.md) gives
the formal scope of each result. The [coverage index](claim-coverage.md)
distinguishes the code in a theorem from the code in a measurement.

| Research question | Evidence to inspect first | Main open objection |
|---|---|---|
| [Is the information bound sharp?](#check-both-directions-of-an-information-bound) | An explicit encoding and a family of collisions | Changing when the message is sent changes the bound |
| [Can the proof predict a minimum test suite?](#verify-a-table-through-its-products) | A change that passes each test except one, then a lower bound against all strategies | Testing different code or only the final output changes the question |
| [Can one read stand for several?](#try-to-split-one-operand) | The same IR checked for poison and translated to a Boolean function | A masked answer can hide a wrong bit |
| [How costly is lost information?](#count-mistakes-after-discarding-the-input) | Three norm inputs with the same wider sum and root | A search that skips an input may still match every emitted result |
| [What does a device result reveal?](#change-the-public-information) | Raw NaN words from independent sweeps on two GPUs | Agreement after normalizing NaNs could hide a collision |
| [What can a test report hide?](#recover-a-test-suite-from-its-answers) | A policy pair that only a per-entry verdict can distinguish | A test that never ran can look like a pass |
| [Can a length check certify itself?](#try-to-fool-a-length-check) | A wrong return that passes every mask test | Assuming a legal responder can exclude the error we meant to detect |
| [Does the proof cover real inputs?](#try-to-change-the-winner) | Two normalized probability words and the logit gap between their inputs | The row can be selected or synthetically rescaled |
| [Can a proof reach the linked library?](#from-linked-instructions-to-correct-rounding) | A call from entry to return on each CPU model | The instruction models and external calls are trusted |
| [Can parallel addition preserve an ordered result?](#recovering-a-serial-result-after-parallel-addition) | A three-term counterexample and a bound in representable steps | Rejected rows can erase the entire gain |
| [Can a proof explain a real library optimization?](#filtering-adjacent-lines-in-scipy) | The original patch and a linked uniform filter | Which helper ran, and what else did the caller do? |

## Check both directions of an information bound

Start with the [BF16 problem](bfone-message.md). Run these checks in the
pinned environment. The first calculation needs no compiler plugin or
model weights. The separate C census uses the reference x86 host.

```sh
make observations
python3 -BO tools/claims.py --show 124b
make bfone-recount
```

**Try to remove a bit.** With both factors fixed, substitute the smallest
positive subnormal for a zero addend. The two wide results agree. Their
correctly rounded BF16 results disagree. Read the
[proof of the collision](../AsIf/Optimizations/BFOne/Observation.lean),
then check exactly what information the [encoder](../AsIf/Optimizations/BFOne/Message.lean)
is allowed to see. The one-bit rule uses the result. The 55-symbol rule
must commit before it sees either factor.

**Challenge the minimum.** Inspect one pair of same-sign nonzero
addends from the [clique](../AsIf/Optimizations/BFOne/Clique.lean). Compute
both exact sums with the [integer oracle](../tests/llvm/bfone_message.py).
They must give the same wide word and distinct target words. Repeat with
opposite signs. A single pair with different wide words invalidates this
particular lower-bound witness. The [block proof](../AsIf/Semantics/Block.lean)
also requires independent lanes.

Now change the cost unit. A [mean predicate](observed-mean.md) has a
minimum count of static comparisons. A [decoder](index-search.md) has
an adaptive cost measured against the cheapest certificate for the
realized scores. The executable checks expose the first ambiguous rank
and complete probe paths, so the reviewer can test the claimed reason
for a decision as well as the final bit. None of these counts measures
elapsed time.

## Verify a table through its products

Run the [range-reduction probes](reduction-windows.md#try-the-probes)
on the original table. Pick one of the four trigonometric probes and
omit it. There is a table that passes the three remaining probes and
fails just that row. This proves the row is indispensable to that suite.
It leaves open the possibility of three **different** questions.

To close the gap, inspect [the alternative tables](../real/AsIfReal/TrigProbes.lean)
in `necessary`. Two distinct inputs in the last window must be queried
to exclude the two nearest failures. A top-bit change demands the first
window. A fourth change passes *every* question at those two exponents.
Apply the argument on the accepting path of an adaptive test. The
[same reasoning](../AsIf/Semantics/Verification.lean) covers fixed
certificates and adaptive verification.

The top-bit change also touches the leading zero word. Try fixing it.
The [restricted-table proof](reduction-windows.md#what-if-the-leading-zeros-are-known)
constructs alternatives entirely inside the remaining bits. It still
needs a fourth probe, even if the first three are chosen adaptively.

Now inspect the [C boundary](reduction-windows.md#from-typed-c-to-an-experiment).
Removing the conditional shift leaves the modeled answers unchanged
and breaks a source precondition. Even testing every possible operand
for equality in that model cannot discharge this obligation.

## Try to split one operand

Take `+0 / (y − +0) > ½` with an ordered comparison. Which choice of
`y` could make it true? A nonzero denominator gives a signed zero. With
zero or NaN the comparison fails. Now give one read of `y` the value
−1 and the other +1 in [the transformed program](refinement.md#when-a-second-freeze-changes-the-result).

```sh
python3 -BO tools/claims.py --show 145c
make frozen-proof
```

Inspect `bad_difference` in `build/CheckFrozen.lean`. Its first conjunct
evaluates the changed expression to true. Its second excludes that answer
for every legal source choice. The [masked query](../tests/llvm/evidence/frozen.json)
still passes because a defined wrong bit becomes zero under the mask.

Compare `bad_residual`. Taking a sign from +∞ and a magnitude from −1
produces +1. Why is this a counterexample only if the caller restricts
the denominator? Read the [closure condition](../AsIf/Semantics/Frozen.lean)
before deciding. Then try to replace the second source read with the
first in the difference theorem. Its defined-word proof still works.
The [audit](../tests/llvm/AuditFrozen.lean) must reject the altered claim.

## Count mistakes after discarding the input

Read [the three pairs](norm-cells.md#three-inputs-with-the-same-intermediates)
and predict what any function of the two wider words can return.
The first and last pairs need different answers. The middle one
is a genuine tie, so blindly changing every midpoint fails too.

```sh
python3 -BO tests/observations/counterexamples.py
make norm-cells
python3 -BO tests/oracle/norm_record.py --recount
```

First ask which arguments can make the rounded root land on a cut.
Follow [the integer reduction](../real/AsIfReal/HypotCensus.lean)
in both directions. A row counts many arguments. Check the lower
scale, the odd leg of a true tie and the argument for eight distinct
[sign and order choices](../real/AsIfReal/HypotCounting.lean).
The completeness premise in `error_count` is where a reviewer must
switch from reading a proof to checking an enumeration.

Now compare [the two searches](norm-cells.md#two-enumerations).
The first builds rows using an integer product. The second starts
from the cut and checks each proposed numerator. Remove a candidate
known to miss. Even a byte comparison of the hit streams cannot
catch that edit. The [test](../tests/oracle/norm_quick.py) also
checks the second search's coverage diagnostic.

Finally group the inputs by the word the caller gets to keep.
Ask how often even a perfect decision table must err. A group with
two answers forces at least one mistake. The [sharp count](norm-cells.md#the-best-possible-answer-with-less-information)
needs the two multiplicities. Using the cast's own mistakes would
overstate the lower bound. To repeat the full comparison, including
the [independent platform checks](running.md#norm-census), keep the
generated table.

## Change the public information

Read the [three sine inputs](nan-messages.md#cuda) first. They distinguish
three questions. Does one particular message work? Is there any message
of that width? Can both the public and private bits be parities of the
input? The first pair refutes a specific encoder. Check the
[lower bound](../real/AsIfReal/NaNJoint.lean) before drawing either
of the other conclusions.

```sh
make oracle-coverage oracle-port-controls
python3 -BO tests/observations/nan_message.py --rows 1 2 4 8 10 20 40 80
python3 -BO tests/observations/nan_message.py --rows 400001
```

**Change one assumption.** Give the decoder the low byte instead of
the batch byte. A single exception at positive infinity saves one bit
on the T4. On Apple, removing the exception does not address the larger
set of inputs that share the same `logf` device word. Compare the
[Apple bound](../real/AsIfReal/NaNMessage.lean) with the two outputs
of the [parity calculator](../tests/observations/nan_message.py).
The second view mixes the quiet bit with a payload bit. Check it against
signaling inputs before counting the possible labels.

**Try to break the measurements.** In the
[Apple driver](../tests/oracle/apple_direct.m) change all returns
together at a negative ordinary input. Look for a detector independent
of host and device agreement. In the [T4 log](../tests/oracle/evidence/nan-words-t4.txt)
check the input count of a third function. It has a narrower scope than
the first two. The [study](nan-messages.md#what-the-devices-did)
separates the two hardware runs from the conditions of both proofs.
Reading a transcript does not repeat a device run.

**Try a different packet contract.** In the
[five-packet check](nan-packets.md#one-message-two-possible-calls), count
the host answer vectors of each operation separately. Then count pairs
of answer vectors. The model requires one sender for both operations. Each device trial used one fixed operation.
Check that the [M5 Pro](../tests/oracle/evidence/packet-metal.json) and
[T4](../tests/oracle/evidence/nan-words-t4.txt) trials fail on opposite
signs when the decoder loses a canonical tag.

```sh
python3 -BO tests/observations/nan_packet.py --packet 10 2 3 --explain
python3 -BO tests/observations/nan_packet.py --marked 32
```

For the first calculation remove the interval with one forced exception.
The endpoints of the remaining intervals say nothing about its interior.
For the second, trace the [first public field](public-fields.md) from
input to deadline. The allowed encoders change even though the decoder
gets the same number of public bits.

## Recover a test suite from its answers

Start at the [corrected shift](checked-cbrt.md). Move the cast back
across the shift at one half. The word calculations agree. The historical
C shifts the signed value −1 to the left. Only the corrected expression,
which converts it to unsigned first, has a defined shift. This leads to a question about
test design. If we can see a pass or fail for each entry point,
which inputs determine every such answer?

```sh
python3 -BO tests/oracle/shift_record.py
python3 -BO tests/oracle/shift_tests.py
python3 -BO tools/claims.py --show 140d
```

Choose a [minimum vector](shift-guards.md#eight-words-and-a-lower-bound).
For each input take one of the masks in the lower bound. Check every
other possible input against those obligations. A batch satisfying
two would spoil that particular lower bound. This requires
[simultaneous masks](../tests/oracle/shift_joint.py). Individual
function histograms can pair hits that never occur on the same word.

Then change the contract. Charge one word and disclose one verdict
for the whole batch. The [decision proof](../real/AsIfReal/ShiftQuestions.lean)
uses a mask alphabet that the [kernel check](../tests/oracle/shift_questions.py)
compares to the one in the archive. The [joint calculation](../tests/oracle/shift_joint.py)
checks the count, least word and sum of words for each failure pattern. The number of distinct behaviors falls,
yet the number of input words needed to recover them rises.

Try a [policy that needs the eighth word](shift-guards.md#when-to-stop-asking).
When only 101 fails in the pair, waiving 101 alone would change the
joint test. Withdraw the waiver at 96 as well. The joint test stays
false while the singleton at 101 changes from fail to pass. Neither
waiver set contains the other. Then let extra questions enter the
[small searches](guard-access.md). Some optima improve without reaching
the sensitivity lower bound.

Now put a limit on the number of questions and minimize the average.
[Count the hidden bits](guard-mean.md) fixed by each result. Compare a
policy drawn uniformly at random with a hypothetical experiment that
weights each distinct result equally. Those priors can favor different
trees, as the [small examples](../tests/oracle/test_shift_costs.py) show.

Finally run the [early-refusal test](../tests/oracle/shift_cases.py)
on a suitable host. Try dropping a call whose answer is always pass.
A complete-looking result vector must still fail the call counter.
See the [reproduction guide](running.md#shift-policies).

## Try to fool a length check

An RVV guard produces two masks and a count. First [return one after
computing all the masks](multi-arch.md#four-changes-the-old-driver-missed).
The previous checker let the result decide how many lanes to test. Read
the [reconstructed reports](../tests/cross/leaf_record.py) for both drivers
and find the first request for which the new one rejects the count.

Next give the responder a stronger contract. It must always return a legal
length and repeat the same answer for each request. Start with request 17.
After a reply of 16, can you predict the answer to request 30? Under the
two [configured rules](../tests/cross/vl_policy.py) you can. Under the
[per-call constraints](../AsIf/RISCV/VectorLength.lean) both 15 and 16
remain possible. Check which of the [two decision trees](vector-policy.md)
asks for that reply. The cost of testing now depends on which competitors
the contract allows.

## Try to change the winner

The [peak-only softmax test](softmax-index.md) is a way to check every
part of the method on one problem. Pick the maximum logit, its first
position and the length. If the guard accepts, prove that no earlier
index can tie. If it refuses, construct a family of rows, one for each
possible winner up to and including the first peak. Find **one common
denominator** for that family. The denominator of the original input
need not work. For `[-128, +0]` the first weight rounds to zero and
the denominator is one. With that denominator, an earlier weight would
have to equal one to tie the peak, which would make the sum two.
The [integer checker](../tests/observations/softmax_guard.py) tries two
different constructions. The [proof](../AsIf/Optimizations/SoftmaxCertificate.lean)
quantifies over all lengths for a serial sum. Check separately the
[monotonicity of the exponential](../real/AsIfReal/Softmax.lean).

Then change what the implementation sees. Holding a scalar maximum of the
probabilities fixed still permits an index change. Holding the entire row
fixed and changing the order of summation can change the denominator. The
two-candidate reduction needs the denominator of the actual reference
program whenever the candidates disagree and no stronger fact settles it.

Finally run `python3 -BO tests/inference/softmax_records.py`. The
[original rows](readout.md) and the synthetic stress test answer different
questions. The archived maxima make a certificate easy. The rescaled row
deliberately moves competing logits into the ambiguous range. Neither test
times a model or samples its input distribution.

## From linked instructions to correct rounding

A proof about a mathematical function can leave a
compiler and linker between the proved program and its users. We decode the
linked instructions for x86-64 Linux and AArch64 macOS into a common machine
model. A symbolic executor produces conditions that Lean checks, including
conditions on control flow and memory. We apply this method to
[101 binary32 entry points](machine-code.md#binary32-functions), including
the two-output `sincosf`, and [38 functions with larger input spaces](math64-lean.md).
The latter include multivariate binary32 functions. We separate conclusions
about these images from differential tests of the decoders and from exhaustive
runs possible on small domains.

**Follow one call.** Start with [the cube-root contract](../real/AsIfReal/Machine/Cbrt.lean).
Read `CubeRoot`, then `cbrt_x86` and `cbrt_arm64`. Check the input registers,
the assumed rounding mode, what survives a return and what can happen to a NaN.
Compare this leaf with [the general functions](../real/AsIfReal/Machine/Functions.lean)
that can allocate. An allocator failure can lead to an allowed abort. The
[library model](../AsIf/Machine/Library.lean) is an assumption. For the
[binary32 functions](../real/AsIfReal/Machine/Functions32.lean) inspect the
[states satisfying the hypotheses](../real/AsIfReal/Machine/Witness32.lean).
In particular, overlapping `sincosf` outputs can leave only the cosine.

**Reproduce CLM-120b and CLM-120j.** Run the Linux image checks first. The
second command rebuilds and checks proofs, including the separate library
linking machine results to real functions. It can take hours and needs the
pinned Mathlib dependencies.

```sh
make image64-x86 image64-arm64-object
make proof-coverage replay proof-real
```

On Apple silicon run `make image64-arm64` to check the
linked Mac library. An object comparison on Linux leaves the Mac linker open.
Check [decoder tests on x86](x86-micro.md) and [Arm](arm-micro.md) separately.
Only a sample of instructions and operands was exercised. The [exhaustive
comparison](claim-register.md) in CLM-120e also has a different purpose from a
proof about all calls. Exception flags, NaN payloads and different builds
remain outside the result.

**Try to break it.** After the proof build, run
`python3 -B tests/machine/bytes32.py` for the selected binary32 control and
`python3 -B tests/machine/bytes.py --jobs 1` for the selected larger-domain
functions. Keep refusals, resource limits and failed proofs in separate
counts as in [the mutation study](machine-code.md#changed-bytes). The command
does not challenge every binary32 function. A changed byte that the decoder
cannot read tells us less than a decoded change that breaks the proof.

**Closest comparisons.** [Harrison](https://www.cl.cam.ac.uk/~jrh13/papers/tang.html)
verified an exponential algorithm against an error bound. [FloatLib](https://leandojo.org/floatlib.html)
covers numerical specifications and certified implementations in Lean.
[CORE-MATH](https://core-math.gitlabpages.inria.fr/) provides correctly rounded
math functions and reference material. [Verified Garbage](https://verified-garbage.dev/)
provides a precedent for Lean verification across architectures. The question
here is how much of the argument from **specific linked bytes to
rounding a real function** survives changes of architecture. Count results
per function and per image, and publish the assumptions with the counts.

## Recovering a serial result after parallel addition

Parallel reduction can change a result even when a
binary32 square is widened before addition. For nonnegative terms we bound
the distance between two addition trees in representable steps, including
across changes in spacing. A compiler can inspect the endpoints of the
resulting interval after conversion to a narrower format. If the endpoints
agree, the ordered observer is determined. Otherwise the implementation
repeats the ordered computation. We evaluate both outcomes against exact
row tiling, including inputs on which the guard loses.

**A small experiment.** The [three-word witness](ordered-mean.md#why-the-guard-is-needed)
is enough to refute unconditional reordering. This independent calculation
uses round-to-nearest binary32 conversions and binary64 arithmetic. The loop
makes the addition order explicit.

```sh
python3 - <<'PY'
from struct import pack, unpack
def word(x):
    return pack(">f", x)
def single(b):
    return unpack(">f", b)[0]
xs = [single(bytes.fromhex(w)) for w in ("3f800000", "3a5b6186", "323504f4")]
for row in (xs, xs[1:] + xs[:1]):
    total = 0.0
    for x in row:
        total += single(word(x * x))
    print(word(total / len(row)).hex())
PY
```

Expect `3eaaaab3` followed by `3eaaaab2`. The [withdrawn claim and its
replacement](claim-register.md) are CLM-063 and CLM-064. For a nonempty
collection of `n` nonnegative terms the bound is `n − 1` steps. Read
[the capped grid](../AsIf/Optimizations/CappedGrid.lean) and
[the distance theorem](../AsIf/Optimizations/OrderDistance.lean) before
[the compiler guard](../AsIf/Optimizations/OrderedStripes.lean). The guard
excludes NaNs, observable intermediate results, flags and traps.
The [weaker Boolean observation](observed-mean.md) can be forced on
this very triplet even when the mean word cannot. The speed comparison
below still requires the serial mean word.

**Reproduce CLM-066 and CLM-068.** Use the same proof run as above. Then run

```sh
python3 -BO benchmarks/ordered_evidence.py
make ordered-llvm
```

The reader checks the [original](../benchmarks/evidence/ordered.tar.gz) and
[alternate](../benchmarks/evidence/ordered-alt.tar.gz) link orders. The
[comparison](ordered-llvm.md#results-and-controls) is baseline time divided
by candidate time. On the primary capture the plugin achieved 4.705–5.088×
against eight rows accumulated side by side. Against the same guard written
by hand the range was 0.993–1.005×. With 16 ambiguous rows out of 128
the plugin reached 0.861–0.871× against the tiles. With every row ambiguous
it reached 0.173×. These are operator comparisons on one CPU.
The theorem covers the decision. Matching a loop and selecting the measured
code are additional obligations.

**Closest comparisons.** [Kapre and DeHon](https://nachiket.github.io/publications/fp-accum_arith-2007.pdf)
already target sequential semantics. [Rump's bounds](https://www.tuhh.de/ti3/paper/rump/Ru14c.pdf)
give the corresponding single-spacing argument. [CertiSum](https://arxiv.org/abs/2611.21584)
certifies exact accumulation in a quantized workload. Here the observable
is a narrowed, rounded serial result. A reviewer should try to derive the
cross-spacing bound from existing lemmas and evaluate the guard on held-out
rows with a range of rejection rates.

## Filtering adjacent lines in SciPy

Recurrences restrict which additions may run in
parallel inside an image filter. We preserve each line's operation order
while processing independent lines together. We connect an abstract
permutation of the loops to a proof about a compiled uniform-filter helper,
and separately evaluate a patched SciPy build on real image workloads.
Differences on Apple silicon and on short lines identify limits to portability
and profitability.

**Inspect the boundary.** [CLM-115 and CLM-120i](claim-register.md) answer
different questions. The [exchange proof](../AsIf/Optimizations/LineBatch.lean)
models the algorithm. The [helper contract](../AsIf/Machine/Lines/UniformGroups.lean)
covers complete groups of 16 lines in disjoint buffers, allowing different
NaN payloads. For the [40-line witness](../AsIf/Machine/Lines/Witness.lean)
the helper handles 32 lines. A reviewer should look for the other eight
in the caller. Border extension and the copies into and out of the buffers
also depend on that caller.

**Reproduce.** After the proof run, check the archives from [CPU 11](../benchmarks/evidence/ndimage-lines-11.tar.gz)
and [CPU 14](../benchmarks/evidence/ndimage-lines-14.tar.gz) and challenge
the helper on both architectures. Run `make image64-x86 image-compare-x86`
on x86 Linux and `make image64-arm64 image-compare-arm64` on Apple silicon.

```sh
python3 -B benchmarks/ndimage_lines_evidence.py
python3 -B tests/machine/lines.py --jobs 1 UniformGroups
```

The [changed instructions](machine-code.md#the-uniform-filter-of-scipy)
gave six failed proofs and two unknowns per architecture. The mutation
command exits with status 2 when any result is unknown. Inspect each
outcome because a build failure can give the same status. A timeout
cannot be counted as detection. The [image measurements](ndimage-lines.md)
for size-five uniform filtering were 2.68–2.86× at 1080 × 1920 and
1.53–1.58× at 2000 × 2000 for binary32 inputs. Fewer than 16 lines cannot
fill one group. Both sessions used the same GCC build on different cores of one machine.
The helper proof covers Clang.
[Apple comparisons](../benchmarks/evidence/arm-screens.json) include
different low bits for long filters. Restrict a first proposal to the
[uniform filter](upstream/ndimage-lines.md) and validate the actual
compiler used by the recipient.

**Challenge the caller.** In the [follow-up](ndimage-linked.md), the
checked extension has a body matching the decoded image, and the timing
harness records visits to that body. First try breaking the caller while
leaving those bytes alone. The [compiled controls](../benchmarks/scipy_ndimage/mutants.py)
include omitting the call on a short visit and copying from the wrong
offset. Next try using two views into a shared file. An
[archive of shifted images](line-visibility.md) shows why distinct
virtual addresses cannot establish independence. Finally compare complete
SSIM and labeling calls with the release wheel and both stock builds.

The [checked extension](ndimage-linked.md#application-results) beat all
three stock baselines on both SSIM calls and on thresholding with labeling.
The [earlier patch](ndimage-linked.md#comparison-with-the-earlier-patch)
was faster in every main scene, even against the new copy without visit
checks. But the earlier patch fails the [shared-mapping case](ndimage-linked.md).
A useful next optimization must respect that storage constraint while
closing the measured gap.

```sh
python3 -BO benchmarks/line_codes.py
python3 -BO benchmarks/line_recovery.py
python3 -BO benchmarks/ndimage_refusal.py
python3 -BO benchmarks/ndimage_linked_evidence.py
```

Keep the first [refusal](../benchmarks/ndimage-linked-plan.md) separate.
For the later series inspect the comparator in every row of the
[report](ndimage-linked.md#what-reaches-the-application).
A result against a stock source build answers a different question from
a result against the existing patch or the wheel.

**Closest comparisons.** [SciPy](https://docs.scipy.org/doc/scipy/reference/generated/scipy.ndimage.uniform_filter.html)
already composes one-dimensional filters. [OpenCV](https://codebrowser.dev/opencv/opencv/modules/imgproc/src/box_filter.simd.hpp.html)
uses column sums, and [SciPy issue 27102](https://github.com/scipy/scipy/issues/27102)
proposes tiling lines for a distance transform. The contribution to test is
the combination of a per-line numerical contract, a compiled helper proof
and measurements with the real wrapper. Tiling alone is established practice.
