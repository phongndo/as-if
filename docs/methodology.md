# What information determines the answer?

[Research guide](README.md) · [Worked reviews](research.md) · [Evidence by claim](claim-coverage.md) · [Run the method](running.md)

Consider reducing a row of squares in parallel. A caller that returns a mean
needs the right floating-point word. A caller that tests the mean against a
threshold needs one bit. Two orders of addition can disagree on the word
and still settle the test. This is a useful place to look for an optimization.
It is also a place to make a mistake. A decision that looks monotone on the
real numbers can acquire a tie after rounding.

The central question in as-if is **what can the caller still distinguish
after we discard information or do less work?** For a proposed shortcut
we look for two things. Give an algorithm that reconstructs the observation
from what remains. Then construct inputs that defeat every cheaper
algorithm in the same model. The point at which these arguments meet is
an exact cost. To claim a speedup we also need an implementation and a
comparison on the intended workload.

Try the [arithmetic examples](review.md#arithmetic) with
`python3 -BO tests/observations/counterexamples.py`. The replay uses just
Python's standard library. The [mean example](observed-mean.md) takes
one of those failures and turns it into a rule for deciding when a caller
can safely accept the cheaper computation.

## One contract

Let $x$ be a complete reference execution, including the input and any state
the caller can inspect. Let $O(x)$ be its observable result. A view $v$ gives
the implementation partial information. Write $C(v)$ for all reference
executions still possible. Always show that the actual execution belongs
to this set. An empty set would certify every answer vacuously. A nonempty
set that excludes the actual execution could certify a wrong answer.

The central predicate in [Observation.lean](../AsIf/Semantics/Observation.lean)
is

$$
\operatorname{Forces}(C,O,b) \iff \forall x \in C,\; O(x)=b.
$$

It has three uses.

1. **Accept.** A candidate can return $b$ when every completion agrees.
   `Forces.map` preserves the certificate if we learn more or ask for less.
2. **Refuse.** Exhibit two completions with different observations.
   `collision` rules out every answer based on that information alone.
   An `Exact` guard accepts if and only if an answer is forced. Its
   `reject_iff` theorem gives a conflicting completion for every refusal.
3. **Recover.** An implementation can retain a message, probe another
   value or run a fallback. `Sufficient` asks whether every set of
   inputs with the same retained view has a single answer. `finish_eq`
   requires the fallback to return the reference observation on the actual
   input. It says nothing about the fallback's cost or effects.

A useful set $C$ may overestimate what can occur. If so, a positive
certificate still transfers to the actual execution. A collision only
limits algorithms restricted to that set of possibilities. In the
[two-square example](observed-mean.md), a distance bound admits a sum
which neither order can produce. In the [index search](index-search.md),
independent intervals admit vectors that need never occur in a given model.

**Count what a view loses.** When completions are actual inputs, give
each input a weight. For a binary decision let $L_v$ and $U_v$ be the
total weights of the two answers among inputs with the same view $v$.
Any decoder using just that view makes mistakes of weight at least
$\min(L_v,U_v)$. A majority vote attains the bound on every group at once.
With all weights positive, zero loss is exactly sufficiency. The
[finite proof](../real/AsIfReal/ObservationLoss.lean) uses unit weights
and treats different physical inputs as separate points. Forgetting
information can only increase the minimum loss. Computing the majority
table itself can be prohibitively expensive.

The [distance census](norm-cells.md#the-best-possible-answer-with-less-information)
measures this loss twice. First group the real inputs by the rounded
square root. Split those groups using the rounded sum of squares.
The residual uncertainty is a lower bound on mistakes by **any** rule
using both values, including one trained on every input.

The [rounding audit](algebraic-midpoints.md) illustrates the distinction
between deciding and computing. A candidate verifier can ask two exact
comparisons with its neighboring boundaries. To show that both are needed,
follow a path that skips one and change the result just across that boundary.
This lower bound depends on the allowed questions and the input set.

## When more than one result is legal

Use the full observable range of executions. A target refines a source if
each target execution has a source witness for its **whole** observation.
There is a direct connection to the deterministic test above. In
[`refines_iff`](../AsIf/Semantics/Observation.lean), refinement holds
exactly when every Boolean test forced true by the source is forced true
by the target. In one direction reuse the witness. In the other use the
test for membership in the source range. This is a logical characterization.
The membership test need not be executable.

Three checks keep this statement useful at a call boundary.

* **Fix the call.** Identity and negation both return the set of bits if
  executions are pooled across inputs. For the input zero their results
  differ. [`refines_per_input`](../AsIf/Semantics/Observation.lean)
  shows that carrying the public inputs and initial state in the
  observation is equivalent to checking inclusion separately for each.
* **Account for termination.** Inclusion alone accepts a target with no
  executions. Removing aborts from the trace makes a failing call look
  correct. [`returns_iff`](../AsIf/Semantics/Observation.lean) splits a
  return-only contract into existence, absence of a modeled failure on
  every run, and refinement of successful returns. Represent divergence
  too if it is possible, or prove progress separately. For example, the
  [linked math images](math64-lean.md#limits) allow a modeled abort at
  30 entry points. A caller promised a result would need to exclude those
  paths, even with a correct-rounding proof for every successful return.
* **Name the distribution when it matters.** A fair coin and a biased
  coin with two possible results have the same range. To preserve a
  random stream specify the stream, a coupling, or the relevant law.
  In [index search](index-search.md) every draw must be correct. The
  probabilities enter a separate claim about expected work.

The [finite checker](../tests/observations/sharing.py) enumerates calls
on bits with an optional failure outcome. It tests the two equivalences
and looks for inputs hidden by each weaker check.

The distinction matters for [a compiler bug](choice-sharing.md). Each
comparison in a loop can have a source witness while their XOR has none.
In the other direction, refining a source can remove outcomes, so a
previously undecidable question can become decidable. `Exact.transport`
requires both directions of refinement to transfer a complete guard.

Which choices can be made independently? Consider a compiler that
reads the sign of one possible denominator and the magnitude of
another. For every Boolean test to remain valid, the word assembled
from those fields must itself be a legal source choice, unless the
source is poison. [`Frozen.uniform`](../AsIf/Semantics/Frozen.lean)
proves both directions. Test membership in the legal set to see why
the condition is necessary. [`Frozen.merge`](../AsIf/Semantics/Frozen.lean)
uses this idea for [two quotient rewrites](refinement.md#when-a-second-freeze-changes-the-result).
An unrestricted word permits every splice. A fixed word must be
reconstructed unchanged. A two-word set can exclude the result.

Several optimizations can be composed by chaining witnesses with
`Refines.trans`, provided the intermediate observations match. If a
later step needs an intermediate word, an earlier proof preserving just
its sign cannot supply that word. This is also why a checksum of all
outputs is a [weaker observation](math-audit.md#what-the-vector-and-device-sweeps-observe)
than all the output words in their original positions.

A different problem arises when two proofs start at the **same**
program. Each edit in the [table example](reduction-windows.md#separate-edits-do-not-compose)
preserves every answer relative to that original program. Together they
change an answer. To use transitivity, the second proof must apply to
the result of the first edit. An alternative is to prove that a whole
set of edits stays inside one class of indistinguishable inputs.

## What counts as less work?

| What the implementation can do | Sufficient evidence | What defeats a cheaper rule | Cost being counted |
| --- | --- | --- | --- |
| [Identify a vector-length rule](vector-policy.md) | Infer the capacity, then ask for the remaining ambiguous lengths | Change only one permitted reply that the shorter test never asks for | Fixed requests or worst-case adaptive requests under a named promise |
| [Verify an unknown table](reduction-windows.md) | Determine every product slice from a few selected replies | Preserve every answer on the accepting path while changing a different one | Worst-case calls with a fixed reply format |
| [Price the information in a test](guard-access.md) | Determine an entire verdict table using singletons or pairs | Find a sensitive bit whose value the answer still leaves open | Mean number of positive conjunction tests under a stated distribution |
| [Change a worst-case budget](guard-mean.md) | Identify a behavior with a fixed unknown policy and one bit per query | Force a bit to zero in the distribution, then flip it in the correctness test | Mean and maximum numbers of questions |
| [Choose a smaller test suite](guard-tests.md) | Recover the verdict for every untested input in the [shift study](shift-guards.md) | Waive one fewer site and change the answer **only on one mask** | Number of tests, or input positions for a vector of tests |
| [Save part of a BF16 addend](bfone-message.md) | Decode a single-rounded result from a wide result and a message | Equal wide results with **different required BF16 words** force distinct messages | Number of possible messages, including joint encodings |
| [Repair a packed conversion](bf16-masked.md) | Derive the source lanes to read again from the hardware result alone | Change one omitted input without changing the initial conversion | Additional active word reads |
| [Identify a buffer schedule](line-queries.md) | Label rows cyclically and test unresolved positions or save parities | Leave an entire family of partitions with identical replies even to adaptive queries | Whole images, individual boundaries and terminal bits |
| [Compile a predicate on an ordered mean](observed-mean.md) | Pull each threshold back through rounding and keep the answer changes | Adjacent inputs on opposite sides of each change must be distinguished | Static threshold occurrences on the ordered domain |
| [Split a choice across uses](choice-sharing.md) | Share a state among positions whose values cannot be exchanged independently | An unattainable joint trace, or a missing interior rank that fresh reads can simulate | Required sharing, test sites and comparisons per fixed choice |
| [Find the first winner after softmax](softmax-index.md) | Use the peak, then the earliest gaps that can tie, then the denominator if needed | The same peak and rounded subtotal admit different winners under a common suffix | Prefix messages with a free subtotal, or cases decidable from the peak alone |
| [Query an exact maximum](index-search.md) | Stop when even the most favorable unqueried rival cannot win | Change the winner and a rival together, or force a strategy to pay for a probe in hindsight | Exact row probes relative to a shortest certificate |
| [Pay different prices for probes](weighted-index.md) | Compare the cost of reading the leader with the cost of surveying rivals | Raise the leader alone, then raise it together with one rival | Fix the input. Compare expected cost over the choice of a correct tree with the cheapest certificate on that input |

The same logical test has different costs here. A bit produced after the
wide result is available need not be a bit one can save beforehand.
A minimum expression can have a long evaluation path. A minimum certificate
for a particular input can be impossible to find without extra probes.
Stating **when** the information is available makes the distinction precise.

The form of a question matters too. In a [four-site example](guard-access.md#change-the-questions-keep-the-prior),
the same verdicts cost three questions on average if each question tests
a conjunction of sites. Allowing any yes-or-no question lowers the
optimum to $60/26$. Both answers cost one bit per question.

Several studies share the same lower bound. A side message must give different
symbols to inputs that can have the same main result and require different
answers. This is the [graph coloring criterion](../AsIf/Semantics/Observation.lean)
from [function computation with side information](bfone-message.md).
It applies to an addend and to the processed prefix of a probability
row. Allow several independent evaluations, each with its own encoding,
and ask for any one permitted output. Under the [environment
condition](choice-sharing.md#exactly-which-environments-must-be-checked)
one encoder must still work on its own. [The same argument](../AsIf/Optimizations/IndependentMessages.lean)
transfers the lower bounds for both problems.

There is an important difference between checking a proposed answer and
identifying an unknown one. For a [stored table](reduction-windows.md)
an adaptive checker has a specific table to accept. The [successful
path](../AsIf/Semantics/Verification.lean) must itself exclude every change
that matters. The same lemma applies to [buffering schedules](line-queries.md)
and [vector lengths](vector-policy.md). To check one advertised vector mode
under the six-mode promise, one well-chosen request suffices. To discover
which mode is in use, even the best adaptive test sometimes needs two.
Allow every legal deterministic rule and the requests in each ambiguous
band matter. Drop the legality constraint too and a defect can hide at
any untested request.

The [buffering experiment](line-visibility.md) has no arithmetic rounding
in its lower bound. A single image can distinguish many partitions.
Yet after **any** sequence of images and boundary queries, an adversary
can sometimes leave a list of decisions that are free to vary
independently. How many terminal bits can encode those decisions?
The [proof](../AsIf/Semantics/RowLower.lean) invokes the
[same product bound](../AsIf/Semantics/Block.lean) as the BF16 proof.
In this case a [fixed parity code](line-queries.md#why-two-rounds-suffice)
achieves the limit. Let the sender influence an earlier test and
[even one bit](line-queries.md#giving-the-bit-earlier-changes-the-answer)
can break the bound.

The [GPU word study](nan-messages.md) changes the information available
to a receiver. The same encoder must cover either one function or two.
A `logf` output can determine whether the input was a NaN on one build. On the same
device `sinf` gives that word at both infinities too. Now the counts
for a particular public byte demand another symbol. Changing which
byte is public removes that cost. The lower bound must account for all
inputs that give the same observation, even an input as rare as +∞.

For a [packet of words](nan-packets.md), the sender can combine
private messages across positions. A public observation that is
independent at each word can still waste information. A second decision
is **when the observation becomes fixed**. In the
[deadline example](public-fields.md), six inputs fit into six records
when all outputs can wait. An early commitment puts four histories
behind one label with room for only three. [The schedule theorem](../real/AsIfReal/Causal.lean)
computes the residual cost for any finite sequence of digit widths.
The same prefix argument explains why making a bit available before
an [adaptive test](line-queries.md) changes its power.

The [softmax experiment](softmax-index.md) connects several of these questions.
First ask whether a known logit peak forces an index. A rejection comes
with actual rows realizing every possible earlier winner. Then ask which
thresholds could change that answer. Finally deny the decoder access to a
prefix. Two possible continuations turn the threshold positions into a
lower bound on the amount of state that must survive. A bound on storage
alone gives no bound on elapsed time. Change one operation in the
contract. Dividing by a sum and multiplying by its rounded reciprocal
require different information. The [Metal study](softmax-metal.md)
tests exactly that distinction against a device implementation.

The [Lean entry point](../AsIf/Observations.lean) imports the shared
definitions and worked results. Run `make observations` in the
[pinned environment](running.md#setup). It builds this slice, replays the
named modules with the kernel, and compares [executable Lean
definitions](../tests/observations/Run.lean) with [independent
calculations](../tests/observations/check.py). The wider
[proof and audit](../VERIFICATION.md) also cover the imported library.
The [Mathlib library](../real/AsIfReal.lean) contains further applications
including the NaN alphabet, shift, reduction and vector-length results.
Use `make proof-real` for those proofs. The [run guide](running.md)
lists separate checks for the corresponding experiments.

## Choose the right observer

| Study | What must agree | Tempting shortcut and how it fails |
| --- | --- | --- |
| [Staged sigmoid](actgate.md#exactly-two-comparisons) | Equality to one half | One comparison misses a boundary. Two independent choices can fabricate a true result |
| [Binary32 softmax](actgate.md#softmax-does-not-preserve-argmax-in-binary32) | Winning index after the rounded normalization | Taking the largest logit ignores a new tie |
| [CPU and GPU math](nan-messages.md) | The caller can inspect the raw CPU word | Merging quiet NaNs hides a difference between infinity and a NaN with the same sign |
| [BF16 conversion](bf16.md) | Output words, including the agreed NaN policy | A hardware path can flush a subnormal |
| [Compiler refinement](refinement.md) | Every behavior allowed to the transformed program must be permitted by the source | Equality on defined inputs alone misses poison and undefined choices |
| [RNG batching](torch-rng.md) | Returned values, generator state and behavior on later calls | Matching one tensor can hide a state change or an error path |
| [Machine code](machine-code.md) | A relation on entry, memory, permitted exits and return state | A formula for a lane omits the address, stack, masks and control state |
| [Sorting](stable-argsort.md) | Full permutation, including the order of ties | Sorted values alone cannot detect instability |
| [Image filtering](../benchmarks/scipy_ndimage/visit_controls.py) | Pixels written to the caller's storage | Two distinct virtual mappings can point at the same rows. A larger block can change a later read |
| [Detector](nms.md) | Operator output and separately the complete detector latency | A much faster operator can leave application time unchanged |

An implementation may select one of several allowed NaNs or exit in more
than one permitted way. The choice of observation determines whether the
caller can tell. Include exceptions, flags, aliasing and concurrent
schedules whenever the interface exposes them.

## Carry the result to code

Two studies test different ways this connection can fail. In [masked
repair](bf16-masked.md), verified code can read the fewest additional
words and still lose to a simple fallback. In the [uniform
filter](ndimage-linked.md), a program can contain a matching copy of
the proved instructions and never call it on a required input. Preserving
the right output, minimizing an operation count, executing the intended
code and saving time each require their own evidence.

For each [claim](claim-register.md), read its [review](claim-coverage.md)
and follow the evidence to the first unproved step.

| Question | Evidence to demand | Useful attempt to falsify it |
| --- | --- | --- |
| Was the correct reference chosen? | A stated domain, tie rule, rounding sequence and treatment of exceptional values | Use a boundary word or a known disagreement between specifications |
| Does the theorem cover this implementation? | Named hypotheses and a checked translation, refinement or byte comparison where available | Alter one cut, instruction, register, branch or length |
| Did the test run its claimed domain? | Counters at comparison sites, negative controls and the identity of the tested build | Drop a lane, duplicate a batch, interrupt a worker or change the comparator |
| Was the same path timed? | A record of the binary, dispatch, workload and fallback behavior | Change the link order or force an ineligible case |
| Does a user benefit? | The strongest applicable baseline, repeated sessions and whole-call or application times | Check short inputs, streams, bad shapes and the best competing implementation |

A later success cannot fill a gap in an earlier argument. The
[linked-image review](research.md#from-linked-instructions-to-correct-rounding)
and the [SciPy review](research.md#filtering-adjacent-lines-in-scipy)
show how far two different studies get. The [review procedure](../VERIFICATION.md#reviewing-a-finding)
explains how to record a correction, an unknown result or a withdrawal.
