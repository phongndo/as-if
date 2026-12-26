# Which input words recover every shift verdict?

[General result](guard-tests.md) · [Site inventory](../tests/oracle/evidence/shifts.tsv) · [Minimum suites](../tests/oracle/evidence/shift-suites.json) · [Decision tree](../real/AsIfReal/ShiftQuestions.lean) · [Reproduction](#reproduction)

Consider the sign of [`tgammaf` at zero](../kernels/x86_64/math_core_cr.h#L4226).
It comes from `sx << 31`. The negative zero input sets the top bit.
If we required the shift to have a representable signed result, it
would fail. **Exactly one input word detects that change.** A billion
independent uniform draws would still miss it with probability
$(1-2^{-32})^{10^9}$. An ordered test can start with `80000000`.

The [historical cube-root defect](checked-cbrt.md) was the opposite
extreme. A signed shift on a negative operand affected every nonzero
magnitude below one. The old and corrected calculations have the same
value in a total model of word arithmetic. Testing only that value
misses both kinds of failure.

## The contract

Start with the [scalar binary32 header](../kernels/x86_64/math_core_cr.h).
All [176 left shifts](../tests/oracle/evidence/shifts.tsv) have unsigned
promoted left operands. Number the sites in source order starting at
zero. At each site either keep the original operation or require the
check for a signed left shift of the same width. For a left operand
with unsigned bits $a$, count $n$ and width $b$, the latter requires

$$
0\le n < b,\qquad a\,2^n < 2^{b-1}.
$$

We interpret a high bit as negative under the target's signed conversion.
The second inequality rejects those operands too. A successful check
preserves the original unsigned result bits. The
[C11 rules](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=113)
distinguish a negative operand, an unrepresentable signed result and
an invalid count. The experiment stops on any invalid count in the
original calculation.

An unknown **policy** selects the checks. A **call** asks for the pass
bit of one entry point on one input. The cost of testing depends on the
interface. Here are the [exact budgets](../tests/oracle/evidence/shift-suites.json)
for noiseless replies. A target certificate checks a known behavior
against every different one. Identification recovers the complete
behavior for all inputs. Adaptive cost is the worst case over policies.

| What one test returns | Distinct behaviors | Certify all unsigned | Certify all signed | Fixed identification | Adaptive identification |
| --- | ---: | ---: | ---: | ---: | ---: |
| One call | 24,576 | 13 | 14 | 15 | 15 |
| One word, a bit per entry | 24,576 | 7 | 8 | 8 | 8 |
| One word, a single pass bit for all entries | 900 | 7 | 4 | 13 | 11 |

A policy and the reply format are fixed throughout a test campaign. No test can read the policy
or ask for the failing site's identity. The third row identifies just
what that interface can express. It can never recover all the distinctions
in the first two rows. Counting words here says nothing about elapsed
time. Each vector still takes [101 entry calls](../tests/oracle/shift_probe.h).

## Eight words and a lower bound

An input's **mask** contains the sites that would fail under a signed
check. A call succeeds exactly when every site in its mask retains its
unsigned operation. The [site inventory](../tests/oracle/evidence/shifts.tsv)
gives each site, its operands and its first failure. Only 15 sites can
affect the verdict in this experiment. These are hypothetical restrictions
on operations that are currently unsigned.

There are [16 nonempty call masks](../tests/oracle/evidence/shift-suites.json).
Fourteen are singletons. The other two are $\{10,11\}$ and $\{96,101\}$.
The first is redundant because both singletons occur. The second
is indispensable because 96 only occurs together with 101. Thus the
Bessel pair contributes three possible behaviors and the other sites
contribute $2^{13}$. The [essential mask theorem](guard-tests.md#how-many-fixed-probes)
gives 15 necessary and sufficient calls. Even adaptive single-bit
testing cannot beat that because $2^{14}<24{,}576$.

Here is one [minimum vector suite](../tests/oracle/evidence/shift-suites.json).
The last column selects a single obligation per word for the lower
bound. Braces denote a full mask of **one** entry.

| Input bits | A reason to use it | Obligation |
| --- | --- | --- |
| `00800000` | First positive normal, positive SELU branch | {149} |
| `3f000001` | Just above the tie at one half for `sincf` | {124} |
| `4b000001` | Odd integer in the parity branch of `tanpif` | {37} |
| `4c000000` | Trig product sets its high bit with no window shift | {11} |
| `80000000` | Negative zero | {87} |
| `80200001` | Negative subnormal just beyond the gamma cutoff | {88} |
| `80800000` | First negative normal in magnitude, negative SELU branch | {153} |
| `a0800000` | Scaling branch shared in magnitude by `logcoshf` and `coshm1f` | {160} |

No word realizes two obligations from that column. The
[checker](../tests/oracle/shift_tests.py) verifies this against every
joint row and checks coverage of **all** essential masks by the chosen
inputs. A shorter list therefore fails. The same bound holds along the
adaptive path where only 101 is waived. The [target theorem](../real/AsIfReal/GuardTarget.lean)
requires every rejected minimal remainder, and
[`path_covers`](../real/AsIfReal/GuardDecision.lean) applies it to the
questions actually asked on that path.

For the all-unsigned target, a joint hit on 10 and 11 suffices. Replace
`4b000001` with `4b000003` and omit `4c000000`. The other seven
obligations remain mutually exclusive. So a test for the current
behavior and a test for arbitrary changes have different optima.

## When to stop asking

Suppose all [15 active choices](../tests/oracle/evidence/shift-suites.json)
are independent fair bits. Fix them at the start. Count the questions a
strategy asks, then average over the 32,768 choices. A single call costs
one in the first row. Every input in the other two rows costs one and
runs [101 entry points](../tests/oracle/shift_probe.h).

| Answer per question | Optimal mean | Maximum for a mean-optimal strategy | How to check |
| --- | ---: | ---: | --- |
| One entry | $29/2$ | 15 | [Individual flips and fixed coordinates](../tests/oracle/shift_layers.py) |
| All entry bits on one input | $63/8$ | 8 | [A matching lower bound on every path](../tests/oracle/shift_vector_plan.py) |
| One bit for the whole input | $111/16$ | 13 | [Depth against mean](guard-mean.md) |

**One entry.** Ask for the 14 singletons. Test the pair 96 and 101
only if 101 passes. This costs one more question on exactly half the
policies. The [fixed-coordinate criterion](guard-access.md) proves
optimality in the mean. It allows some particular policies to have
cheaper certificates.

**One bit per entry.** Start with the eight-word suite above. Remove
`4c000000` and replace `3f000001` by `4700012b`. Using the results of
`4b000001`, stop if both `sinf` and `j0f` pass. Otherwise ask for
`4c000000`. In the short branch, the two passes tell us that 10, 96
and 101 are all waived. The joint test for 10 and 11 in `4700012b`
therefore reveals 11. In the long branch the extra word tests 11 and
101 separately. These rules use only the returned bits.

To prove that even an adaptive strategy cannot do better on a given
policy, construct competitors with different results. Their sets of
distinguishing inputs must all be hit. The
[packing check](../tests/oracle/shift_vector_plan.py) uses seven separate
flips at 149, 88, 153, 160, 87, 37 and 124. The input sets are nonempty
and pairwise disjoint. On a long branch there is an eighth obligation
disjoint from the first seven.

* If 10 fails, flip 11. The joint test still fails.
* If the pair 96 and 101 fails, change 101 while keeping the pair false.
  When only 101 was failing, also change 96. A single flip would expose
  the competitor too early.

If both conditions hold, the two extra obligations can overlap. The
[checked totals](../tools/ci_receipts.py) are 4,096 short paths and
28,672 long ones. The mean is optimal even if we change the weights,
in the sense that this **same strategy** minimizes every weighted sum
of costs under global correctness. The numerical value depends on the
weights.

**One bit for the whole input.** The [fixed-coordinate count](guard-access.md)
on the physical sites gives only $99/16$. A failing pair such as 85
and 101 can leave both sites unknown. The
[independent count](../tests/oracle/shift_layers.py) flips each active
site on each policy and finds 227,328 changes. The
[sensitivity bound](guard-access.md#why-sensitivity-is-a-lower-bound)
therefore gives $111/16$ directly, even allowing additional AND tests.
A second derivation groups equal incidence columns and gives the same
number by scanning [13 logical choices](guard-mean.md#where-the-counts-come-from).
This representation also prices a worst-case limit.

## One verdict per word

Compare the policy that waives no checks to the one that waives only
101. They disagree on `j0f(0x4c000000)`, with the argument specified
as a raw word. Every word exposing that difference also fails another
entry such as `rcbrtf`. Merging all verdicts therefore erases the
difference. The [literal check](../tests/oracle/shift_decisions.py)
enumerates all $2^{15}$ assignments to the active sites.

The [Lean model](../real/AsIfReal/ShiftQuestions.lean) works directly on
the set of merged masks, including the empty mask. It represents the
replies by two factors and two independent bits.

* **Small magnitudes.** When 43 is checked, no further choice in this
  factor is visible. Otherwise we can observe three independent bits
  for 88, 149 and the pair 160 with 171. We also get three outcomes
  for 90 followed by 153. This gives $1+2^3\cdot3=25$ states.
* **Large magnitudes.** Unless both 85 and 101 are waived, this factor
  has one outcome. Otherwise we see 11 and how far the waivers extend
  along the chain 96, 10, 37. This gives $1+2\cdot4=9$ states.
* **Switches.** The remaining bits are 87 and 124. Some questions
  combine other sites with 124. Checking that site forces those
  questions to fail.

The product has $25\cdot9\cdot2^2=900$ states. Every state is realized
and every verdict is preserved. Counting states alone rules out fewer
than ten questions. On some path with both switches checked, any strategy
must spend at least $5+4+2=11$ questions by the
[rectangle argument](guard-tests.md#when-counting-answers-understates-adaptive-cost).

The tree attaining this bound asks about $\{43,90\}$ first. A pass
reveals that 43 is waived, leaving the negative SELU test and three
bits. A failure makes the negative SELU distinction irrelevant, so
ask about 43 itself and, if needed, the three bits. For large inputs,
test the root pair, then the independent bit and binary search the
four possible prefix lengths. Test each switch once. The
[proof](../real/AsIfReal/ShiftQuestions.lean) counts the questions on
each run. An [independent search](../tests/oracle/shift_decisions.py)
finds matching depths and supplies concrete input words indexed by
previous answers in [the suite file](../tests/oracle/evidence/shift-suites.json).
Its tree can ask questions in a different order.

In the [search](../tests/oracle/shift_decisions.py), a one in the policy
means *waived*. In the [live driver](../tests/oracle/shift_cases.c) it
means *checked*. The fixed suite returns one **refusal** bit per call.
A merged **pass** bit is one exactly when all those refusal bits are
zero. The [mean-cost study](guard-mean.md) uses that one bit to choose
the next test. It gives three strategies with matching lower bounds.

## Why two Bessel shifts travel together

In the [Payne–Hanek helper](../kernels/x86_64/math_core_cr.h#L4607),
the first shift splices adjacent digits of $2/\pi$ and the second
normalizes a folded product. The formulas below concern a finite,
positive helper input $x\ge8$. A caller can bypass this helper on a
correction-table hit.

Let $E$ be the biased exponent, $m$ the 24-bit significand and $A$
the selected 160-bit window. The helper uses the distance

$$
G = \left|\left\lfloor\frac{mA\bmod 2^{158}}{2^{32}}\right\rfloor
      - 2^{125}\right|.
$$

[`bounds` and `attained`](../real/AsIfReal/BesselGuard.lean) give
the exact minimum and maximum of $G$ using rational approximations
from the existing gap proof. An extremum beyond either candidate
would put the product near a multiple of $2^{157}$. The determinant
bound reduces the check to at most ten candidate significands per exponent for the extrema.

* [`reduction`](../real/AsIfReal/BesselGuard.lean) connects $G$ to
  the words of the translated helper. The leading word cannot be
  zero. The normalization shift ranges from 1 to 30, with both ends
  attained at `6f79be45` and `6ef9be45` respectively. The
  mathematical shifted value is always in $[2^{63},2^{64})$. Site
  101 therefore always fails a signed check. The shift in the
  zero fallback at site 100 is unreachable under these hypotheses.
  The three packing shifts fit the signed range.
* [`window_guards`](../real/AsIfReal/BesselGuard.lean) shows that
  the splice shift at site 96 is skipped for $E=152,184,216,248$.
  Otherwise at least one operand has its top bit set. Except at
  $E=217,249$ another iteration also has a nonnegative operand
  whose shifted value exceeds the signed maximum. Counting the two
  hazards separately and adding them would count the same call twice.

## Independent calculation and full sweep

A [65,536-input pilot](../tests/oracle/shift_rows.py) suggested which
sites mattered. We kept three sets of predictions separate.

| Calculation | What can falsify it |
| --- | --- |
| [Before acquisition](../tests/oracle/shift_predictions.py) | Compare reach, negative operands and nonnegative overflows at 35 entry/site pairs, including Bessel corrections. Check the least input and unsigned sum as well as the count. |
| [Additional intervals](../tests/oracle/shift_ranges.py) and [trig reduction](../tests/oracle/shift_trig.py) | Compare eight more sites and the full trig traces. Site 107 in `y1f` has only 103 hits, all absent from the pilot. |
| [Joint calculation](../tests/oracle/shift_joint.py) | Compare count, least word and sum for each joint signature of failed sites across entries, retaining both hazard types. Individual counts can hide disagreement about which sites one word can test together. |

The additional calculations used the pilot and source while the
full sweep ran. For provenance, the first list was fixed in
`6fcb2ee0`. The acquisition revision was `4de01a40`. The extra
intervals, trigonometric calculation and joint calculation were
recorded locally as `552310fb`, `da1d381c` and `316bc390`. The
[interval reader](../tests/oracle/shift_ranges.py) also checks the
operands because two shifts occupy the [same line](../kernels/x86_64/math_core_cr.h#L4254).

For the joint calculation split magnitudes at exponent boundaries,
branch cutoffs and dictionary keys. In the trigonometric reduction,
overflow at site 11 depends on bit 125 of the product of a 128-bit
window $P$ with $m$. For $u=Pm$ this bit is

$$
\left\lfloor\frac{u+2^{125}}{2^{126}}\right\rfloor -
\left\lfloor\frac{u}{2^{126}}\right\rfloor .
$$

On an arithmetic progression of significands, two
[Euclidean floor sums](../tests/oracle/shift_trig.py) count the hits.
Their index-weighted versions recover the sum of the raw words.
The [`sincf` guard](../kernels/x86_64/math_core_cr.h#L6097) adds a
periodic condition. The argument must round to an odd integer but
cannot itself be an integer. Half-integer endpoints round to even.
Only seven exponents overlap the product test with a nonempty
odd-rounding condition. There we evaluate the same floor sums
on **strided** inputs. This retains the correlation of the two tests.

The [native sweep](../tests/oracle/shift_run.cpp) compares an instrumented
unsigned build to the pinned [candidate](../tests/oracle/candidate.c).
For every word it checks both outputs of `sincosf` against the separate
functions. The [archive](../tests/oracle/evidence/shifts.json.gz)
covers $101\cdot2^{32}$ calls and $102\cdot2^{32}$ result words on one
Linux x86-64 build. Each call can visit a site many times, but contributes
at most one hit in each category. The [reader](../tests/oracle/shift_record.py)
checks the separate histograms against each other, the arithmetic
predictions and the [earlier scalar totals](scalar-words.md).

The [run](../tests/oracle/evidence/shifts.json.gz) reached 169 of
the [176 sites](../tests/oracle/evidence/shifts.tsv), including all
103 predicted hits at site 107. Of the [433,791,696,896 calls](../tools/ci_receipts.py),
[21,355,298,409](../tests/oracle/evidence/shift-suites.json) would
fail at least one signed check. The 93 joint rows retain **reach**
information about each failing call. Dropping the successful sites
within each such call leaves [92 distinct patterns](../tests/oracle/shift_joint.py)
of negative operands and overflows. All matched the arithmetic predictions,
including the first word, count and sum of each pattern.

The [second driver](../tests/oracle/shift_cases.c) receives a policy
and raw inputs. It uses double-width multiplication to decide if a
signed shift is valid. It stops at the first failed check and compares
the raw output on success. The [live test](../tests/oracle/shift_cases.py)
runs the eight words on the unsigned baseline, each single-site change,
and all $2^{15}$ active selections with the remaining sites set to
signed. It compares every verdict, counts complete calls and deletes
each input in turn to check that a distinction disappears.
The [required live report](../tools/ci_receipts.py) covers 32,945
policies and 26,619,560 calls. Removing `4b000001` alone leaves only
4,096 of the original 24,576 answer strings.

The [adaptive controller](../tests/oracle/shift_cases.py) requests
475,136 single calls for the first interface and 258,048 vectors
(26,062,848 calls) for the second. The [required completions](../tools/ci_receipts.py)
also include [three merged schedules](../tests/oracle/shift_plans.py).
The [kernel check](../tests/oracle/shift_questions.py) compares the mask
alphabet and each branching structure with Lean. The [driver](../tests/oracle/shift_cases.py)
then checks all three schedules against C. The independent search is
free to choose different questions in a tie.

## Evidence boundary

* Clang [extracts the promoted types](../tests/oracle/shift_sites.py).
  The original and all-signed spellings give the same translated word
  module. We only parse the latter. We never need to evaluate an
  invalid signed shift.
* Exhaustiveness of the native sweep depends on the executing loop,
  per-entry cursors and comparison code. The archive retains counts,
  least inputs, sums and replayed witnesses. [Two different
  partitions](../tests/oracle/test_shift_record.py) can have identical
  summaries. The arithmetic calculation independently supplies a
  partition under its source-level assumptions.
* The algebra requires that a successful check leaves all future
  operands unchanged, that every subset is selectable and that faults
  have no observable effect beyond the verdict. The policy tests do
  not cover a general C edit, a change in evaluation order or a
  compiler's behavior on undefined input. They give no timing result.

## Reproduction

Read the archives and exercise the negative controls from the
repository root in the [pinned environment](running.md).

```sh
python3 -BO tests/oracle/shift_record.py
python3 -BO tests/oracle/shift_tests.py
python3 -BO tests/oracle/shift_costs.py
python3 -BO benchmarks/unit.py --suite shift_record
python3 -BO benchmarks/unit.py --suite shift_costs
```

The second driver requires Linux x86-64 with FMA. The formal check
requires the Mathlib build.

```sh
python3 -BO tests/oracle/shift_cases.py
make proof-real
python3 -BO tests/oracle/shift_questions.py
```

To renew the measurements see the [run guide](running.md#shift-policies).
The [claim register](claim-register.md) separates the model results,
the measured execution and the cost of recovering verdicts.
