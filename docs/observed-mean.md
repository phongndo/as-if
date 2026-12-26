# When a decision needs less than the mean

[Method](methodology.md) · [Serial square mean](ordered-mean.md) · [CLM-124c](claim-register.md#what-information-determines-the-answer)

Take the binary32 row `3f800000 3a5b6186 323504f4`. Sum its rounded
squares in binary64. Moving the first term to the end changes the
narrowed mean by one binary32 step. Which questions about the *serial*
mean can the second sum still answer?

| What the caller asks for | Serial order | Rotated order | Can the interval certify the answer? |
| --- | --- | --- | --- |
| Mean word | `3eaaaab3` | `3eaaaab2` | No |
| Mean ≤ `3eaaaab3` | True | True | Yes |
| Mean ≤ `3eaaaab2` | False | True | No |

The [checked triplet](../AsIf/Optimizations/ObservedMeanExamples.lean)
makes the distinction precise. The positive answer in the middle row
requires all possible sums to agree. Agreement of the two displayed
orders alone would be insufficient.

## The contract

For a row of length $1 \le n \le 2^{53}$, exclude NaN inputs. Round each
square to binary32, widen exactly and add serially from positive zero
in binary64. Divide in binary64 by the exactly represented length, then
narrow to binary32. Every operation uses nearest-even and gradual
underflow. An overflow to positive infinity is included. Flags and traps
are outside the observation.

The caller may apply any fixed chain of [rounded square roots and
positive rational scalings](../AsIf/Optimizations/Preimage.lean) in
binary32 before evaluating a [Boolean expression](../AsIf/Semantics/Filter.lean)
of ordered threshold tests. In particular, the Boolean result need
not be monotone. The exact division, order of rounding and tie rule are
part of the specification.

A parallel reduction uses the same rounded squares, rearranged into any
binary addition tree. Let $t$ be its nonnegative binary64 word. The
[distance theorem](ordered-mean.md#a-certificate-in-representable-steps)
puts the serial sum in this **closed interval of words**.

$$
[\max(0,t-(n-1)),\;\min(t+(n-1),\mathtt{+inf}_{64})].
$$

The word order here includes subnormals. The interval may contain
unreachable sums. We ask for the strongest decision that follows from
this interval alone.

## Compile once for a length and an observer

1. Pull each output comparison backward through the operations, respecting
   ties. Across the division and narrowing, [search](../AsIf/Semantics/Boundary.lean)
   for the first sum word that exceeds the output cut. Constants and skipped
   output ranks are allowed.
2. Evaluate the whole Boolean expression on each side of every candidate
   edge. Keep the distinct keys $k$ where the answer at $k$ differs from
   that at $k+1$. Store the answer at each key and a terminal answer at
   positive infinity.
3. For an interval $[a,b]$, locate the first row whose key is at least
   $a$. If its key covers $b$, return the stored answer. Otherwise return
   that key as the first conflict. Recompute in the reference order when
   a decision is required.

[DecisionTable.lean](../AsIf/Semantics/DecisionTable.lean) proves that a
refusal identifies two adjacent words inside the interval that give
different observations. Every earlier pair in the interval agrees.
`resolve_exact` proves both directions of the decision rule.
[ObservedMean.correct](../AsIf/Optimizations/ObservedMean.lean) uses
the actual serial order as a witness and proves agreement after fallback.

**The table has minimum static threshold count.** On the entire ordered
sum domain, a program made of thresholds, constants and conditionals
cannot change the answer across $k,k+1$ without testing that boundary.
The lower bound [counts occurrences](../AsIf/Semantics/Boundary.lean)
even if a program repeats a test. The table's `toFilter` realizes the
bound with one test per nonterminal row. Restricting the domain to
reachable sums, admitting other instructions or optimizing branch depth
changes the problem. The executable table lookup is a linear search.

## How many tests does the guard need?

The Boolean table takes an individual sum. The **guard** takes the
parallel center and returns one of three answers. True or false means
the interval certifies the decision. The third answer requests a replay.

In the [triplet above](../AsIf/Optimizations/ObservedMeanExamples.lean),
let $k$ be `3ff00000bc000000` and ask if the narrowed mean is at most
`3eaaaab2`. For an individual sum, the last true rank is $k$. With
three inputs the interval extends two ranks either way. The last true
center is $k-2$, the four centers $k-1$ through $k+2$ require replay,
and the rest give false. A single threshold on a sum has become two
thresholds on a center.

The [window construction](../AsIf/Semantics/Window.lean) finds where
each endpoint first crosses each table boundary. It works for any two
nondecreasing endpoints, even if they jump across several boundaries
at once. Test the complete three-way answer on each side. Drop duplicate
keys and transitions where that answer stays the same. For example, two
regions of uncertainty may join.

With $b$ boundaries in the point answer this leaves $k' \le 2b$ cuts.
The [balanced tree](../AsIf/Semantics/ThresholdTree.lean) uses each once.
Every correct tree must separate adjacent centers at every surviving
cut. It needs at least $k'+1$ leaves, so its worst depth is at least
$\lceil\log_2(k'+1)\rceil$. The constructed tree meets both bounds,
including the constant case. [`decision_minimum`](../AsIf/Optimizations/ObservedMean.lean)
compares all threshold trees over all nonnegative binary64 ranks through
positive infinity. The cost excludes building the tree and running the
fallback.

## Two ways to get a false conclusion

### Both endpoints agree

Take $n=2^{29}$, $t=$ `41c0000020000000` and select just the mean word
`3f800001`. Both endpoints return false and the center returns true.
The [island example](../AsIf/Optimizations/ObservedMeanExamples.lean)
has nonterminal keys `41c0000010000000` and `41c000002fffffff`.
Testing just the two answers would accept a false certificate. This is
an interval example. No row producing that $t$ is assumed.

### A refusal need not expose a wrong permutation

The two words `3fb504f3 3a000000` give the same sum
`4000000010000000` in both orders. The narrowed mean is `3f800000`.
At the next binary64 word it would be `3f800001`.
[The guard refuses](../AsIf/Optimizations/ObservedMeanExamples.lean)
the inclusive comparison against `3f800000` because the interval
contains that next word. Neither possible order of this row reaches
it. A guard that knows there are only two terms can do better using
[commutativity](../AsIf/Optimizations/SquareMean.lean).

## Reproduce and compare

Run `make observations`. The [Lean driver](../tests/observations/Run.lean)
constructs tables for six lengths, three operation chains and six filters.
The [reader](../tests/observations/check.py) evaluates the forward
program using integer rounding, independently searches for its transitions,
then checks table rows, guard decisions and the first conflicting edge.
The [threshold tests](../tests/observations/thresholds.py) also try
discontinuous endpoint maps and compute the minimum by enumeration
on small domains.
It also runs the serial fallback on the pair and triplet.

This extends the [earlier interval test and prior work](ordered-mean.md#prior-work-and-open-questions)
from a single output word to arbitrary Boolean combinations in the
specified language. The [existing timing experiment](ordered-llvm.md)
concerns the earlier guard. It supplies no latency or acceptance-rate
measurement for the decision table.
