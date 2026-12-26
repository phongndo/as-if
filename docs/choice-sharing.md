# When can a compiler split one choice?

[Method](methodology.md) · [LLVM counterexample](compiler-audit.md#one-call-two-loop-observations) · [Ordered means](observed-mean.md) · [Finite checks](../tests/observations/sharing.py)

A call returns a defined number. A loop compares the result twice and
returns the XOR of the two bits. Can we replace the call by a cheaper
predicate inside the loop? Proving the predicate correct on every defined
input leaves a question open. **Who chose the input, and how long does
the choice last?**

The [IR fixture](../tests/llvm/adversarial/loop-freeze.ll) chooses between
0 and 2. The [generated binary32 implementation](../AsIf/MathCore/Source.lean)
of `sech` falls on opposite sides of 0.5 at those inputs. Here are all
possibilities in [the two-use model](../AsIf/Optimizations/LoopChoice.lean).

| Choices seen by the two comparisons | Comparison bits | Returned XOR | Possible with one call |
| --- | --- | --- | --- |
| 0, 0 | 0, 0 | 0 | Yes |
| 2, 2 | 1, 1 | 0 | Yes |
| 0, 2 | 0, 1 | 1 | No |
| 2, 0 | 1, 0 | 1 | No |

`Loop.returned` proves that the transformed loop refines the original
exactly when the two dynamic uses share a choice. It checks the actual
returned bit. A different caller might hide the extra traces. The
[LLVM freeze rule](https://llvm.org/docs/LangRef.html#freeze-instruction)
and the [pass audit](compiler-audit.md#one-call-two-loop-observations)
supply the interpretation of the IR. Lean starts at the defined choices.
It neither interprets the IR nor models all effects of `undef` or poison.

For the [scalar root and quotient fixtures](refinement.md#passes-with-a-fused-operation),
one source execution must justify one bit. A target can sometimes mix
parts of two choices and still supply such a witness. In this loop the
witness has to explain both iterations together.

## Keep the trace

Let $C$ be a nonempty set of possible states and $R$ the set of complete
observable traces they produce. A partition assigns positions to groups.
Each group reads from one state in $C$, independently of all other groups.
Taking the same state everywhere always reproduces a source trace. Safety
asks whether the target adds any.

A **legal cut** permits exchanging the selected positions between any two
members of $R$ while staying in $R$. Link two positions if no legal cut
separates them. For finitely many observed positions the answer is exact.

* A split is safe if and only if it keeps every linked pair together.
  Necessity follows by assigning one state to a single group and another
  to the rest. Conversely, legal cuts are closed under complement and
  intersection. Intersecting separating cuts isolates the positions needed
  to construct a requested trace one group at a time.
* Pairwise projections can miss a constraint. In the [even parity
  relation](../tests/observations/sharing.py) every pair of bits has all
  four possible values. Three independent choices can still produce odd
  parity.
* For nested predicates, **all varying bits belong together**. If one
  implies another, taking a true antecedent and a false consequent from
  separate states breaks the implication. Fixed bits need no sharing.
  For tests $v \le k$ with attained extrema $l,h$, exactly the cuts
  $l \le k < h$ vary. The states themselves need no ordering.

See [`Shared.criterion`](../AsIf/Semantics/SharedChoice.lean) and
[`Shared.nested` and `thresholds`](../AsIf/Semantics/ThresholdChoice.lean).
This is Cartesian factorization applied to traces. Olteanu, Koch and
Antova establish unique prime factorization of relations in
[World-set Decompositions, Proposition 10](https://arxiv.org/pdf/0705.4442#page=26).
The Lean argument permits infinite sets of states. The nested case also
dispenses with finiteness of the set of uses.

## Keep just the answer

Now the observer sees only $f(r)$ for a rank $r$ in $0,\ldots,N$.
The implementation is a binary tree testing $r\le k$. It must agree with
$f$ on **every fixed rank**. At run time suppose each comparison can
independently read any rank in a nonempty hidden set $C$ with extremes
$l,h$. Which answers can occur?

| Choice discipline | Achievable answer set |
| --- | --- |
| One fixed rank throughout | $f(C)$ |
| A fresh rank per test, best possible tree | $f([l,h])$ |
| A fresh rank per test, arbitrary correct tree | At least $f([l,h])$ |

The lower bound follows by simulating any rank in the interval. At each
step choose $l$ to take a true branch and $h$ to take a false one. Even
a rank absent from $C$ can be simulated. Conversely, strictly increasing
in-order thresholds guarantee that every fresh path, down to its sequence
of questions and answers, is the path of some rank in the interval.
Exactly when $f([l,h]) = f(C)$, the balanced tree over changes of $f$
works. One tree attains this minimum range simultaneously for every $C$,
along with minimum size and worst-case depth on fixed ranks.

Two [counterexamples](../AsIf/Semantics/ThresholdHullMinimum.lean)
clarify the quantifiers.

1. Take $C=\{0,2\}$ and ask whether the rank is 1. Every correct tree can
   produce true under fresh reads, although the source always gives false.
2. For fixed answers $0,1,1,2$ on ranks $0,1,2,3$, a tree of minimum
   depth with no repeated cut can return 3 under fresh reads. It first
   learns $r\le 0$, then $r>1$. With one fixed rank that leaf is dead.
   Every **minimum-size** tree avoids such extra answers, because its
   in-order tests must be exactly the ordered changes.

The [tree compiler](../AsIf/Semantics/ThresholdTree.lean) takes a covering
list of candidate cuts. [`minimum_all`](../AsIf/Semantics/ThresholdHull.lean)
and [`minimum_outcome`](../AsIf/Semantics/ThresholdHullMinimum.lean)
state the two optimality results. They count test occurrences in a tree.
Sharing code in a DAG, predication and target instruction costs require
different models.

## Can several partial evaluations replace one complete evaluation?

Suppose a target can retain several independent choices. Call the handle
to one fixed choice a token. A question names a token and receives a
deterministic reply about that token's state. Later questions can depend
on the entire history. There is no operation to inspect $C$ or read two
tokens at once.

Require refinement for **every nonempty** $C$. On a tuple of token states
$(x_i)$ the target must then return $f(x_i)$ for at least one $i$. To see
why, take $C$ to be exactly the set of states in the tuple. The converse
is immediate. The target need never say *which* choice justifies its answer.

Even with that freedom, [`Protocol.extract`](../AsIf/Semantics/Pruning.lean)
gives a fixed token and a correct strategy using that token alone. This is
an adaptation of the decision-tree argument of Beimel, Ben Daniel,
Kushilevitz and Weinreb in [§6, Lemma 6.1](https://www.cs.bgu.ac.il/~beimel/Papers/BBKWJournal.pdf#page=19).
Related tree extraction for computing *all* outputs appears in
[Jain, Klauck and Santha, Theorem 1](https://arxiv.org/pdf/1004.0105#page=3).

At a leaf the possible states form a product. If no token can justify the
answer on its entire remaining domain, choose one failing state per token.
The resulting tuple refutes correctness. At a question to token $j$,
look at the feasible replies. If one child solves some other token, keep
that child. The other token's domain is unchanged. Otherwise keep the
question and all feasible children solving $j$.

The proof tracks **exact private traces**. For every state on the selected
token there is a joint run with that same state, the same final answer and
exactly the same ordered questions and replies on that token. The other
states may depend on it. Consequently any condition satisfied on every
private trace transfers, even when dropping a question could violate it.
See [`universal_budget`](../AsIf/Semantics/Independent.lean).

| Resource | Consequence for independent choices |
| --- | --- |
| [Threshold tests](../AsIf/Semantics/ThresholdBudget.lean) | If $f$ changes at $b$ adjacent boundaries, some token needs at least $b$ test sites. On some feasible run that same token needs at least $\lceil\log_2(b+1)\rceil$ questions. A balanced tree dedicated to one token matches both. |
| [BF16 messages](../AsIf/Optimizations/IndependentMessages.lean) | One encoder must suffice on its own. A common alphabet therefore still needs at least 129 symbols for the conversion model or $55^n$ for the specified $n$-lane FMA model. |
| [Softmax prefixes](../AsIf/Optimizations/IndependentMessages.lean) | The direct and reciprocal lower bounds each survive multiple independently encoded prefixes, with the same free inputs and exponential assumptions as the single evaluations. |

For the message results the whole output must come from one evaluation.
Allowing a different evaluation for each lane changes the problem. None
of these bounds is an expected per-token budget for randomized algorithms.

## Exactly which environments must be checked?

A state $x$ can also admit several legal answers. For a proposed answer
$a$ write $B_a$ for the states that forbid it. Given a nonempty set of
tokens, a family of environments suffices to force agreement if

> every tuple drawn from $B_a$ fits inside some tested environment
> contained in $B_a$, for every $a$.

Testing all nonempty $B_a$ suffices. For a Boolean function these are
just its nonempty level sets. Conversely, if each state admits some
answer and the target can observe the full tuple, the condition is
necessary. On an uncovered tuple return the forbidden answer, and on
all others return a valid answer of the first token. This passes the
family and violates agreement. With restricted questions the exact test
is local to a leaf. A bad environment must intersect each token's residual
cell there. See [`covers_iff` and `passes_iff_leaves`](../AsIf/Semantics/Environment.lean).

For example, let the environment be a Cartesian product of two sets of
bits. Take the first bit from one token and the second from another.
Their XOR is always allowed. Neither individual bit determines XOR.
Allow the environment $\{00,11\}$ and the construction fails. Both
source answers are zero, yet the mixed answer can be one. The
[checked example](../AsIf/Semantics/Environment.lean) is why a proof
assuming arbitrary environments must justify that premise at each
compiler use.

## Reproduce and challenge

Run `make observations` in the [pinned environment](running.md#setup).
[`sharing.py`](../tests/observations/sharing.py) compares the criteria with
enumerated traces, fresh paths and private strategies. [Planted
defects](../tests/mutations.py) replace joint checks by pairwise ones,
reuse a single rank and omit intermediate environments. The finite
experiments exercise the definitions. The quantified statements are in
the linked Lean modules. For the separate evidence about actual IR
rewrites and unresolved solver queries see [refinement](refinement.md).
