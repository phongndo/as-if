# What does a hard limit on tests cost on average?

Imagine that one test calls the whole [binary32 suite](shift-guards.md)
on one input. It returns a single bit telling us whether **every** call
passed. We want to predict the result of every other test, including
ones we never run. The next input may depend on the answers so far.

For the [21 available questions](../real/AsIfReal/ShiftQuestions.lean),
how much does it cost to promise an answer within a fixed number of
tests?

| Maximum questions allowed | Least possible mean | Questions summed over the policies |
| ---: | ---: | ---: |
| 10 | Impossible | |
| 11 | $225/32 = 7.03125$ | 230,400 |
| 12 | $445/64 = 6.953125$ | 227,840 |
| 13 or more | $111/16 = 6.9375$ | 227,328 |

The [worst-case lower bound](../real/AsIfReal/ShiftQuestions.lean),
[mean lower bounds](../real/AsIfReal/ShiftLayer.lean) and
[matching strategies](../real/AsIfReal/ShiftMean.lean) use the same
question alphabet. A [separate search](../tests/oracle/shift_costs.py)
optimizes over the full table of possible replies. It knows neither
the lower bound nor the form of the strategies.

The prior matters. Each of the [15 active site choices](shift-guards.md)
is an independent fair bit, fixed for the whole experiment. All 32,768
policies have equal weight. The 900 different answer patterns occur
with unequal frequencies. This is a controlled prior for studying test
selection. We have no measurements of how often developers make these
edits. The costs count questions, irrespective of the time to execute
the individual calls.

## Why asking about two sites at once can lose

Let a waiver be a one. In the [two-site example](guard-tests.md), the
available questions are $a$ and $a\land b$. Once we know that $a=0$,
we know the second answer as well. Start with $a$ and the mean cost
on fair bits is $3/2$. Start with $a\land b$ and the mean is $7/4$.
The latter test saves a question on the all-pass input but leaves more
work on the other inputs.

What we need to count is how many individual coordinates **the result
determines**. The all-fail result fixes only $a$. Both other results
fix both coordinates. This gives a mean of $3/2$. The correspondence
between that count and the best mean has a useful general form.

## A bound for any observation

Take finitely many Boolean sites. The required result $f(x)$ may be any
function of the configuration. At $x$, mark any set of $K(x)$ coordinates
that agree across every configuration with the same result. A deterministic
protocol can ask conjunctions of any subsets of the sites. Each question
costs one. Let $C(x)$ be the number asked on the actual path. It must
compute the right result on **every configuration**.

Fix any set $F$ of free sites, draw those bits independently and uniformly,
and set every other bit to zero. Then

$$
\mathbb E\,2^{K(x)-C(x)} \le 1.
$$

[`GuardMean.kraft`](../real/AsIfReal/GuardMean.lean) proves the inequality
using finite sums of natural numbers. It scales both sides by a power of
two to make the exponents nonnegative. The same bound holds for any
mixture of these distributions. This includes independent bits with
probabilities $p_i\le 1/2$ of being one. Put each site into $F$
independently with probability $2p_i$, then flip the free coins.

**Proof idea.** Follow the protocol on one such set $F$.

* A question confined to free bits can split the population. It pays one
  bit of depth, halving the contribution from each child.
* A question touching a forced zero cannot split the population. Pick
  one forced zero $j$ in it. Remove $j$ from the remaining obligations.
  Flipping any other forced bit alone still gives a negative answer.
  So this question can discharge at most one obligation to distinguish
  such a flip.
* At a leaf every remaining marked coordinate is free. Otherwise a
  required flip would be indistinguishable. If the largest remaining
  count on this leaf is $k$, all the configurations there agree on
  those $k$ free bits. The leaf therefore occupies at most $2^{-k}$
  of the population. The [volume proof](../real/AsIfReal/GuardMean.lean)
  injects the leaf times an arbitrary string of $k$ bits into the whole
  cube by overwriting those positions.

The second step is why the bound also charges for a question with
a predetermined answer. The protocol is responsible for configurations
outside the chosen layer too.

The [sharpness study](guard-access.md) characterizes the test families
that meet the mean bound with no cap. It also gives a second lower
bound from changing one input bit. Only the first of these counts
supports the exponential inequality used here.

## The surcharge for a deadline

For a worst-case limit $d$ write $r=(K-d)_+$ and define

$$
g(r) = 2(2^r-1)-r.
$$

The [integer lower bound](../real/AsIfReal/GuardMean.lean) gives

$$
\mathbb E\, C \ \ge\ \mathbb E\,\bigl[K+g((K-d)_+)\bigr].
$$

To see it, put $z=K-C$. On integers, the line through $(-1,1/2)$
and $(0,1)$ lies below $2^z$. For $z\ge r\ge0$ the gap above the line
is at least $g(r)/2$. Thus $2^{K-C}\ge 1+(K-C+g(r))/2$.
Average and use the exponential bound. Removing the deadline leaves
the lower bound $\mathbb E K$. In that case equality requires $C=K$
on every positive-weight input. The line touches only at $-1$ and
zero, and their mean can be zero only if the first never occurs.

### Where the counts come from

In the shift questions, [sites 85 and 101](shift-guards.md) occur
together, as do 160 and 171. Treat each pair as a single conjunction.
We now have thirteen independent variables. Two have probability $1/4$
of passing. The others have probability $1/2$. The
[layer construction](../real/AsIfReal/ShiftLayer.lean) holds one original
member of each pair fixed and applies the general theorem on each of
the four resulting layers. `faithful` checks every query against the
original site masks.

Each variable has a question testing it together with its prerequisites.
If all prerequisites pass, the answer determines that variable. The
[general argument](../real/AsIfReal/GuardMean.lean) uses the fact that
each prerequisite has a test contained in the same prerequisite set.
An ordering alone fails. With tests $a,ab,bc$, both $010$ and $001$
fail all tests. In the first assignment $b$ holds and $c$ still cannot
be inferred. The question $ab$ requires $a$ outside the prerequisites
of $c$.
For the three groups below, test the prerequisites first and ask exactly
one question for each exposed variable.

| Group | Number of exposed variables | Mean |
| --- | --- | ---: |
| Small magnitudes | One for 43. When it passes, four more for 88, 149, the second pair and 90. If 90 also passes, add 153. | $13/4$ |
| Large magnitudes | One for the first pair. When it passes, add 11 and 96. If 96 passes, add 10. If 10 also passes, add 37. | $27/16$ |
| Switches | One each for 87 and 124. | $2$ |

Adding gives $111/16$. Only the upper tail of this count enters the two
surcharges. The [five controlling bits](../real/AsIfReal/ShiftLayer.lean)
give $K=12$ with probability $2/64$ and $K=13$ with probability $1/64$.
Since $g(1)=1$ and $g(2)=4$, a deadline of twelve adds at least $1/64$.
A deadline of eleven adds at least $(2+4)/64$.

### Meeting all three bounds

The [strategies](../real/AsIfReal/ShiftMean.lean) use two ways to shorten
deep paths. In the first group, asking about 43 and 90 together saves a
question when both pass. In the second group, after the first pair
passes, binary search determines the length of the passing prefix
of 96, 10, 37 in two questions.

* **Thirteen** allows us to test prerequisites first throughout.
* **Twelve** starts with the small group in prerequisite order. Use
  binary search in the large group only if both 43 and 90 passed.
* **Eleven** starts with the 85 and 101 pair. If it fails, test the
  small group in prerequisite order. If it passes, use the combined
  question about 43 and 90. Use binary search in the large group
  only when 43 passed.

Every strategy asks both switches. The [earlier minimax tree](../real/AsIfReal/ShiftQuestions.lean)
uses the combined question and binary search whenever the relevant
group is reached. It attains the same worst case. Choosing **when** to
shorten a path makes the difference in mean cost.

## Independent challenges

* [Small cubes](../tests/observations/guard_mean.py) maximize the left
  side of the exponential inequality over all identifying conjunction
  trees for each of 4,140 partitions of the three-site cube and each of
  eight choices of free sites. The [required output](../tools/ci_receipts.py)
  records 4,564 tight cases. A second search checks two limits of the
  theorem against explicit strategies. Both examples have full support.
  With independent one-in-four bits, allowing the extra question
  *are all bits zero?* lowers the minimum mean for full identification
  from $3$ to $166/64$. After a negative reply and two zero bits, the
  third bit is known. Even with only positive questions, fair marginals
  can hide strong dependence. Give each constant word weight 13 and
  each other word weight 1. The minimum becomes $85/32$. Read one bit.
  On zero read both others. On one ask their conjunction first.
* [Finite search](../tests/oracle/shift_costs.py) considers a set of
  remaining answer patterns weighted by how many policies realize each.
  For every question splitting the set, add the two child totals and the
  weight at the node. Depth is one plus the larger child depth. Keep all
  undominated pairs of depth and total. This reaches
  [142,002 sets](../tools/ci_receipts.py) with the observed masks.
  [Tiny cases](../tests/oracle/test_shift_costs.py) compare the search
  to literal tree enumeration and try replacing the policy prior with
  uniform weight per answer pattern.
* [The branch check](../tests/oracle/shift_questions.py) erases the
  terminal values of the Lean protocols and compares all question masks
  and both branches to the [controller](../tests/oracle/shift_plans.py).
  Swapping the initial branches must change each tree. Actual words
  come from the least witnesses in the [census](shift-guards.md).
* [The live driver](../tests/oracle/shift_cases.c) receives one word and
  each requested policy. It checks all 101 calls, compares successful
  outputs, and discloses one bit. The [controller](../tests/oracle/shift_cases.py)
  chooses subsequent words from earlier bits alone. Afterward it checks
  every path against the census, distinguishes all 900 behaviors and
  checks the three costs. The [required report](../tools/ci_receipts.py)
  counts 69,242,368 calls across the three trees.

Use the [run guide](running.md#shift-policies) to reproduce these checks.
The model begins at the masks. Matching the masks and running the
strategies on C are empirical links to that model. Equivalence of the
instrumentation to every possible C execution is outside the claim.

## Relation to earlier work

[Ungar's cutoff result](https://doi.org/10.1002/cpa.3160130105) treats
identifying the entire configuration using group tests. Here even the
required coordinates may depend on the configuration. The sufficient
one-half condition above makes no claim of a sharp distributional cutoff.
[Length-limited Huffman coding](https://web.cs.unlv.edu/larmore/Research/larHir90.pdf)
also trades average length against a depth bound. An arbitrary prefix
split need not correspond to an available input. The claim here is the
exponential bound for the stated conjunction model, its explicit deadline
penalty, and the matching strategies on a measured question alphabet.
