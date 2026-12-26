# When can an adaptive test learn one site per question?

Suppose the only test asks whether **both** edits $a,b$ are allowed.
Exactly one of the four equally likely policies passes. On a pass we
know both bits. On a failure neither bit is fixed. We learn half a site
on average if we count only fixed coordinates, yet every policy needs
one question. Counting how many one-site changes affect the answer
gets this example exactly right.

This distinction arises in the [binary32 study](shift-guards.md).
The mask of an input contains the sites that must be waived for that
test to pass. We have the *available questions* before we know the
policy. We want to identify the answer to **every** question.

There are two useful lower bounds. Their assumptions lead to different
ways of finding optimal strategies. The examples below use independent
fair bits, a fixed policy for the whole run and one bit per test.
Concatenation denotes AND.

| Available tests | Mean fixed coordinates | Mean sensitive coordinates | Best mean with any AND questions | Best mean with only the given tests |
| --- | ---: | ---: | ---: | ---: |
| $a,b,ac,bc$ | $22/8$ | $22/8$ | $22/8$ | $22/8$ |
| $ab$ | $2/4$ | $4/4$ | $4/4$ | $4/4$ |
| $a,ab,bc$ | $16/8$ | $18/8$ | $18/8$ | $18/8$ |
| $ab,ac,bc$ | $12/8$ | $18/8$ | $20/8$ | $21/8$ |

[Fixed-coordinate search](../tests/observations/accessible.py) ·
[Search with additional questions](../tests/observations/positive.py) ·
[Reproduce](running.md#shift-policies)

## Two counts at a policy

Write $F(x)$ for the whole vector of answers. Its **fiber** at $x$
is the set of policies $y$ with $F(y)=F(x)$. Two properties of an
observation are easy to confuse.

* $K(x)$ counts the coordinates on which every policy in the fiber agrees.
  In the [Lean definition](../real/AsIfReal/QuestionFibers.lean), each one
  is an instance of [`Forces`](../AsIf/Semantics/Observation.lean).
* $S(x)$ counts coordinates whose individual flip changes $F(x)$.
  A coordinate fixed by the answer is sensitive. The reverse can fail.
  Failing $ab$ on $01$ leaves both coordinates open, yet changing the
  first bit alone turns failure into success.

If $C$ counts binary conjunction questions, then

$$
  \mathbb E K \le \mathbb E S \le \mathbb E C.
$$

Both inequalities can be strict. $K$ also gives a [different bound](guard-mean.md)
when the worst path is capped or some bits are forced to zero. Substituting
$S$ for $K$ in that exponential inequality fails even for $ab$. The test
costs one and the four sensitivities are $0,1,1,2$, giving
$\mathbb E 2^{S-C}=9/8$.

## When the fixed-coordinate count is sharp

Let the feasible sets be all unions of test masks, including the empty
union. Call such a family **accessible** if every nonempty feasible set
permits a one-site deletion that stays feasible. This is the antimatroid
condition on the sites occurring in the tests. A site of a mask is
**private** if no available proper submask contains it.

The following conditions are equivalent.

1. Every mask has at most one private site.
2. The feasible sets are accessible.
3. Every fiber is a subcube. Any assignment to the unfixed bits gives
   the same result.
4. Some strategy using the given tests achieves $C(x)=K(x)$ for every $x$.
5. Some strategy using positive conjunctions has mean cost $\mathbb E K$.

The equivalence includes uniform weighting and, more generally, any
full-support finite mixture of the [fair layers](guard-mean.md#a-bound-for-any-observation).
For the last condition, even additional conjunctions cannot make up
for a missing site deletion. The pointwise equality asserts what **one**
strategy achieves. Another strategy can be cheaper on particular inputs.

**Read the construction.** A set of already learned sites need not be
feasible. Discard every question with a known zero or no unknown sites.
Choose a smallest remaining mask. Every unknown site in it is private,
since a smaller question about that site would also remain. Thus one
unknown bit remains. Ask the question and learn it. The whole table
determines this bit because it determines all earlier replies. When no
questions remain, all choices of the other bits work.

**Try to break it.** If a mask has two private sites, deleting either
one from that mask gives the same verdict vector. Restoring both changes
it without changing any coordinate fixed by it. The fiber is missing a
point of its enclosing subcube. In a tree for the uniform distribution,
the leaf containing a witness has room for this extra point in the
[volume argument](../real/AsIfReal/GuardMean.lean). The resulting strict
Kraft inequality makes the mean cost strictly larger than $\mathbb E K$.
This last obstruction holds even for arbitrary binary questions.
For a mixture of layers, the uniform layer contributes a strict gap.
Conjunctions give a nonnegative gap on every other layer.

[`GuardAccess`](../real/AsIfReal/GuardAccess.lean) proves the deletion
criterion. [`QuestionFibers.gap`](../real/AsIfReal/QuestionFibers.lean)
proves the strict inequality. [`GuardSharp`](../real/AsIfReal/GuardSharp.lean)
constructs the tree and proves the equivalences. Multiple prerequisites
are allowed. For $a,b,ac,bc$, the test for $c$ is needed when **either**
$a$ or $b$ passes. The feasible sets contain $ac$ and $bc$ but omit
their intersection $c$.

## Change the questions, keep the prior

Can we replace “positive conjunction” with “any binary question” in the
mixture result? Try the verdicts $(a,b,c \land d)$. The last test has two
private sites. Start with unit mass on each of the sixteen configurations.
Add ten units to `0000`. Equivalently, draw four fair bits with probability
$8/13$ and otherwise clamp all four to zero. Every input remains possible.

The first two verdicts fix two coordinates. A positive last verdict fixes
two more. This happens on four inputs of mass one. The mean fixed count
is $(2\cdot26+2\cdot4)/26=60/26$. The [two searches](../tests/observations/positive.py)
give different costs for the same answer.

| Questions allowed | Minimum mean | A strategy |
| --- | --- | --- |
| Any positive conjunction of sites | $78/26$ | Ask the three given questions |
| Any yes-or-no question | $60/26$ | First ask if all three verdicts are zero |

The second strategy gives the all-false reply the code `0`. Among the
other replies, the three with last bit zero get `100`, `101` and `110`.
The four with last bit one get `111` followed by the two leading verdicts.
These prefixes are disjoint. The respective masses are 13, three copies
of 3 and four copies of 1.

**Change the mass.** Write $r\ge3$ for the mass of the all-false reply,
keeping the other seven fixed. Divide the following costs by $r+13$.
For unrestricted questions keep a shortest path to each output. The
eight words are prefix-free, and we can ask for successive bits of
any such code. Removing branches where only one answer occurs leaves
a binary tree with eight leaves and depth at most seven.

The [finite recurrence](../tests/observations/positive.py) tries every
split into nonempty sets of replies. At each node add the mass of that
set to the two child costs. For a fixed depth of the all-false output,
its contribution is just the depth times $r$. Minimize the rest.

| Depth | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum cost of the other replies | 47 | 40 | 37 | 36 | 35 | 36 | 40 |

The unrestricted minimum is $\min(r+47,2r+40)$ for $r\ge3$. The
fixed-coordinate total is $2r+34$. They meet at $r=13$. Above that
point the unrestricted cost is even **lower**.

For conjunctions the optimum stays at three per input. At $r=3$ the
[exhaustive search](../tests/observations/positive.py) gives total 48.
On the all-zero path each of the inputs with just $a$, just $b$, or
just $c,d$ set needs a distinguishing test. A nonempty conjunction
can detect at most one of these three. Each extra unit of mass costs
at least three, and the given strategy achieves it. The [Lean mixture
bound](../real/AsIfReal/GuardSharp.lean) concerns precisely this class
of questions. The numerical prefix calculation is a separate finite test.

## Why sensitivity is a lower bound

Orient each edge where the observation changes from the endpoint with
a one at the flipped coordinate to the endpoint with a zero. At the
first endpoint a successful question must mention that coordinate.
Otherwise the flip preserves every reply along the path. Count each
oriented edge twice to count all sensitive flips.

Follow any protocol. Let $P$ be the union of its successful queries
so far. The population reaching a node is closed under turning ones
outside $P$ to zeros. This operation preserves every success and
cannot turn a failure into a success. Suppose a question adds $m$
fresh sites on a pass. From each passing input, overwrite those $m$
ones arbitrarily. The $2^m$ resulting inputs all reach this node,
and the original passing input is recoverable. Thus the conditional
probability of success is at most $2^{-m}$.

One question can therefore pay for twice the number of newly covered
ones in expectation, since $2m\le 2^m$. Sum over nodes. All changing
edges have been counted at the leaves, proving the lower bound for
**any** deterministic observation. For the full table of conjunctions
the outgoing edges at $x$ correspond exactly to the union $U(x)$ of
its passing masks. Removing a site changes the table exactly when it
breaks such a mask. Thus $\mathbb E S=2\mathbb E |U|$.

[`GuardPositive.sensitivity`](../real/AsIfReal/GuardPositive.lean)
uses the oriented count directly. The proof uses a finite injection
at each node. The test results need not be independent after earlier
questions.

## When the sensitivity bound is sharp

Here the bits are independent and fair and the desired observation is
the **whole verdict table**. Even if we allow any extra AND questions,
the following rule characterizes when the sensitivity bound can be met.
The characterization below is a mathematical argument with a separate
[finite check](../tests/observations/positive.py). The Lean lower bound
ends before this characterization.

Remove empty masks. A question is eligible if it is a remaining singleton
or a remaining pair whose two sites occur together in every remaining
mask that mentions either. Choose any eligible question.

* On a pass, erase its sites from every mask.
* On a failure, drop every mask touching the question.
* Remove empty masks again. Repeat on both branches. An empty family is
  success. A nonempty family with no eligible question is failure.

**Equality holds exactly when both branches always succeed.** A reduced
question stands for an available original input. Removing a site known
to be one leaves its verdict unchanged.

**Sufficiency.** At each step the unread sites remain independent fair
bits. Failed pairs are never separated. Successful queries add one or
two fresh ones to $P$ with probability $1/2$ or $1/4$ respectively.
The expected charge $2m$ times this probability is exactly one.
The final $P$ equals $U$. Every recorded success is a required test,
and every remaining test has either failed or has all its sites in $P$.

**Necessity.** Every visited node must attain its full charge. At a
leaf there can be no extra ones in $P$ outside $U$. A first question
must therefore test one site or two. Consider the policy with just
these sites set. Each must be covered by an available mask inside that
set. This proves eligibility for a singleton. For a pair, consider
the branch on which it fails. Until either site is mentioned again,
the pair is uniform on $00,01,10$, independently of the remaining
sites. At the first such mention a query containing both has zero
chance of success. A query containing just one succeeds with probability
at most $(1/3)2^{-(m-1)}<2^{-m}$. Either choice wastes charge, so the
protocol can never mention either site again on this branch. A required
mask containing just one of them would be impossible to identify. Set
all other sites to one and vary that member. Hence the two must occur
together, and their pair must itself be available. The two children now
reduce to smaller problems of the same form.

**Why no search over ties is needed.** A successful elimination tree
survives fixing arbitrary sites. If a chosen question has a fixed zero,
keep its failure subtree. If all its sites are fixed to one, keep its
success subtree. Otherwise the unfixed part remains eligible. Apply the
same argument recursively. Thus any eligible choice works first. Its
pass child fixes the chosen sites to one and its failure child can be
represented by fixing them all to zero. Only the remaining masks matter.

In $a,ab,bc$, start with $a$. A failure leaves only the pair $bc$.
A pass makes $b$ available on its own. Looking for pairs just once at
the start would miss the first branch. In the triangle $ab,ac,bc$ no
opening is eligible. Asking the extra question $a$ can still improve
the mean, as the [two exact searches](../tests/observations/positive.py)
show.

## Independent checks and prior work

The [checks required by CI](../tools/ci_receipts.py) include every
family on zero through four sites, counting both choices for the
constant empty mask. Among 65,814 families, 30,746 attain the first
bound and 52,018 attain the second. Extra questions improve 5,872
optima. In every tight case the unrestricted search also checks the
entire set of optimal first questions. An extra question may split a
fiber, so that search keeps individual configurations as its states.

The feasible sets and their intervals are classical. See
[Gordon and McMahon](https://webbox.lafayette.edu/~gordong/pubs/intpart.pdf)
on interval partitions and [Gordon](https://webbox.lafayette.edu/~gordong/pubs/exrank.pdf)
on expected antimatroid rank. In the accessible case $|U|$ is the
rank of the set of ones. [Knop, Lovett, McGuire and Yuan](https://arxiv.org/pdf/2010.08994#page=13)
study AND decision trees in relation to communication complexity. Our
questions concern the **mean** cost of identifying a complete test
table, when either lower bound is exact, and which physical tests
realize the corresponding questions. The [shift experiment](shift-guards.md)
checks that last link separately.
