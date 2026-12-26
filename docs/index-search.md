# The price of finding just the winning index

[Method](methodology.md) · [Exact vocabulary search](exact-head.md) · [Unequal prices](weighted-index.md) · [Claims](claim-register.md#exact-queries-under-a-work-budget)

Suppose a decoder knows closed integer bounds for each logit and can ask
for any exact score. How many rows must it read to identify the first
maximum? Returning the winning score too makes the certificate easier
to find. Dropping that output can make the **shortest certificate**
impossible to find without spending an extra probe.

Consider two scores in $[0,2]$. On $(2,0)$, reading either score alone
suffices. If you learn the first score is 2, the second cannot win.
If you learn the second is 0, the first cannot lose the tie. Neither
position is individually necessary. Yet reading nothing is wrong on
$(0,1)$. Changing coordinates one at a time misses the objection.

## Information and cost

There are $n>0$ rows. The only initial information is an independent
interval $[l_i,u_i]$ for each integer score $s_i$. Compare ranks
$(s_i,-i)$ lexicographically, so smaller indices win ties. A probe
reveals one exact score at unit cost. Arithmetic, ordering the endpoints
and constructing a decision tree are free. The strategy must return the
right index on every vector in the box. A deterministic tree can choose
the next query based on earlier answers. A randomized policy picks one
such tree before seeing the answers, with finite support and rational
probabilities. Its adversary chooses an input without seeing the draw.

A certificate is a list of probed positions whose answers force the winner
on every completion. Let $K(s)$ be the length of a shortest certificate
on the realized input. This is a benchmark with hindsight. We seek the
smallest $r$ such that expected work is at most $rK(s)$ on **every** input.
A free certificate requires a free decision. We never divide by zero.

## Exactly two alternatives for a certificate

Let $w$ win on $s$. Let $T(a)$ consist of the other rows whose upper ranks
beat $(a,-w)$. Every valid certificate contains at least one of these lists.

* **Read the winner.** Read $w$ and all of $T(s_w)$.
* **Defend the winner's floor.** Read $T(l_w)$. This works only when
  every actual rival loses to $(l_w,-w)$.

Both tests follow by minimizing the unobserved winner and maximizing
every unobserved rival. Independence makes this a legal completion. The
[certificate proof](../AsIf/Optimizations/HeadRivals.lean) establishes the
converse and constructs a shortest list. A certificate that omits its
winner is possible only for the leader $h$ at the lower endpoints.

[Ordinary score search](../AsIf/Optimizations/HeadAdaptive.lean) probes
the largest remaining upper rank until its score is known. It returns
both index and score using exactly the necessary probes. Appending the
winning index to an index certificate always certifies the score as well.
Thus [at most one extra probe](../AsIf/Optimizations/HeadIndex.lean)
can separate the two optima.

## Count the rivals

Write $L=(l_h,-h)$ and $U=(u_h,-h)$. A rival is a row other than $h$
whose upper rank beats $L$. Let $m$ be the number of rivals.
With none, return $h$ without probing. Otherwise define

$$
d(m)=\max\{2(m-1),m+1\}.
$$

Across all boxes with the same $m>0$, the **sharp worst-case ratio** is

$$
1 + \frac{d(m)}{m\,d(m)+2}.
$$

For example the ratios for one, two and three rivals are $3/2$, $11/8$
and $9/7$. [The policy](../AsIf/Optimizations/HeadPolicy.lean) mixes
ordinary score search, with weight $m\,d(m)$, and two surveys with weight
one each. A [survey](../AsIf/Optimizations/HeadSurvey.lean) reads rivals
until one beats $L$. If there is none, $h$ wins. Otherwise check if the
challenger settles the result alone, then probe $h$ and check again,
then finish with the remaining rivals if necessary. When $h$ also has
the best upper rank the surveys use opposite orders. Otherwise both try
the best upper rank first.

[The lower bound](../AsIf/Optimizations/HeadWorst.lean) already holds
on $[0,2]^{m+1}$. The all-zero input has a certificate of length $m$.
The high inputs have the leader at 2 with a certificate of length one.
For one or two rivals, raise one rival to 1 on each high input. For
three or more leave the rivals at zero. A tree that reads the leader
on the low input makes an unnecessary probe there. A tree that avoids
it incurs excess work on the high inputs. Adding these inequalities
**before** choosing a hard realization handles randomized policies.

## Sharpen the bound for a given box

Split the rivals into $p$ whose upper rank beats $U$ and $q=m-p$ whose
upper rank lies between $L$ and $U$. The endpoints include the tie rule.
An upper rank that ties in value can still beat $U$ by index.

If $q=0$, a deterministic strategy is optimal on every input. Otherwise
the ratio for this box is

$$
1 + \frac{d(q)}{m\,d(q)+2(p+1)}.
$$

The [proof for a given box](../AsIf/Optimizations/HeadMinimax.lean)
uses only the ranks above. The [finite decision-tree oracle](../tests/inference/head_queries.py)
checks it by enumerating certificate subsets and optimizing over query
choices on small boxes. Its checks include the case of a fixed
row zero at 0 with other rows in $[0,1]$. In that box one can simply read
the remaining rows in order until the first 1. The worst-box formula
alone would miss this opportunity.

**Construction.** Start the two surveys by probing the $p$ higher upper
bounds in descending rank. While the best upper row differs from the
lower leader, every valid certificate must include it. If its value
beats $L$, the new lower leader has a fixed score. Continue by ordinary
score search. Otherwise collapse its interval and continue. If all
$p$ probes lose to $L$, survey the remaining $q$ rivals in opposite
orders. Mix ordinary score search with weight $m\,d(q)$ and each survey
with weight $p+1$.

**Why the weights matter.** Omitting the winner requires at least
$m$ probes and both surveys are then optimal. If the certificate includes
the winner, ordinary score search has no excess. The surveys together
spend at most $d(q)$ extra probes, and any such excess occurs only when
the certificate already costs at least $p+1$. Multiplying out gives the
bound above.

**Challenge the lower bound.** Set all scores to their floors, then
compare with scores where the leader is at its upper endpoint and the
$p$ higher rivals still lose. For $q=1,2$ also put a different one of
the $q$ rivals at its upper endpoint in each high example, repeating
the only one if $q=1$. For $q\ge 3$ leave those rivals at their floors.
On the low input all $m$ rivals are necessary. On a high input a
certificate of size $p+1$ always works. If the low path avoids the
leader, the high paths either reproduce that path or have to discover
a raised rival and then inspect the leader. With two rivals, at least
one high path must inspect the other rival first. This is the reason
for the two expressions inside the maximum.

## How much randomness is needed?

More generally allow $f(k)/b$ extra probes on an input with certificate
size $k$. Take $b$ a positive integer and $f$ nondecreasing and natural
valued. A constant $f$ bounds additive overhead. A multiple of $k$ gives
a relative bound. For $q>0$ let $F=f(p+q)$ and $G=f(p+1)$.

| Number of trees with positive mass | Necessary and sufficient |
| --- | --- |
| [One](../AsIf/Optimizations/HeadSupport.lean) | $b\le F$ |
| [At most two](../AsIf/Optimizations/HeadSupport.lean) | $bq\le qF+G$ |
| [At most three, or unrestricted](../AsIf/Optimizations/HeadMinimax.lean) | $b\,d(q)\le d(q)F+2G$ |

On the low input a deterministic tree that reads $h$ spends one extra
probe. A tree avoiding it has a last rival. Raise that rival and $h$
together. The tree has to finish its entire survey and still read $h$,
costing $q$ extra. With two trees that make different choices on the
low input, the adversary can force those full losses on the respective
trees. Two opposite surveys can share the loss across the high inputs.
This is how the third tree helps. The [frontier checker](../tests/inference/head_frontier.py)
compares all pairs of undominated cost vectors on small boxes.

The monotonicity condition matters. On the binary cube with $q=3$,
allow $79/96$, $2/96$, $64/96$ and zero extra probes for certificates
of length one through four respectively. The total allowed cost still
increases with length. The [support check](../tests/inference/head_support.py)
finds a mixture of four trees and rules out every smaller support by
enumerating cost vectors and solving the tight equations over the
rationals. It also tests a separate restriction where each probability
must be a multiple of a fixed ticket size. These are finite checks.

## Can a minimax policy still waste work?

Yes. Once a rival beats $L$, the leader at the updated lower bounds has
a known score. [Resume ordinary search](../AsIf/Optimizations/HeadResume.lean)
on the remaining uncertainty, retaining every previous answer. This
preserves the guarantee and can strictly improve a path. With floors all
zero, ceilings $(2,1,2,1)$ and scores $(1,0,1,0)$, the forward survey
reads rows $1,2,0$. The reverse reads $3,2,0$. Each used to probe one
more row even though neither remaining ceiling could beat row zero in
a tie. [The expected cost](../AsIf/Optimizations/HeadResume.lean)
falls from $32/14$ to $30/14$.

There is a stronger guarantee for the [resumed mixture](../AsIf/Optimizations/HeadResumeMix.lean).
Every sound policy that costs no more on every input has **exactly
the same expected cost on every input**. This is Pareto optimality.
It holds for [an entire family](../AsIf/Optimizations/HeadSurveys/Policy.lean).
Handle higher rivals first as above. If a middle contest remains, either
start with $h$ or survey to the first strong answer, resuming ordinary
search at that point. A survey can [change order](../AsIf/Optimizations/HeadSurveys/Instances.lean)
after any weak reply. It must exhaust the rivals if all replies are weak.
Mix these policies with any fixed weights.

The proof compares a would-be improvement against a whole family of
inputs. Fix weak replies and put $h$ at its floor. Now raise $h$ to
its peak and make any nonempty subset of rivals strong. Each tree
omitting $h$ on the low input follows the same order until its first
hit. [Summing the prefix lengths](../AsIf/Optimizations/HeadSurveys/Cube.lean)
over all subsets gives the same total in every order. A competitor
cannot omit $h$ more often on the low input without spending more
somewhere on the raised inputs. Equality forces the same mean length
on every subset. Recovering **which** rows are in the prefix takes a
[second argument](../AsIf/Optimizations/HeadSurveys/Sweep.lean) in
descending order of ceiling. Only raise rivals that can give a strong
reply no higher than the ceiling under study. The restriction keeps
the test feasible even when a tie is the only way to win.

These guarantees concern unit-cost probes on a Cartesian box. With
[unequal prices](weighted-index.md) there are boxes where an optimal
relative guarantee needs more than two survey orders. With a
[distribution on inputs](index-distributions.md), the best expected
cost depends on which correlations the policy can exploit.

## What the saved runs tell us

| Evidence | With the winning score | Index alone | What was measured |
| --- | ---: | ---: | --- |
| [Qwen3-8B summaries](../tests/inference/head_query_records.py), 16 inputs | 66 | 64 | Minimum probes inferred from recorded searches |
| [Archived readout scores](../benchmarks/readout_evidence.py), 74 distinct rows | 142 | 136 | Minimum probes after artificially hiding the bottom 16 rank bits |

The [Qwen driver](../tests/inference/qwen/adaptive.py) recorded $h$ and
compared its path with the [descending upper-rank
schedule](../tests/inference/qwen/compare_projection.py). All saved paths
include $h$. Thus $h$ was uncertain and its zero-based position gives
$p$. The uniform count includes $h$ and all $m$ rivals. Six summaries
give a tighter worst-case guarantee using the split. For
`held-split-3`, $p=1$ and $q=3$, so the ratio falls from $16/13$ to $6/5$.
These ratios describe possible inputs to the box. They are distinct from
the two saved probes across the 16 realized inputs.

The two free Qwen decisions are `sequence-base-1` and `sequence-sdpa-1`.
The public records do not contain all original Qwen interval arrays.
The [reader](../tests/inference/head_query_records.py) binds and
cross-checks the summaries and rejects insufficient counts. The second
experiment constructs new independent bounds around existing score words.
Neither experiment times an implementation or establishes that the
adversarial vectors can arise from the underlying model.

Two checks change how to interpret the readout result.

* **Which positions benefit?** At 16 hidden bits, all six free decisions
  occur at the first position. On the 68 final positions, both objectives
  need 136 probes in total. At 12 bits, 32 final decisions are free.
  [Changing the bucket width](../tests/inference/head_query_records.py)
  changes what the policy is given for free.
* **Did the true input belong to the box?** For each prompt take the
  coordinatewise extrema of its two plain final rows. Predict the winner
  from one rival on the remaining final rows. For `[xd`, this predicts
  all 62 winners correctly. **None of the 62 vectors is enclosed.**
  Even the probed score falls outside its interval on six rows. Both
  other finals for `."l` have correct predictions and invalid boxes too.
  [Checking every score](../tests/inference/head_query_records.py)
  catches what the winner test misses. An empirical envelope needs a
  separate containment argument before it can justify skipping work.


## Reproduce and compare

Run `make observations`. [The exhaustive checker](../tests/inference/head_queries.py)
examines every closed integer interval and realization on $\{-1,0,1\}$
for one through five positions. It groups indistinguishable completions
for every subset of probes, checks adaptivity, and solves small decision
trees independently. [The Lean driver](../tests/observations/Run.lean)
and [reader](../tests/observations/check.py) compare executable traces as
well as winners. Finite checks do not extend an argument beyond its stated
domain.

[Gupta, Sabharwal and Sen, Sections 6–7](https://arxiv.org/abs/1108.5525)
study selection under updates, including tie conventions and the additive
one-query phenomenon. [Erlebach et al.](https://arxiv.org/abs/2101.05032)
distinguish finding an element from also reporting its value. A maximum
on one cycle also decides which edge to drop from a spanning tree.
[Mathwieser and Çela](https://doi.org/10.1002/net.22204) give a randomized
algorithm for cycles under their uncertainty assumptions. Its bound for
one unit-cost distinguished edge and $m$ unit-cost neighbors is
$1+m/(1+m^2)$. Subtracting the [worst-box ratio](#count-the-rivals)
at that specialization gives

$$
\frac{2m-d(m)}{(m^2+1)(m\,d(m)+2)}.
$$

The gap is zero for one rival, $1/40$ for two, $1/70$ for three
and $1/9191$ for ten. The formulas get close quickly. Knowing the box
can matter more, since some boxes admit ratio one. This comparison
concerns guarantees on probe counts. [Work on more general spanning
trees](https://arxiv.org/abs/2611.29623) also gives a $3/2$ guarantee
for unit costs. Our comparisons fix the tie order, box, probe costs
and observed output. Priority for the sharper formulas remains open.
