# What is an exact winner worth?

[Method](methodology.md) · [Unit-cost search](index-search.md) · [Lean results](../AsIf/Optimizations/HeadWeighted/Frontier.lean) · [Independent checks](../tests/inference/head_weighted.py)

A decoder needs the first highest score. It has a lower and upper bound
for every row. Computing an exact score might require one block of work
or many. Should it check the current leader, or try to rule out the
other rows first?

Consider three scores, each either 0 or 1, and break ties in favor
of the earlier position. On `000` a certificate must check both rivals.
It can leave the leader unread. On `110` reading just the leader
settles the matter. A policy must choose its first query **before**
it knows which certificate would have been cheaper.

For prices known in advance or hidden throughout the search, the proof
reduces the adaptive problem to a finite game. With $q$ relevant rivals
after an initial stage, at most $q+2$
test inputs suffice. The reduction keeps even the probabilities of the
original random draws. Solving the game gives one cost formula for
known prices, another when prices are hidden in intervals, and a way
to check a proposed budget on the number of random choices.

## The contract

Use the [independent closed integer intervals](index-search.md#information-and-cost)
and the lexicographic ranks $(s_i,-i)$ from the unit-cost problem.
The only observable is the first winning index. There is at least one
row. Asking for row $i$ costs $w_i$ every time, including on a repeated
query. These prices are nonnegative integers in a common unit. Computation
between probes is free. Initially take prices as known.

A certificate is a set of answers forcing the winner on every completion.
Let $K$ be its minimum price on the realized input. A policy draws a sound
adaptive tree from a finite list with rational probabilities. The adversary
chooses the input before the draw. For a positive integer $b$ and a
nondecreasing function $f$ from natural numbers to natural numbers, ask
whether some policy satisfies

$$
b\,(\mathbb E[\mathrm{price}]-K)\le f(K)
$$

**on each input**. A constant allowance bounds the extra price. Taking
$f(k)=ak$ bounds the ratio by $1+a/b$, even requiring zero cost on
instances with a free certificate. [`Fits`](../AsIf/Optimizations/HeadWeighted/Cost.lean)
quantifies over all certificate lists. Monotonicity makes the cheapest
one decisive. Multiplicities in Lean are natural numbers. Expectations
are represented with denominators cleared.

## From an adaptive tree to one action

Let $h$ be the highest-ranked row at the lower endpoints and call its
rank there $L$. Let $U$ be its upper rank. Exclude $h$ when forming the
following two sets.

| Rows | Definition | Notation for cost |
| --- | --- | --- |
| Upper | Upper rank exceeds $U$ | $P$ is their total |
| Middle | Upper rank is strictly between $L$ and $U$ | $q$ rows with total $W$ |
| Leader | $h$ itself | $c=w_h$ |

A row whose upper rank is below $L$ cannot win. Call the upper and
middle rows rivals. A rival answers
**strongly** if its revealed rank beats $L$. All the upper rows need
probing on the all-floor input. They need not all be probed on other
inputs. A single strong reply at the largest upper rank can settle the
winner.

Two kinds of action suffice.

* **Score search** probes in descending upper rank until it knows both
  the winner and its score. This is exact against the stronger certificate
  asking for both. It can overpay for just the index.
* **Survey in order $\pi$** first reads upper rows in descending upper
  rank, then the middle rows in permutation $\pi$. At the first strong
  reply [resume score search](../AsIf/Optimizations/HeadWeighted/Survey.lean)
  with all paid scores fixed. If no reply is strong, return $h$.

For any sound adaptive tree follow its path when all scores are at
their floors. A tree that reads $h$ on that path maps to score search.
A tree that omits $h$ must see every middle rival, since changing just
one to its ceiling can defeat $h$. Map this tree to the order of their
**first visits**. Later answers may change its actual path.

Let $C_j(\pi)$ be the price of the middle prefix through $j$,
including $w_j$. The table gives an available certificate price and
a lower bound on the original tree's **additional** cost on each test.

| Test scores, starting at all floors | Certificate | Mapped to score search | Mapped to survey $\pi$ |
| --- | ---: | ---: | ---: |
| Leave every score alone | $P+W$ | $c$ | 0 |
| Raise only $h$ to its ceiling, when $c\le W$ | $P+c$ | 0 | $W-c$ |
| Raise $h$ and middle row $j$ to their ceilings | $P+c$ | 0 | $C_j(\pi)$ |

To see the last entry, a tree omitting $h$ on the floor path cannot
distinguish the two executions before it reaches $j$. It has to pay
through that row. It must still check $h$ and rule out the upper rows.
The probes through $j$ are additional. Repetitions cannot help.
The [representation theorem](../AsIf/Optimizations/HeadWeighted/Representation.lean)
extracts the same action for **all** nonnegative price vectors.

## Why the table is sufficient too

An arbitrary input might have many strong replies or an intermediate
score for $h$. Fix that input and any valid index certificate of price
$k$. Either every action already costs at most $k$, or **one** row of
the table has certificate price at most $k$ and bounds the excess of
**every** action from above. This second use of the table is the
[cover theorem](../AsIf/Optimizations/HeadWeighted/Game.lean).

* If the certificate omits the winner, it is defending the floor of
  $h$. Every rival must have been read. Every survey fits its price
  and score search adds at most $c$.
* With the winner in the certificate, score search fits the price.
  Each upper probe through a first strong reply is compulsory. At
  that reply the new lower leader has a known score, so residual score
  search is optimal even for the index alone.
* If every upper reply is weak, each upper ceiling could still beat
  the actual winner without that observation. A certificate containing
  the winner must also contain $h$, either as winner or to rule out
  its ceiling. Hence $k\ge P+c$. If every middle reply is weak too,
  a survey can pay $W$ in place of the leader query.
* If some middle reply is strong, choose **one** such $j$ before seeing
  the random draw. A survey reaches a strong reply no later than $j$.
  The original certificate still works on the remaining problem with
  the revealed scores fixed. The survey's excess is at most $C_j(\pi)$.

Maximizing the loss over inputs separately for each draw would let the
adversary see the random choice. With two binary rows of unit price the
costs of search and survey are $(2,1)$ on `00` and $(1,2)$ on `11`.
A fair coin costs $3/2$ in the worst case. Giving each draw its own
worst input charges 2. The
[fixed-draw theorem](../AsIf/Optimizations/HeadWeighted/Support.lean)
says the inequalities from this table are jointly necessary and
sufficient, even for a prescribed list of draw multiplicities and
several simultaneous budgets. The tree recovered from the game need
not duplicate the price on every original input.

## Solving the game

Suppose $c,W>0$. Let $d$ be the best worst-case expected prefix price
of a randomized survey, and $D$ include the all-weak case.

$$
d=\frac{W^2+\sum_{j} w_j^2}{2W},
\qquad D=\max\{W-c,d\}.
$$

In any order $\sum_j w_j C_j(\pi)=Wd$. Each unordered pair of distinct
rows contributes the product of its prices exactly once, even if the
prices are equal. Thus the largest expected prefix
price is at least $d$. To attain it, take any cyclic order and start
at $j$ with probability $w_j/W$. Going to the next position adds its
price, except that starting there saves a full cycle. These changes
cancel in expectation. Every target has expected prefix cost $d$.
[The rotation proof](../AsIf/Optimizations/HeadWeighted/Rotation.lean)
and [weighted lower bound](../AsIf/Optimizations/HeadWeighted/Budget.lean)
also handle individual zero prices.

Write $\alpha$ for the probability assigned to score search. With
the remaining mass free to distribute among survey orders, a feasible
policy at this $\alpha$ exists exactly when

$$
\alpha b c\le f(P+W),\qquad
(1-\alpha)bD\le f(P+c).
$$

An admissible $\alpha$ exists exactly when

$$
b c D\le D f(P+W)+c f(P+c).
$$

[The implementation](../AsIf/Optimizations/HeadWeighted/Mixture.lean)
uses weights proportional to $D f(P+W)$ for score search and
$c f(P+c)$ for the survey mixture. If $W=0$ it uses one survey.
If $c=0$ score search suffices. With both zero either is exact.
This gives the following [sharp bounds](../AsIf/Optimizations/HeadWeighted/Frontier.lean)
for $c,W>0$.

| Objective | Minimum over all sound policies |
| --- | --- |
| Worst-case ratio | $1+cD/(D(P+W)+c(P+c))$ |
| Worst-case expected extra price | $cD/(c+D)$ |

Setting every price to one recovers the [fixed-box unit-cost bound](index-search.md#sharpen-the-bound-for-a-given-box).
Setting $c=4$, $P=0$ and $(w_1,w_2)=(1,1)$ gives $D=3/2$ and optimal
relative excess $6/19$. Here the probability of score search is $3/19$
and each survey has probability $8/19$. This example changes if there
are only two random choices.

## A budget on random choices

Preserving the exact list of draw probabilities is stronger than preserving
an optimum in expectation. For example, a fixed number of random bits
restricts which probabilities are available. The table above is a
necessary and sufficient feasibility test for any such list. It asks
whether **some** policy with these weights meets the bound. Running
arbitrary code on just those test inputs would not suffice. A program
can pay for a redundant query on any other branch of its tree.

If only the **number** of trees is restricted, there are two ways
to spend it. Assume $q\ge1$ and all prices positive in this section.
With no middle rows, one survey already suffices.
The [finite checker](../tests/inference/head_weighted_support.py)
tests the optimization on small instances. The permutation minimizations
in this section are separate from the Lean proof of the reduction.

Let $T_s$ minimize the maximum expected $C_j$ over distributions
supported on at most $s$ orders. Put $D_s=\max(W-c,T_s)$.
For $t\ge2$ trees the optimal **relative excess** above one is

$$
\min\left\{\frac{D_t}{P+c},\
\frac{c D_{t-1}}{(P+W)D_{t-1}+c(P+c)}\right\}.
$$

The first term spends every choice on surveys. The second reserves one
for score search and balances the two constraints as before. All trees
mapped to score search can share one choice. Any remaining choices give
at most $t-1$ middle orders. With one tree, compare $c/(P+W)$ with
$W/(P+c)$. These finite minimizations admit rational probabilities since
each fixed collection of orders gives a bounded linear optimization with
rational data.

In the preceding example, two surveys give excess $3/8$ while one
survey plus score search gives $2/5$. Reserving a place for the leader
would be a mistake. For middle prices $(1,1,2)$, replacing two survey
orders by three lowers the prefix optimum from $14/5$ to $11/4$.
With $P=12$ and three total choices the two branches of the formula
cross at $c=44$. The checker compares both neighboring integer prices
as well as the equality case to an enumeration of adaptive trees.

### When do two survey orders suffice?

Suppose every middle price is positive and $q\ge2$. Attaining $d$
requires equal expected prefix costs at every position because their
price-weighted mean is already $d$. If two positions occur in the same
order in both surveys their expected prefix costs differ strictly.
The surveys must therefore reverse one another.

For successive prices $x,y$ in the first order, used with probability
$\lambda$, equal costs require $\lambda y=(1-\lambda)x$. Thus two
orders attain $d$ exactly when the prices can be arranged in a geometric
progression. The reverse pair then equalizes every position. This is a
statement about attaining **the prefix value**. When $W-c>d$ the
unsuccessful survey can conceal a worse prefix value.

### Why the unrestricted support bound is sharp

The construction uses at most $q+1$ trees. On the binary score box with
leader price 14 and middle prices $(1,2,3,8)$, all five are necessary
to attain the optimal ratio, or to attain the optimal additive bound.
Here $c=W$, so an optimal policy needs both branches, and its surveys
must equalize every prefix cost. An [exact elimination check](../tests/inference/head_weighted.py)
examines all 2,024 triples of the 24 orders. No triple's prefix vectors
even span the all-ones vector.

The following general argument is on paper. For $q\ge2$, set
$B=q!\,(q-1)!+1$ and choose prices $w_i=B^{q^i}$ for $0\le i<q$.
Take all intervals $[0,1]$, the first row as leader and $c=W$. Write
$A_\pi w$ for the vector of completion prices in permutation $\pi$.
Each $A_\pi$ is a zero-one matrix with
$A_\pi+A_\pi^\mathsf{T}=I+\mathbf1\mathbf1^\mathsf{T}$.

1. Fix $r<q$ orders. Every nonzero polynomial minor of the augmented
   matrix $[A_1w,\ldots,A_rw,\mathbf1]$ stays nonzero at these prices.
   Its degree is at most $q-1$. For each determinant term the linear
   factors can supply any one monomial in at most $(q-1)!$ ways.
   Thus each integer coefficient has absolute value below $B$. Distinct
   monomials produce distinct powers of $B$ by base-$q$ representation.
   Divide by the lowest power present and reduce modulo $B$.
2. Suppose the order columns span $\mathbf1$ there. Their rank $s$
   is then also the maximum possible augmented rank, by step 1. Choose
   a nonzero $v$ orthogonal to the columns, hence to $\mathbf1$.
   For small nonzero $\epsilon$, put $w'=w+\epsilon v$. All prices
   remain positive and a nonzero $s$-minor of the order columns remains
   nonzero. Hence the order columns still span $\mathbf1$.
3. Take a combination $Q=\sum_i t_i A_i$ with $Qw'=\mathbf1$.
   Orthogonality gives $v^\mathsf{T}Qw=v^\mathsf{T}Qw'=0$, hence
   $v^\mathsf{T}Qv=0$. But for any vector $z$,
   $2z^\mathsf{T}Qz=(\sum_i t_i)(\|z\|^2+(\sum_j z_j)^2)$.
   At $w'$ the left side is positive. It must be positive at $v$ too,
   a contradiction.

So fewer than $q$ orders cannot equalize the completion costs. The
additional score action is necessary for either optimum as in the
five-row example.

The middle prices need not be far apart. For each set of $q-1$ orders
pick one nonzero augmented minor of order one higher than the maximum
rank of the order columns. The argument above proves such a minor
exists. Their product is a nonzero polynomial of finite degree $m$.
It cannot vanish on a full grid with $m+1$ choices per coordinate, by
successive univariate interpolation. Take the same $m+1$ consecutive
positive integers on every axis and move the start arbitrarily high.
Some tuple in the grid still requires all $q$ orders although the ratio
of largest to smallest middle price approaches one. This existence
argument gives no useful lower bound on the cost of saving one draw.

## Hidden prices

Suppose the implementation knows only interval endpoints for each
price. A policy sees only scores, even after paying. It must work for
the **entire product** of the score and price intervals. The same
unseen price is charged on a repeat. A certificate is still priced at
the actual costs.

[Two price vectors](../AsIf/Optimizations/HeadWeighted/Prices.lean)
suffice to solve the game. For the floor test use the most expensive
leader and the cheapest other rows. For all raised tests use expensive
middle rows and cheap prices elsewhere. The floor test then maximizes
the extra leader charge and minimizes its allowed budget. The raised
tests maximize every survey charge and minimize their budget. This
works because the extracted order is independent of prices. It does
**not** say that testing those vertices suffices for an arbitrary
implementation. A strategy could waste probes on an irrelevant row.

Write $P_-$ for the minimum total upper price, $W_-,W_+$ for the
minimum and maximum total middle prices and $c_-,c_+$ for the leader
endpoints. Compute $d_+$ with all middle prices at their maxima.
Put $D_+=\max(W_+-c_-,d_+)$. With $c_+,W_+>0$ the
[exact criterion](../AsIf/Optimizations/HeadWeighted/Frontier.lean) is

$$
b c_+ D_+ \le D_+ f(P_-+W_-)+ c_+ f(P_-+c_-).
$$

The [fixed-draw version](../AsIf/Optimizations/HeadWeighted/Robust.lean)
keeps the same two price assignments and checks the table directly.
Free certificates can make **every finite ratio impossible**. On two
binary scores with prices in $[0,1]$, a first query to either position
can cost one on an input with a free certificate for the other position.

## What if a probe discloses its price?

Go back to the three binary scores. Give each price the two possibilities
1 and 2. With prices hidden throughout, $D_+=3$. The best relative excess
is $3/4$, attained with draw weights $(6,1,1)$ for score search and the
two surveys. Only two trees give $4/5$ at best. The optimal constant
extra price is $6/5$, attained with $(3,1,1)$.

Now let a probe reveal its own price together with its score. A survey
can stop early after an expensive weak reply, switch to score search
and reuse the answer. With weights $(5,1,1)$ this lowers the relative
excess to [exactly $5/7$](../AsIf/Optimizations/HeadWeighted/Feedback/Ratio.lean).
The [finite check](../tests/inference/head_robust.py)
enumerates those scores and prices and optimizes an independent lower
bound over trees that can use every disclosed price.

For a **constant** extra price, disclosure gives no advantage, even
if we fix the draw weights. The [proof](../AsIf/Optimizations/HeadWeighted/Feedback/Core.lean)
uses a price rule local to each returned score. Make the middle rows
expensive throughout. Charge the high leader price at its floor and the
low price when raised. Every score vector induces one legal price
vector for all draws. Simulating this rule gives an ordinary score tree
with the same trace. The floor charge still uses the most expensive
leader. Changing the middle prices on the floor no longer matters
because the budget is independent of the certificate price. This last
step would fail for a relative guarantee.

### What the paid price tells the policy

Suppose $q>0$, there are **no upper rows**, and every price ranges
over the integers $1,\ldots,R$. Set

$$
D_{\rm paid}=\max\{q-1,R+(q-1)/2\},\qquad
D_{\rm hidden}=\max\{qR-1,R(q+1)/2\}.
$$

The optimal ratio in each case is $1+RD/(R+qD)$ with the corresponding
$D$. The [paid-price policy](../AsIf/Optimizations/HeadWeighted/Feedback/Ratio.lean)
uses weights $2qD,R,R$ on score search and two opposite surveys.
[Resume score search](../AsIf/Optimizations/HeadWeighted/Feedback/Survey.lean)
on a strong reply, or on a price above one while rivals remain.

To see the [lower bound](../AsIf/Optimizations/HeadWeighted/Feedback/Lower.lean),
use three tests. At all floors, make the leader cost $R$ and the rivals
cost one. A draw reading $h$ pays at least $R$ extra against a certificate
of price $q$. For draws omitting $h$, raise it to its ceiling and price
it at one. Leaving the rivals alone forces at least $q-1$ extra. Raising
one rival and pricing it at $R$, uniformly over its identity, forces
at least $R+(q-1)/2$ extra on average. All earlier replies match the low
path, including the prices. Balancing the two types of draw gives the
bound.

For the upper bound, if the certificate reads the winner, score search
fits its price. In opposite surveys, prefixes through any one strong
or expensive answer have at most $q-1$ earlier unit charges in total,
and at most two charges of $R$ at the stop. If there is no such answer,
each survey spends $q$ against at least one. If the certificate omits
the winner, its price is at least $q$. At equality no paid reply causes
an early exit. Otherwise its price is at least $q+1$, enough for the
possible extra leader charge since $D_{\rm paid}\ge R$.

With three rivals and prices 1 or 2, the [independent oracle](../tests/inference/head_feedback.py)
gives $17/11$ with feedback and $27/17$ with prices hidden. Keeping
the feedback weights $(9,1,1)$ but ignoring prices can cost $19/11$
on scores `1001`. On `1000` the ratio rises to $21/11$, the worst
case for these weights on this binary box. In both examples the prices
are $(1,2,2,2)$. In the second, score search costs one and each survey
costs six. The optimum with prices hidden retunes the weights to $(15,1,1)$.
The integer spacing also matters to this stopping rule. On three binary
rows, all scores zero and prices $(5,5,4)$, normalize by four. Using
$R=5/4$ in the same rule would spend $1014/76$ in original units
against a budget of $999/76$. This refutes that extension of the policy.
The [price menu argument](price-feedback.md) gives a different stopping
rule that preserves the ratio. It explains why two rivals at these prices
need five trees and why no finite lottery attains the infimum when every
rational price in the interval is available.

## Earlier work and scope

[Chaplick et al., Proposition 5 and Lemma 6](https://arxiv.org/pdf/2010.03517#page=11)
give the two certificate alternatives and describe adaptive continuation
in the problem of finding a minimum under uncertainty. Their stochastic
objective assumes known independent distributions. [Bampis et al.,
Theorems 4.2–4.3](https://arxiv.org/pdf/2107.00572#page=14)
also analyze [expected query cost under independent laws](index-distributions.md). The
[unit-cost discussion](index-search.md#reproduce-and-compare) compares
the competitive bounds for a cycle. For a preprocessed cycle,
[Mathwieser and Çela, Theorem 4](https://doi.org/10.1002/net.22204)
give $1+cW/(W^2+c^2)$, which is also our two-tree balance at $P=0$.
Their strategy queries a whole neighborhood on one branch. Our
prefix analysis permits earlier exits and more survey orders.

The prefix subproblem is an established search game.
[Condon et al., §4.3](https://www.cs.ubc.ca/~condon/papers/pipelinedfilter.pdf#page=31)
solve the total-cost version. [Bui, Lidbetter and Lin, Theorem 4](https://arxiv.org/pdf/2306.10908#page=7)
give the prefix value and cyclic policy. Their
[example following Corollary 17](https://arxiv.org/pdf/2306.10908#page=18)
also uses three geometrically related search times. Here the additional
question is which search game represents a given **winner certificate**
and which constraints survive limits on the draw, uncertain prices or
feedback. We make no priority claim.

## Reproduce and challenge

Run `make observations` in the [pinned environment](running.md#setup).
The [first checker](../tests/inference/head_weighted.py) minimizes over
probe sets hitting every conflicting completion. A separate recursion
minimizes expected cost over all sound adaptive trees for a proposed
adversarial distribution. Even an input of zero mass constrains when a
tree may stop. The [support checker](../tests/inference/head_weighted_support.py)
solves small mixtures by intersecting affine constraints. The
[hidden-price checker](../tests/inference/head_robust.py) prices the
same probe traces under different vectors. The
[feedback checker](../tests/inference/head_feedback.py) permits branching
on an already paid price and rejects paths that use a hidden reply. The
[trace reader](../tests/observations/trace_queries.py) reconstructs
the actual orders and charges emitted by Lean, including zero prices
and a step allowance.

Try selecting the cheapest tree after reading the prices, or discarding
a rival with zero adversary mass. Both change the information available
to the policy. For the difference between a certificate price and a
hardware timing see the [archived row analysis](index-search.md#what-the-saved-runs-tell-us).
