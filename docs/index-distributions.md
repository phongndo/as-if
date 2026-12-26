# When correlations change the cost of a certificate

[Unit-cost search](index-search.md) · [Weighted search](weighted-index.md) · [Lean calculation](../AsIf/Optimizations/HeadDistribution.lean) · [Independent checks](../tests/inference/head_star.py)

Consider a collection of unknown values. You can pay to reveal a value
and want to name one that is smallest. Suppose you know their probability
law. Does it help to know whether one variable is high **when a rival is
low**? For two simple policies the answer changes at an exact conditional
probability. An additional early exit removes the dependence on that
probability when there are at least three rivals.

This is a result about a reduced single hyperedge in the query model of
[Bampis et al., §4.2](https://arxiv.org/pdf/2107.00572#page=14). We
use $q$ for the number of rivals, excluding the distinguished vertex.
We compare **expected cost divided by expected minimum certificate
size**. Changing to an expectation of ratios, or allowing a policy to
guess correctly almost surely, would change the problem.

## Setting

Each value $v_i$ lies in a bounded open interval $(l_i,u_i)$. There is
a distinguished interval $h$ and $q\ge2$ rivals with
$l_h\le l_j<u_h\le u_j$. No disjoint intervals pad the count. The
upper bounds below allow equality at the outer endpoints. For all
sharpness constructions we take strict inequalities there. Each probe
reveals one value at unit cost. The policy may choose the next probe
after seeing previous replies. It must give a minimizing label on
**every** completion in the box. A fixed order can break ties. For
the expectations use absolutely continuous laws. We distinguish
independent draws from joint laws and allow the algorithm to know
the law exactly.

Let $w=\min_i v_i$ and $N=\{i:l_i<w\}$. Use two events.

* $F$ means every rival is weak, with $v_j\ge u_h$.
* $H$ means $v_h>\max_{j\ne h} l_j$.

The two minimal covers of the auxiliary star in
[BestVC](https://arxiv.org/pdf/2107.00572#page=13) give two policies.

| Policy | Probes on this realization |
| --- | --- |
| $A$, start with $h$ and continue by increasing lower endpoint | Exactly the indices in $N$ |
| $B$, read every rival, then $h$ if needed | $q+\mathbf{1}_{\neg F}$ |

The **shortest certificate** has size $K=|N|$ off $F$ and
$K=\min(q,|N|)$ on $F$. With the winner known, every other member
of $N$ could beat it if left unread. An unread winning rival could
be raised above $v_h$. To leave $h$ unread as winner, one must
observe all rivals and each must be weak. Those observations suffice
because $v_h<u_h$. Consequently $A$ spends exactly one extra probe
on $H\cap F$ and is optimal elsewhere.

## Sharp product-law guarantee

Write $k=\mathbb E K$, $t=\Pr(H\cap F)$, $d=\Pr(\neg F)$ and
$v=\Pr(H\cap\neg F)$. Let $r$ be the number of rivals sharing the
**least** rival lower endpoint. On $H\cap\neg F$ the value $w$ exceeds
this endpoint, so $h$ and at least those $r$ rivals must be read.
With $a=\mathbb E A$ and $b=\mathbb E B$ we obtain

$$
a=k+t,\qquad b=q+d,\qquad k\ge1+(q-1)t+rv.
$$

Choose the lower of the two **expected** costs before seeing the
realization. For independent draws the sharp worst-case ratio is

$$
\rho=\frac{q^2}{q^2-q+1}.
$$

Here is a short derivation.

1. If $qrv\ge d$, substituting the three relations gives
   $q(q-1)a+b\le q^2 k$. The cheaper cover costs at most $\rho k$.
2. If $t\le(q-1)/q$, then $(q^2-q+1)t\le(q-1)k$. Policy $A$
   alone meets the bound.
3. Independence of **the two events** $H,F$ suffices. For
   $\Pr(H)\ge1/(qr)$ the first case applies. Otherwise the second
   applies since $t\le\Pr(H)$. Rival values need not be mutually
   independent for this argument.

For an independent law, $a$ is the sum over $i$ of probabilities
that every draw exceeds $l_i$. Each summand is a product of tails.
The same kind of product gives $d$. This yields a direct policy with
quadratically many one-dimensional probability queries.

**Lower bound against every policy.** Use $(0,2)$ for $h$ and
$(1,3)$ for each rival. Place probability $(q-1)/q$ on $v_h>1$ and
probability $\epsilon$ on each rival falling below 2, independently,
uniformly inside each half. Condition on all rivals being weak and
fix their replies. A deterministic policy omitting $h$ pays at least
$q$. Otherwise the decision to query $h$ must be the same for all
its possible values. It pays at least $q+1$ when $v_h>1$ and at least
one otherwise, again averaging at least $q$. The conditional mean of
$K$ is $(q^2-q+1)/q$. Average over any random seed and let $\epsilon$
tend to zero. This is a supremum. It matches the construction of
[Bampis et al., Theorem 4.3 and Appendix C.3](https://arxiv.org/pdf/2107.00572#page=36).

There is an indexing trap when comparing these results.
[Theorem 4.2](https://arxiv.org/pdf/2107.00572#page=14) says $n$
vertices. [Its proof](https://arxiv.org/pdf/2107.00572#page=31) labels
the vertices $v_0,\ldots,v_n$ and counts $n$ **rivals**. With the
proof's convention, for $q\ge3$ its bound using $A$ alone is
$1+1/q$. Comparing both existing cover choices above closes the
remaining $1/[q(q^2-q+1)]$ gap to the lower bound. This is a
sharper analysis in the reduced model. We make no claim of priority.

## The exact cost of dependence for two covers

Fix $0<c<1$, where $c=\Pr(H\mid\neg F)$ and $d>0$. Assume the
outer inequalities in the interval conditions are strict. Over joint
laws with full support and that conditional probability, the supremum
of $\min(a,b)/k$ is

$$
\max\left\{\rho,\ 1+\frac{q-rc}{q^2+1-(q-1)rc}\right\}.
$$

The second term is larger precisely when $c<1/(qr)$. With three
rivals, equal lower endpoints put the cutoff at $1/9$. Moving just
one lower endpoint below the others moves it to $1/3$.

For the new upper branch put $s=rc$, $n=q-s$ and $S=qn+1+s$.
When $qs\le1$, expand the following inequality using the lower
bound on $k$ and $v=cd$.

$$
qn\,a+(1+s)b+(1-qs)(1-t-d)\le(S+n)k.
$$

The weights on $a,b$ sum to $S$ and the remaining term is nonnegative.
The first case of the previous proof covers $qs\ge1$.

For sharpness on the second branch, place relative masses
$n,c,1-c$ on three rectangles in the box.

| Event | How to choose the values | $K$ |
| --- | --- | ---: |
| $H\cap F$ | Leader above all rival floors, every rival weak | $q$ |
| $H\cap\neg F$ | Same leader band, one of the $r$ lowest rivals just above its floor, below the next distinct rival floor and below $u_h$, others weak | $1+r$ |
| $\neg H\cap\neg F$ | Leader below all rival floors, one strong rival | $1$ |

When there is no next floor, only the cutoff $u_h$ is needed in the
second row. Each rectangle has positive volume. The unnormalized costs
are $S$ for the certificate and $S+n$ for both policies. Give each
rectangle a uniform density and mix in arbitrarily little full-support
product noise with $\Pr(H)=c$. This preserves the conditional
probability. For the other branch, take all rivals weak and place
mass $(q-1)/q$ on a high leader and the remainder below all rival
floors. The same small noise gives positive $d$ with the specified $c$
and approaches $\rho$. Without any conditional restriction the two-cover
supremum is therefore $1+q/(q^2+1)$.

## Stop at the first strong reply

The dependence penalty above is specific to the two covers. Take a
permutation of the rivals and its reverse. Each survey reads to its
first strong answer, then continues like $A$, retaining every answer.
If none is strong return $h$. Write $D_1,D_2$ for their costs.
Put $g=\max\{q-1,(q+1)/2\}$. On **every realization**,

$$
\frac{2qg A+D_1+D_2}{2qg+2}\le
\left(1+\frac{g}{qg+1}\right)K.
$$

When $A$ overpays, $K=q$ and both surveys cost $q$. Otherwise $A=K$.
On $F$ the two surveys together can waste at most $2(q-1)$ probes.
Off $F$ each prefix ends no later than any chosen strong rival. Its
positions in opposite orders sum to $q+1$. After the hit only unread
members of $N$ are needed. These cases give the inequality.

For $q\ge3$ the factor is $\rho$. This gives the product-law optimum
even against arbitrary dependence. A policy knowing the joint law may
also choose the cheapest of the three expectations. The product lower
family still applies. With three rivals and independent half-interval
draws as above, take $\Pr(H)=47/48$ and $\epsilon=1/2$. Both surveys
save [exactly $5/192$ probes](../tests/inference/head_star.py) in
expectation compared with the better cover.

For $q=2$ the factor is $11/8$ and this too is sharp under dependence.
Use the same intervals as the product lower bound. Put three parts
of mass on a high leader and two weak rivals. Put one part each on a
low leader with just the first or just the second rival strong. Use
the same weak-reply law on all three cases. Couple their weak replies
and fix the random seed. Reading the leader on the first case wastes
at least one probe there. Omitting it requires both rivals. On the
other cases the policy then follows that order through the strong hit
and must also read $h$. The two excesses sum to at least three.
The certificate costs total eight under these weights. Add arbitrarily
little full-support noise as before. The independent factor $4/3$ is
therefore insufficient for arbitrary joint laws with two rivals.

## Where the checks end

[Lean](../AsIf/Optimizations/HeadDistribution.lean) handles the
arithmetic on finite event weights. `totals` derives the aggregate
inequalities from per-cell cost assumptions. `independent` and
`conditional` give the two bounds. `crossover` identifies the threshold,
and `tight`, `conditional_tight` and `exceed` supply finite witnesses
or strict comparisons. The interval arguments, the probability limits and the
comparison of adaptive policies above are mathematical arguments on
this page. No numerical integration or simulation is used.

Run `python3 -BO tests/inference/head_star.py` or `make observations`.
The [reader](../tests/inference/head_star.py) cuts each interval at
all endpoints, checks every possible winner in the first occupied
band, and enumerates probe subsets against extreme completions.
Within a band the winner can change but the comparisons with endpoints
cannot. Its examples use exact rational masses on these cells. At a fixed
conditional probability the four event masses form a triangle. The
reader minimizes certificate cost within each event, then splits the
triangle where the two expected cover costs coincide and checks the
vertices. It also minimizes over adaptive trees on finite lower-bound
examples. Dropping possible inputs with zero probability would allow a
policy to stop without a certificate.
