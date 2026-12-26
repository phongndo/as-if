# How many random choices does price feedback need?

The [integral result](weighted-index.md#what-the-paid-price-tells-the-policy)
has a [Lean proof](../AsIf/Optimizations/HeadWeighted/Feedback/Ratio.lean).
This appendix gives a mathematical argument for rational prices, with
[finite checks](../tests/inference/head_menu.py). The optimal ratio survives
finer price spacing. The number of trees needed to attain it can grow.

## Model and sharp ratio

Scores vary independently in closed integer intervals. Return the index
of the greatest rank $(s_i,-i)$. Let $h$ lead at the floors and at the
ceilings. There are $q\ge2$ rivals whose ceilings beat $h$'s floor.
Ignore rows that cannot win. A reply beating $h$'s floor is **strong**.

Each row has the same rational price menu in $[1,R]$, including both
endpoints, with $R>1$. Every score and price combination is allowed.
The adversary fixes both vectors before the policy draws a sound deterministic
tree. A probe costs its row's price every time and reveals score and price
after payment. Let $K$ be the minimum cost of replies forcing the winner.
Minimize the supremum over inputs of the expected bill divided by $K$. Write

$$
H=R+(q-1)/2,\quad D=\max\{q-1,H\},\quad
\alpha=\frac{qD}{R+qD},\quad \beta=1-\alpha,\quad \delta=\beta D=\alpha R/q.
$$

**Every finite menu has optimum $1+\delta$.** Put all scores at their
floors and price $h$ at $R$, rivals at one. Every rival must be read.
If mass $z$ reads $h$ too, relative excess is at least $zR/q$. Now
raise $h$ to its ceiling and price it at one. It alone certifies the
winner. Trees omitting $h$ on the floor path still spend at least $q$,
an excess of $q-1$. Alternatively also raise one uniformly chosen rival
to its ceiling and price it at $R$. The same trees pay through that rival
in their order of first visits, then must check $h$. Earlier replies
match the floor path, so mean excess is at least $H$. Balancing $zR/q$
and $(1-z)D$ forces $z=\alpha$ at equality. This entire mass must start
with $h$. Any other first probe wastes money on the tight raised family.

## A survey with a price-dependent stop

With probability $\alpha$ use [score search](weighted-index.md#from-an-adaptive-tree-to-one-action),
probing the largest remaining ceiling until the leading score is fixed.
Otherwise survey the rivals in a fixed order or its reverse, equally likely.
Resume score search on a strong reply, reusing paid scores. After a weak
reply of price $v$ with rivals left, independently resume with probability

$$
p(v)=a(v-1),\qquad x=R-1,\quad a=\min\{D/R,1/x\},\quad r=p(R).
$$

After all weak replies return $h$. On finite menus these rational coins
can be drawn in advance as one finite lottery.

Let $W$ be the total rival price. If all rivals are weak and $K=W$,
only a leader query can add expense. A union bound gives mean excess
at most $\alpha R+\beta Ra(W-q)\le\delta W$. Otherwise a cheapest
certificate includes the winner. Omitting it could only defend $h$'s
floor by reading all rivals. Hence [score search fits the certificate](weighted-index.md#why-the-table-is-sufficient-too),
and resuming it costs at most $K$ beyond the survey prefix. Since $K\ge1$,
it suffices to bound conditional survey excess by $D$.

With $m$ weak rows before the first strong row, the expected prefix bill
through a switch or hit is at most $m+R$. Backward induction adds at most
one per weak row since $p(v)R\ge v-1$. Any designated strong row averages
$(q-1)/2$ predecessors over the two directions, giving the bound $H$.

With all weak replies charge the prefix through a switch, or $W-1$ at
completion. This upper bound on expected excess satisfies $F(v)=v-1$
and $F(v,T)=v+(1-p(v))F(T)$ for nonempty tail $T$. It is affine in
each price separately, so endpoints suffice. With $t\ge1$ prices at $R$,
their first position averages at most $(q+2-t)/2$ because their extreme
positions span at least $t-1$ steps. Allow a switch there even if last,
and ignore later switches. Both changes can only increase the bound
since the last price is at least one. The pair mean is at most

$$
(1-r)(q-1+tx)+r\bigl(R+(q-t)/2\bigr).
$$

At $t=0$ use $q-1$. At $r=1$ the display is at most $H$. For $r<1$
the remaining cases are as follows.

* For $q\ge4$, $D\ge3$ implies $x<1/2$ and $r\ge2x$. The display
  is at most $q-1+tx-rt/2\le D$.
* For $q=3$ it is $H+(t-1)((1-r)x-r/2)\le H$ since $D/R\ge2/(1+2x)$.
* For $q=2$, $t=1$ gives at most $H$. At $t=2$ the bound is
  $R+(1-r)x\le R+x/R<H$ since $r<1$ forces $x<1$.

## Exact support for two rivals on a finite menu

Raising $h$ and either rival forces survey excess at least $R$ plus the chance
of visiting that rival second. This must be at most $H=R+1/2$, so each direction
has mass $\beta/2$. Within one direction call each tree's conditional
weight a ticket. After the first rival replies at its floor for price $v$,
the chance $u(v)$ of reading $h$ before the other rival is a subset sum
of these tickets. It must satisfy

$$
A(v)=(v-1)/R\le u(v)\le \lambda A(v),\qquad \lambda=2R+1.
$$

Raising $h$ and the other rival as above gives conditional survey excess
at least $R+(v-Ru(v))/2$. The floor test with that first rival priced at
$v$ costs at least $R(\alpha+\beta u(v)/2)$ extra against $K=v+1$.

Conversely, choose a feasible subset for each price, taking all tickets
whenever possible. Use that switch rule for every weak first reply in either
direction. The lower limits pay for a strong hit and summing the upper
limits pays for an all-weak input with $K=W$. For the remaining weak case
write prices as $1+y,1+z$. The mean bound from $F$ becomes
$1+y+z-(u(1+y)z+u(1+z)y)/2$. Two sure switches give at most $R$.
With one sure switch the other increment is below $1/2$, giving at most
$R+1/4$. With neither, use $\min(2,2R-1)\le H$.

Start at total $S=0$. Take the smallest $A(v)>S$ and add a ticket
$\min(1-S,\lambda A(v))$. If none remains add $1-S$. Stop at one.
For each newly crossed lower limit the new ticket alone works if large
enough. Otherwise the new total works since both summands are below that
limit and $\lambda\ge2$. Sort any feasible lottery by increasing weight.
Its partial sums cannot exceed the greedy ones by induction. To cover
the next limit above $S$ it needs a later ticket, so the smallest remaining
weight is at most $\lambda A(v)$. Thus $t$ greedy tickets give minimum
support **$1+2t$** including score search.

For prices $1+i/m$, $i=0,\ldots,m$, measure tickets in units of $1/(2m)$.
The next total is $\min(2m,6S+5)$, so $t$ is least with $6^t\ge2m+1$.
On the [binary example with prices 4 and 5](../tests/inference/head_menu.py),
divide prices by four. Each direction must split since $1/5\le u(5/4)\le7/10$.
Weights $(28,1,4,1,4)$ attain $111/76$. Give 28 to score search. In each
direction give one to switching on a weak reply priced at five and four to
continuing on all weak replies. On scores 000 at prices $(5,5,4)$ the expected
bill is $487/38$ against $999/76$ allowed. Always switching at five
would cost $507/38$.

## All rational prices in the interval

Here $1+\delta$ is an infimum for finite lotteries. Rounding $p$ upward
to multiples of $1/N$ permits finite draws. Earlier switches only reduce
prefix bounds and add at most $\beta R(q-1)/N$ to the floor bound.
Unbounded private randomness attains the ratio. A finite lottery cannot.
Increase all rival prices on the floor to $1+\epsilon$. Within mass $\beta$
the fraction now reading $h$ is at most $qD\epsilon/R$. It must be positive.
Otherwise the raised tests force conditional excess $q-1+q\epsilon$ or at
least $H+(q-1)\epsilon/2$ with one strong rival priced at $R$. The tight
family exceeds $D$. A finite lottery has a smallest positive weight,
contradicting the bound for arbitrarily small positive rational $\epsilon$.

Run `python3 -BO tests/inference/head_menu.py` for the finite checks.
