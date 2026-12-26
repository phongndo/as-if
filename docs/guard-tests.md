# Which tests distinguish all the edits?

[Method](methodology.md) · [Proof](../real/AsIfReal/GuardTests.lean) · [Batches and errors](../real/AsIfReal/GuardBatches.lean) · [Target certificates](../real/AsIfReal/GuardTarget.lean) · [Adaptive tests](../real/AsIfReal/GuardDecision.lean) · [Independent check](../tests/observations/guards.py) · [Shift study](shift-guards.md)

A source edit can preserve every result bit of a word model and still
invalidate a computation. The [cube-root example](math-core-cr.md#the-cube-root-shift)
does exactly that. Suppose there are many candidate edits. We can afford
to inspect a few inputs. Which ones tell us whether the current version
is safe? Which ones tell us **everything the full suite would say**,
whatever subset of the edits we get?

Here is a small instance. Probe $x$ would fail at site $a$. Probe $y$
would fail at both $a$ and $b$. Call the set of checks waived by a
configuration $S$. A check at a waived site cannot cause failure.

| Waived sites | $x$ | $y$ | Smallest certificate of this behavior |
| --- | --- | --- | --- |
| Neither, or only $b$ | Fail | Fail | $x$ |
| Only $a$ | Pass | Fail | $x$ and $y$ |
| Both | Pass | Pass | $y$ |

One test certifies the all-pass configuration. Two fixed tests recover
all behaviors. If one input runs both probes and reports both bits, one
input suffices. If it returns their conjunction, the middle row becomes
indistinguishable from the first. These differences survive perfect
measurements. [The controls](../tests/observations/guards.py) check them.

## The observation

Each input $x$ has a finite set $M_x$ of checks that would fail. Repeated
visits count once. For a fixed configuration the observable is the
function

$$
V_S(x) = [M_x \subseteq S].
$$

Two assumptions matter. Every subset of sites is a possible $S$. And
the input determines its mask independently of $S$. For example, if a
checked operation has the same result bits whenever it succeeds, we
can run the total word calculation to collect the mask. A real failure
already settles the verdict. We demand no result from the failing
source execution. An edit that changes a successful branch decision
needs a separate argument.

The inputs, sites and set of test positions can be infinite. The finite
formulas below count symbols or positions, with no model of latency.

## How many different answers?

Let $U(S)$ be the union of the masks of all passing inputs. Then
$U(S)\subseteq S$ and $V_{U(S)} = V_S$. Indeed every passing input
contributes every site it needs. Conversely equal verdict functions
give equal unions. Each union of realizable masks occurs by choosing
the union itself as the waivers.

So the **exact message alphabet** for answering arbitrary later probes
has one symbol per such union, including the empty union.
[`equivalent` and `messages`](../real/AsIfReal/GuardTests.lean) give both
the encoder and the lower bound via [`Sufficient`](../AsIf/Semantics/Observation.lean).
Counting all subsets can overestimate this cost, as in the first two
configurations above.

## How many fixed probes?

A realizable mask $M$ is **essential** if some $i \in M$ occurs in no
realizable proper subset of $M$. The empty mask is never essential.

* **Necessity.** Compare waiving $M$ with waiving $M \setminus \{i\}$.
  Only inputs with mask exactly $M$ tell these configurations apart.
  This produces a pair of indistinguishable alternatives for any test
  suite that misses $M$.
* **Sufficiency.** Suppose $S$ passes a probe that $T$ fails. Pick a
  site $i$ in its mask absent from $T$. Among the realizable submasks
  containing $i$, choose one of least size. It is essential and still
  distinguishes $S$ from $T$. Finiteness of the original mask suffices.

A fixed suite is complete exactly when it realizes **each essential
mask at least once**. For example, adding the union of two already available masks
does not introduce another requirement.
[`isolated`, `distinction` and `complete`](../real/AsIfReal/GuardTests.lean)
prove these steps. They also show why the quantifier over configurations
matters. Restrict the opening table to the two extreme configurations
and either probe alone is complete.

## Certifying one answer

Fix the intended configuration $S$ and put $U = U(S)$. A competing
configuration only needs to be distinguished if its function differs
from $V_S$. There are two kinds of requirements.

1. The passing tests must cover every site in $U$. Otherwise remove a
   missed site from $S$. No tested pass changes and no failure can
   become a pass.
2. Remove $U$ from every mask. For each inclusion-minimal nonempty
   remainder $R$, test a failure with remainder $R$. Otherwise
   $U \cup R$ turns that failure into a pass while satisfying every
   tested verdict.

These requirements suffice. A competitor that passes the first group
must waive $U$. If it admits any extra mask, the remainder of that
mask contains a minimal nonempty remainder, so a tested failure
would have changed. [`certifies_iff`](../real/AsIfReal/GuardTarget.lean)
uses the equivalent condition of finding a tested obstruction inside
every rejected remainder. The same argument counts separate positions
of disagreement. In particular an all-pass certificate just needs to
cover the union of all masks.

A deterministic strategy that identifies every behavior can choose a
new question based on earlier answers. Freeze the questions it asks on $S$. Any other configuration
agreeing on those questions traverses the same path and receives the
same answer. So the questions on that path must certify $S$.
[`path_covers`](../real/AsIfReal/GuardDecision.lean) proves this for
a vector of verdicts at each step. Different paths need not attain
their separate minima in one strategy.

## Charging for a whole input

Suppose position $j$ supplies one input to several entry points, and
we receive the **vector** of verdicts. For unrestricted identification
we now need a set cover. Each input covers the essential masks realized
by at least one entry point there. The necessity pair above differs
at a position exactly when that position covers its mask. The same
argument works for the two target requirements.

For a fixed suite, if two behaviors must differ in at least $d$ positions, require $d$
distinct covering positions for each obligation. Multiple hits within
one position count once. In the scalar case with $r$ essential masks
the exact budget is $rd$ probes with repetition. To correct $e$ arbitrary
wrong positions and $s$ known erasures take

$$
d=2e+s+1.
$$

A smaller distance lets two behaviors give the same received transcript.
Erase up to $s$ disagreements and split the rest between the two error
budgets. Conversely a common transcript could hide at most $s+2e$
disagreements. [`correction_iff`](../real/AsIfReal/GuardBatches.lean)
charges an entire damaged vector as one error. Repeating a probe does
nothing against a systematic error on every repetition.

## When counting answers understates adaptive cost

Consider a hidden state $(a,b,z)$ with two independent finite factors
$A,B$ and $k$ independent switches $z$. Every combination is possible.
A question returns a single bit. It can inspect either factor alone,
or it must answer **no** when a particular switch is off. Such a
question can depend arbitrarily on the entire state when its switch
is on. Even allowing these mixed questions, some execution with all
switches off takes at least

$$
\lceil\log_2 |A|\rceil + \lceil\log_2 |B|\rceil + k
$$

questions to identify the state. Both factors must be nonempty.

The adversary maintains a rectangle of surviving states. For a
single-factor question, keep the larger half of that factor. For a
mixed question, force its switch off and answer no. This costs at
most one free switch. The rectangle still contains states with all
switches off. At a correct leaf each factor is a singleton and no
switch remains free. Each factor therefore needs its own rounded
budget. [`lower`](../real/AsIfReal/GuardDecision.lean) uses the
[protocol](../AsIf/Semantics/Pruning.lean) shared with the
[choice study](choice-sharing.md) and gives the cost of an actual run.
The [shift study](shift-guards.md#one-verdict-per-word) checks the
question restriction and supplies matching trees. Arbitrary questions
about the entire state could invalidate the sum bound.

## Mean cost under a worst-case limit

The hardest path may be rare. Under a prior on the configurations,
charge each configuration for the questions on its own path.
The [mean-cost bound](guard-mean.md) shows that even a question with
a predetermined answer can be necessary. On the binary32 masks,
the strategy with least mean cost has a longer worst path than the
minimax strategy. A different ordering attains each intermediate bound.

The [sharpness criteria](guard-access.md) give two ways of testing
whether a lower bound is attainable. Both apply to the verdicts of
all tests. They can disagree on a family with just one question.

## Reproduce and challenge

Run `python3 -BO tests/observations/guards.py`. For every family on
three sites it enumerates waiver sets and compares literal answer
strings for individual probes and one grouping of consecutive probes
into pairs, with a final singleton when needed. It checks the
minimal sets of differing positions and the optimum against every
subsuite, once for unrestricted comparisons and once per target.
A separate control shows a limitation of a convenient lower bound.
For inputs covering pairs $ab, ac, bc$, every two requirements can
be met together. No single input meets all three. The exact solver
branches on a missing requirement when a packing bound is insufficient.

## Relation to earlier work

[Shin, Yoo and Bae](https://coinse.github.io/publications/pdfs/Shin2017rw.pdf)
study distinguishing mutants by their test outcomes. The nonempty
essential masks here are the irreducible generators of a union-closed
family. See [Eppstein, Falmagne and Uzun, Definition 3](https://arxiv.org/pdf/0704.2919#page=3)
for bases and their uniqueness. We allow the empty union for free
because every configuration passes a probe with an empty mask.

For the direct sum of deterministic decision trees on independent
inputs see [Jain, Klauck and Santha, Theorem 1](https://arxiv.org/pdf/1004.0105#page=3).
The rectangle argument here allows questions about several inputs
when a single switch can force their reply.

The contribution here is the connection from a source guard to the
precise observer, its distinguishing configurations and the cost of
a test input. The algebra needs the fixed-mask assumption. Substituting
an arbitrary set of compiler mutants for that model would invalidate
the necessity argument.
