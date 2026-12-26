# When should we choose which rows to check?

[Buffered images](line-visibility.md) · [Observation model](methodology.md) · [Tradeoff theorem](../AsIf/Semantics/RowTradeoff.lean) · [Independent search](../tests/observations/line_tradeoff.py)

A shifted image can expose the order in which a library snapshots its
input. Suppose there are 16 rows. Two binary images leave some boundaries
unresolved. If we have to name the extra rows **before** the experiment,
we need 12 positions. If we can name them **after** seeing the images,
three always suffice. Three bits of side information also suffice, even
when the sender cannot see which positions we will ask about.

These are [worst-case minima](#the-exact-budget). They describe an
identification problem under the [shifted copy model](line-visibility.md#a-whole-image-is-a-different-experiment).
The [recorded replies](#check-the-actual-replies) let us check what the
result means for a public SciPy call.

## The exact budget

An unknown partition splits $n$ rows into consecutive nonempty blocks.
Each experiment restores the initial storage, reads a block and writes
the results **one row ahead** before reading the next block. The labels
come from a set of $m>0$ templates the filter preserves. The output at
row zero is fresh. A later row reads its own label when it is in the
same block as the previous row. A cut makes it copy the previous output.

A [strategy](../AsIf/Semantics/RowBudget.lean) must return every boundary
for every partition. Give it three resources.

* **Images.** At most $d$ queries. Choose one label per input row and
  see the entire output sequence.
* **Pulses.** At most $k$ queries of single boundary bits. In the
  [sensitive filter](line-visibility.md#which-reorderings-preserve-every-call)
  a blank result at the marked row signals a cut. The proof uses the
  complementary bit, true for a fresh row.
* **A terminal message.** At most $b$ bits, with an arbitrary joint encoder
  that knows the partition. No query can use the message. Formally the
  final decoder may use a separate code at each leaf. A sender that knows
  the partition can compute the transcript of a deterministic strategy.

Write $M=m^d$. The conditions are necessary **and** sufficient.

| Allowed choices | Condition for exact identification |
| --- | --- |
| [Any interleaving and adaptation](../AsIf/Semantics/RowTradeoff.lean) | $n \le M(1+k+b)$ |
| [Choose a menu of at most $k$ pulse positions in advance](../AsIf/Semantics/RowTradeoff.lean) | $n \le M(1+b)+k$ |

The second line still allows adaptive images and adaptive use of the
menu. When the inequality holds and $k<n$, every set of $k$ distinct
boundaries works. The budget permits reading every entry. A larger
prescribed menu with fewer reads is a different problem. For instance,
with four rows, one binary image and one pulse, permitting any of
the three positions suffices. Permitting just the first two fails
([finite check](../tests/observations/line_tradeoff.py)).

More generally, suppose we already know the decisions at $s$ distinct
boundaries, then get $d$ images, $k$ additional adaptive pulses and $b$
terminal bits. The worst case over the initial answers satisfies

$$n-s \le M(1+k+b).$$

This is [`given_tradeoff`](../AsIf/Semantics/RowTradeoff.lean).
Repeats, indices outside the image and the first row do not count
toward $s$. The result concerns the hardest possible answers. A
particular set of answers can be easier. For instance, a known fresh
row starts a new sequence whose first label we control.

All three results use deterministic, zero-error strategies with costs
on feasible paths. Setting $b=0$ removes the sender. A zero budget for
both images and messages recovers the need for every boundary bit.

## Why two rounds suffice

Label row $j$ with the digits of $j\bmod M$ in base $m$, one image per
digit. For each row compare the fresh code to the **previous output**
code. If they differ, the current output tells us the decision. If they
agree, the decision is hidden. [`replies_iff`](../AsIf/Semantics/CyclicRows.lean)
shows that we can toggle any subset of hidden decisions without changing
any reply, and these are the only possible ambiguities.

A hidden decision at $j$ means the last fresh row before it has the same
residue as $j$. It must be at least $M$ rows back. Consequently the first
$M$ rows are settled. Suppose another decision at $\ell>j$ is hidden.
If the intervening source stayed the same, $j$ and $\ell$ have the
same residue and are at least $M$ apart. If it changed, the new source
was at or after $j$ and must itself be at least $M$ rows before $\ell$.
Thus [`spacing`](../AsIf/Semantics/CyclicRows.lean) gives **at most one
hidden decision in each block** of $M$ rows.

For $n>0$ this leaves at most $\lfloor(n-1)/M\rfloor$ hidden decisions.
Identify them from the replies. Pulse the possible hidden position in
each of the next $k$ blocks. These positions can all be chosen at once.
For each remaining block, the sender saves the XOR of its fresh bits.
Since the decoder already knows all but at most one, this is enough
([`recover`](../AsIf/Semantics/RowParity.lean)). The parity calculation
does not depend on which position will be missing.

If the pulse menu must be chosen first, use parities on the $b$ blocks
after the initial block and query every row of the remaining suffix.
The same digit images still work.

To handle *any* menu of known answers, advance the label counter only
when passing an unknown decision. Give row zero rank zero. Give row $j$
the number of unknown decisions through $j$. Replace the row indices in
the construction by these [ranks](../AsIf/Semantics/RowBudget.lean).
Even if several rows share a rank, every hidden decision strictly
increases it. The spacing and parity arguments work in rank order. The
labels and parity blocks can be chosen before the initial answers
arrive.

### Why more rounds cannot help

The [lower bound](../AsIf/Semantics/RowLower.lean) keeps an ordered set
of rows that may still become fresh. Its first member is fresh. Any
subset of the remaining members may be fresh, with the prefix fixed and
all other rows in the suffix copying. A pulse can remove at most one
member on a suitable reply. For an image, keep a largest color class.
Its first member can be made fresh and the earlier decisions fixed so
that **every** remaining subset yields the same full image. This step
retains at least a fraction $1/m$ of the list.

At a leaf with $t>0$ live rows the sender must distinguish $2^{t-1}$
profiles with identical replies. This uses the [independent-product
bound](../AsIf/Semantics/Block.lean) also used for [BF16 side
messages](bfone-message.md#why-a-block-cannot-do-better). It forces
$t\le 1+b$. Working backward, an image multiplies capacity by at most $m$.
A pulse adds at most one. Placing all multipliers outside the additions
gives the first bound. For a fixed menu start with all rows outside that
menu, keeping row zero. Answer every known boundary with a copy.
This costs exactly $s$ rows in the starting list and leaves the same
adversary for all subsequent queries. With no adaptive pulses, this
gives the second bound even if we reveal the whole menu for free.

## Giving the bit earlier changes the answer

Try seven rows, three labels, one image, no pulses and one message bit.
The terminal rule fails because $7>3(1+1)$. If we receive that bit
**before** choosing an image, we can use it to select between `0120120`
and `0121212`. The following [finite code](../AsIf/Semantics/RowAdvice.lean)
is a witness.

Number the partitions by a six-bit mask $s$, with bit $j$ marking a cut
after row $j$, starting at zero. The sender returns bit $s$ of
`0xc808b0c087c0b0c0`, least significant first. Send the first image on
zero and the second on one. The selected replies are distinct within
each class of [44 and 20 masks](../tests/observations/line_tradeoff.py).
The decoder keeps the bit too. This example distinguishes when the bit
arrives. It gives no general optimum for early advice.

## Check the actual replies

The [SciPy archive](../benchmarks/evidence/ndimage-line-codes.json)
contains the four binary digit images on all 32,768 externally prescribed
partitions of 16 rows. Use only the first $d$ recorded digit replies,
starting at the low bit. The [offline check](../benchmarks/line_recovery.py)
groups the replies and reconstructs every partition twice, with the
requested individual bits and with the fixed parities.

| Digit images | Distinct replies | Worst follow-up pulses or parity bits | Fixed pulse positions |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 15 | 15 |
| 1 | 1,597 | 7 | 14 |
| 2 | 20,569 | 3 | 12 |
| 3 | 32,192 | 1 | 8 |
| 4 | 32,768 | 0 | 0 |

This is a post hoc use of the digit replies. The follow-up bits come
from the prescribed partitions and are **simulated**. No additional
native probes, timing measurements or conclusions about the wheel's
internal schedule enter this calculation.

```sh
python3 -BO benchmarks/line_recovery.py
python3 -BO tests/observations/line_tradeoff.py
make observations
```

[The small minimax search](../tests/observations/line_tradeoff.py)
constructs the response classes by executing copies backwards within
each block. It optimizes over both next actions and all replies without
using the formula to prune strategies. Its terminal cost is the largest
number of profiles still possible. A finite check can catch a wrong
model or implementation even when the bound is proved for arbitrary
row counts.

The [executable check](../tests/observations/trace_lines.py) has a
different job. It groups all eight-row masks by the replies and the known
positions, then locates every bit that varies inside a group. For four
menus, including a duplicate and an out-of-range index, it checks the
digit replies, requested positions and message bits against the
[definitions executed in Lean](../tests/observations/Run.lean).
The reader derives the pulse answers from the original cut mask. It
requires the full transcript to identify that mask. This gives 5,376
mixed records, plus 64 executions of the early-bit experiment.

## What if we know the answers already?

Here is a finer result by a direct argument. The Lean theorem above
takes the worst case over the initial answers. This argument conditions
on one **particular** answer vector. It has an
[independent finite check](../tests/observations/line_tradeoff.py) but
has not been formalized in Lean.

**Why these families suffice.** Begin with all profiles. Fix any feasible
transcript up to the terminal message. A single pulse fixes one position.
In any image, compare the input label of each row to the preceding
output. If they differ, the current output fixes the decision. Otherwise
both choices work. These conditions are sufficient by induction over
the rows. On a fixed transcript even adaptive queries are already
specified, so we can intersect their conditions. The result fixes some
individual decisions and leaves the rest completely independent. This
argument fails after an arbitrary message. For example, even parity
on two decisions permits just `00` and `11`.

A known copy repeats the previous output. Delete its row from both the
input label sequence and the reply, and reinsert the repeated value
when needed. A known fresh row starts a new segment, since its output
does not depend on any earlier value. We are left with independent
segments, each beginning with one compulsory fresh row followed by
$t_i$ unknown decisions. All choices within and across segments are
possible.

**Claim.** After $d$ images and $k$ more pulses, the smallest possible
size of the largest remaining answer class is

$$2^{\max(0,H-k)},\qquad H=\sum_i\lfloor t_i/m^d\rfloor.$$

For instance, take four rows, one binary image and no pulses. We
already know the decision at row two (numbering from zero).
A copy leaves two unknowns together and a fresh row separates them
into two singletons. Only the former can require a bit.

**Achievability.** Use the cyclic labels independently in each segment,
starting at zero each time. One image can carry the corresponding
digit for all segments simultaneously. Spacing leaves at most
$\lfloor t_i/m^d\rfloor$ unresolved bits in segment $i$. Query any $k$
of the unresolved positions, or all if fewer remain. This leaves at most
the stated number of profiles. If a terminal message is wanted instead,
order the potentially ambiguous blocks of all segments in advance and
use one pulse or parity per block as above.

**Necessity.** Maintain one [live family](#why-more-rounds-cannot-help)
per segment. If $r$ images remain and its list lengths are $a_i\ge1$,
assign the product of the families the value

$$V=\sum_i\lfloor (a_i-1)/m^r\rfloor.$$

Initially $a_i=1+t_i$ and $V=H$. After seeing a proposed image, keep a
largest color class in *each* segment. The combined reply is legal because
the first value of every segment is fresh. All combinations of surviving
choices still give that reply. Each new length is at least
$\lceil a_i/m\rceil$, so the contribution cannot decrease. Indeed
$\lceil a_i/m\rceil-1=\lfloor(a_i-1)/m\rfloor$ and one fewer image
remains. A single pulse affects at most one list and can reduce $V$ by
at most one. At a leaf, even with unused image budget, the product
contains $2^{\sum_i(a_i-1)}\ge 2^V$ profiles. Since $V\ge H-k$ and
$V\ge0$, this forces the claimed class size.

The [search](../tests/observations/line_tradeoff.py) checks the value
separately for every initial answer class through seven rows with one
to three labels and up to three images. Maximizing over initial answers
recovers the formalized worst case. All copies put every unknown
decision in one segment and taking floors separately can only decrease
the sum.

### Are the original digits still optimal after seeing a reply?

**Yes, for consecutive low digits with no intervening queries.** Take
any particular reply to the first $d$ images and put $M=m^d$. Suppose
row $a$ is the forced fresh start of a segment. The low output stays
at $a\bmod M$ throughout the segment. The only free decisions are at
$a+M,a+2M,\ldots$ inside it. A different fresh label would have forced
a new segment. All intervening decisions copy. Delete those copies.
The next $r$ digits now label row $a+jM$ by

$$\left(\lfloor a/M\rfloor+j\right)\bmod m^r.$$

This is precisely the cyclic code on the shortened segment, up to a
constant rotation of its labels. Equality and copying are invariant
under that rotation. Thus every remaining image budget attains the
conditional bound in each branch. Giving permission to redesign all
remaining images on that branch cannot improve the worst case.

The [archive check](../benchmarks/line_recovery.py) groups the actual
replies by their low digits. For each group, it derives the free
positions from the masks in that group and tests the largest child
class at every greater depth. All 78,125 combinations match. Of 32,768
prescribed partitions, the numbers uniquely identified at depths
zero through four are 0, 2, 11,536, 31,616 and 32,768 respectively.
These counts weight each partition once. They say nothing about their
frequency in applications.

The order matters. On four rows, asking for the high digit before the
low digit still identifies every partition after both queries. After
only the high digit, four profiles can agree. After only the low
digit, at most two can agree. The [test](../benchmarks/test_line_recovery.py)
rejects the reversed order for this reason.

## Relation to previous work

[Combinatorial search in rounds](https://www.cse.chalmers.se/~ptr/tcr.pdf#page=1)
asks how many adaptive stages a test system needs. [Source coding with
action-dependent side information](https://arxiv.org/abs/0904.2311)
studies decoders that can act to obtain information. Here we ask for
exact finite budgets in the specific experiment where a single
partition controls every shifted copy. The upper and lower bounds meet
for both pulse interfaces and distinguish a terminal bit from an early
choice. This scope matters when changing what a test harness can do.
