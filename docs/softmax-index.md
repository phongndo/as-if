# When can argmax skip softmax?

[Method](methodology.md) · [Direct proof](../real/AsIfReal/Softmax.lean) · [Reciprocal proof](../real/AsIfReal/SoftmaxReciprocal.lean) · [Metal experiment](softmax-metal.md) · [Archived logits](../tests/inference/softmax_records.py)

Suppose a caller keeps only the **first** index with maximum probability.
In real arithmetic the largest logit suffices. In binary32 the order can
acquire ties twice. Two distinct logits can give the same exponential.
Two distinct exponentials can then give the same quotient.

**Where the rounding happens determines how much of the row we need.**
For a common rounded reciprocal followed by multiplication, a search for
the first exponential rounding to one can replace the whole normalization.
For separately rounded quotients we can sometimes prove that a losing
logit must still be consulted. Both conclusions concern a specified
arithmetic program. The [device study](softmax-metal.md) tests which
parts survive an actual implementation.

In this [three-class example](../AsIf/Optimizations/SoftmaxClasses.lean)
the first two logits are $-2^{-24}$ and zero. Both stay above the third.
Only the losing logit changes. Hex values are binary32 words.

| Last logit | Rounded sum | Probability at 0 | Probability at 1 | Probability at 2 | First maximum |
| --- | --- | --- | --- | --- | --- |
| $-2^{-21}$ | `403ffffe` | `3eaaaaac` | `3eaaaaac` | `3eaaaaa7` | 0 |
| $-2^{-22}$ | `403fffff` | `3eaaaaab` | `3eaaaaac` | `3eaaaaa9` | 1 |

Even the two leading logits, their positions and the maximum probability
word together fail to determine the answer. The question is how much
of the rest of the row can safely be ignored.

There is a second [three-word control](../AsIf/Optimizations/SoftmaxClasses.lean).
Use `b3800000`, `00000000` and `b5900000` and call their weights $a,b,c$.
The [integer check](../tests/observations/softmax.py) gives `403ffffc`
for $(a+b)+c$ and `403ffffb` for $a+(b+c)$. The first sum selects index
0 and the second selects index 1. Even if all exponential words match,
regrouping additions can therefore change the decision.

## Which program?

Start with a nonempty row of finite binary32 logits $x_i$. Let $M$ be a
maximum logit and $k$ its first position, counting from zero. Each RN rounds
to binary32, nearest with ties to even and gradual underflow.

$$
z_i = \mathrm{RN}(x_i-M),\qquad
w_i = \mathrm{RN}(\exp(z_i)),\qquad
p_i = \mathrm{RN}(w_i/D).
$$

The [serial reference](../AsIf/Optimizations/SoftmaxSearch.lean) starts at
positive zero and adds the $w_i$ in input order, rounding after each addition
to obtain $D$. We also consider [binary addition trees](../AsIf/Optimizations/SoftmaxTree.lean)
and, separately, an externally supplied finite binary32 $D\ge1$. Finite
logits can subtract to negative infinity, whose exponential is positive
zero. The sign of a zero logit cannot break a tie.

Call this **direct** normalization. In **reciprocal** normalization
replace the last step by $r=\mathrm{RN}(1/D)$ and
$p_i=\mathrm{RN}(w_i r)$. The [row algorithm](../AsIf/Optimizations/SoftmaxRow.lean)
starts without a supplied peak. A [scan](../AsIf/Optimizations/SoftmaxScan.lean)
retains the first equal word, including the sign of the first zero. It
refuses an empty row or any nonfinite input. For every other input
`softmax_row` proves that the guard and fallback together give the
first maximizing index for the selected serial program.

Unless specified the only result is the first position attaining $\max_i p_i$.
Exception flags, traps, NaNs in the input, a stored probability tensor,
sorting the top several entries and approximate exponentials need
separate contracts. The
[real-number proof](../real/AsIfReal/Softmax.lean) uses the
[exponential theorem](../real/AsIfReal/Exp.lean) to supply monotonicity
of the [generated function](../AsIf/MathCore/Source.lean). The small
[Lean build](../AsIf/Observations.lean) exposes that dependency as
`AntitoneExp`.

## The exact test from the peak

For the direct serial reference, the [possible answers](../AsIf/Optimizations/SoftmaxCertificate.lean)
given **just** the row length $n$, $M$ and $k$ are as follows. The input
must be feasible. For example the smallest finite word can only have $k=0$
if it is the peak.

| Information already known | Possible first maximum of the rounded probabilities |
| --- | --- |
| $k=0$ | 0 |
| $n=2$, $M\le-1/2$ or $M>1/2$ | $k$ |
| $n\ge3$, $M\le-1$ or $M>1$ | $k$ |
| All remaining cases | Every index from 0 through $k$ |

This is an [exact guard](../AsIf/Semantics/Observation.lean). A refusal
means that no deterministic rule reading those same fields can always
choose correctly. A particular row can still be easy once more of it is
visible. The open and closed ends come from the spacing **below** the
peak. The predecessor below $+1$ is $2^{-24}$ away. Below $-1$ the gap
is $2^{-23}$. [Moving either endpoint](../tests/observations/softmax_guard.py)
misclassifies a boundary case.

The converse uses actual logits. For each refused triple $(n,M,k)$,
[construct rows](../AsIf/Optimizations/SoftmaxSharp.lean) with the same
rounded denominator and each desired first winner. In the smaller
interval $(-1/2,1/2]$ use $D=2$. Elsewhere use $D=3-8\cdot2^{-24}$.
The [spacing argument](../AsIf/Optimizations/SoftmaxSpacing.lean)
chooses representable lower logits even when an input crosses $-1$.
[Zero-weight fillers](../AsIf/Optimizations/SoftmaxPadding.lean) put the
active terms in the desired positions without changing the sum. Revealing
the common denominator and the rounded peak cannot distinguish the members
of such a family. A different denominator can of course help on other rows.

For the [reciprocal version](../AsIf/Optimizations/SoftmaxReciprocalGuard.lean)
use the length-two interval at **every** length when $k>0$.
For $-1/2<M\le1/2$ every answer through $k$ is possible,
even with $D=2$. Outside this interval only $k$ is possible.

## What to do on a refusal

For **two** logits $(x,y)$, the [answer is one comparison](../AsIf/Optimizations/SoftmaxDecision.lean)
after one rounded subtraction. Return index 1 exactly when
$\mathrm{RN}(y-x)>2^{-25}$. The equivalent test on the exact difference
is $y-x>2^{-25}+2^{-49}$. At that midpoint the lower word is even.
Testing the exact gap against $2^{-25}$ alone changes the answer.

For longer rows put $g_i=|z_i|$. Find the first index $i_0$ with
$g_i\le2^{-25}$ and the first $i_1$ with $g_i\le3\cdot2^{-25}$.
The wider search can only stop earlier, so $i_1\le i_0\le k$. They
are [the only two direct candidates](../AsIf/Optimizations/SoftmaxSearch.lean)
for a serial sum of any length, or any parenthesization on at most
[$2^{64}$ terms](../AsIf/Optimizations/SoftmaxTree.lean).

1. If the corresponding peak test accepts, return $k$. Otherwise
   return $i_0$ for the reciprocal version. Continue for direct division.
2. If $i_1=i_0$, return the shared index. No exponential is required.
3. Otherwise compute the reference denominator. Return $i_1$ if
   $\mathrm{RN}((1-2^{-24})/D)=\mathrm{RN}(1/D)$, and $i_0$ otherwise.

This last bit can matter even when the rounded peak is known, as the
opening example shows. The equality test in step 2 is exact when the
only information about the denominator is its range. It need not be
optimal if the candidate positions constrain the remaining weights.
The two-logit result exploits precisely such a constraint.

## Where the cuts come from

If two rounded quotients land in the same cell, their exact values
must fit between its two bounding midpoints. Compare the two endpoints,
allowing equality at both. For nonnegative numerators $a\le b$, the
[spacing inequality](../AsIf/Optimizations/SoftmaxArgmax.lean)
`quotient_strict` rules out a tie when $Na+b\le Nb$, for $N$ at most
both the format fraction count and the finite peak result code. For
a normal binary32 peak probability take $N=2^{23}$ and $b=1$.
Only one predecessor of the numerator one can still tie.

The [serial accumulator](../AsIf/Optimizations/SoftmaxSum.lean) cannot
exceed $2^{24}$. Adding even one at that point rounds back to the same
word. A [tree with $n$ leaves](../AsIf/Optimizations/SoftmaxTree.lean)
is bounded by $n\max(2^{23},n)/2^{23}$ for $n\le2^{64}$. Small integer
bounds are exactly representable. For larger subtrees compare a rounded
sum with the child having more leaves. That child's value is itself a
rounding candidate, so the error is at most the other child's value.
These bounds keep $D\le2^{126}$ and the peak probability normal.

For [any finite $D\ge1$](../AsIf/Optimizations/SoftmaxThreshold.lean),
the rounded peak has code at least $2^{21}$. Now $N=2^{21}$ leaves
up to seven tying predecessors. Equality is monotone in the numerator.
At each of the [eight adjacent boundaries](../AsIf/Optimizations/SoftmaxCuts.lean),
evaluate the exponential on either side. Its monotonicity extends the
distinction to the entire nonpositive domain.

[Eight different denominators](../AsIf/Optimizations/SoftmaxClasses.lean)
have the same peak probability `00200001` and require all eight cutoffs.
Three bits are necessary when the sender sees only the denominator and
the receiver already has the shifted argument and the peak probability.
The [symbolic addition trees](../tests/observations/softmax.py) realizing
these denominators have astronomical lengths. This lower bound concerns
the external-denominator problem. It does not describe ordinary tensors.

## What changes with a rounded reciprocal?

Consider any row of binary32 weights from positive zero through one, with
at least one weight equal to one. No accuracy or monotonicity assumption
on the exponential is needed here. Let $u=1-2^{-24}$, the immediate
predecessor of one. Take a representable multiplier $2^{-126}<r\le1$.
The product $1\cdot r$ is exactly a grid point. Already $u\cdot r$
lies strictly below its lower midpoint. Within a binade this follows
from $r$ exceeding the binade start. At a power of two the spacing
below $r$ halves. Hence [multiplication preserves exactly the unit
weights as maxima](../AsIf/Optimizations/SoftmaxReciprocal.lean).
For the correctly rounded exponential this makes the result $i_0$.

The strict endpoint matters. At the smallest normal the spacing below
does not halve. The exact product of $u$ with that normal is a midpoint
rounding back to it. More generally take $r=\mathrm{RN}(1/D)$ with
finite binary32 $D\ge1$. The [number of tying predecessors](../AsIf/Optimizations/SoftmaxReciprocalCuts.lean)
is exactly $\lfloor 2^{23}/\mathrm{code}(r)\rfloor$, from zero to four.
Given the shifted argument, five messages from a sender seeing $D$ are
necessary and sufficient. If the receiver already knows the peak
probability $r$, it needs no message.

The [mask comparison](../AsIf/Optimizations/SoftmaxMask.lean) makes the
caller dependence explicit. Compare such a multiplier **strictly above**
the smallest normal to direct division by $1\le D\le2^{126}$ on the
same weights. The two can use different reductions. Put
$b=[\mathrm{RN}(u/D)=\mathrm{RN}(1/D)]$.

| Observation | Necessary and sufficient condition for disagreement |
| --- | --- |
| Set of all maximizing positions | $b$ and the row contains $u$ |
| First maximizing position | $b$ and some $u$ precedes the first unit weight |

For example, take weights $(1,u)$ and $D=$ `403ffffe`. The first
index agrees while the mask changes. More generally, suppose a caller
applies any function to the mask. Given just the weights and an external
$D\in[1,2^{24}]$, evaluate that function on the unit mask and on the
mask including $u$. Agreement is an [exact certificate](../AsIf/Semantics/Observation.lean).
Both patterns occur at `403fffff` and `403ffffe`, even with the same
rounded peak. If the denominator must equal the sum of these particular
weights, those two completions need no longer be available.

## A running sum can change while the winner stays fixed

The [online model](../AsIf/Optimizations/SoftmaxOnline.lean) processes
nonempty tiles made of full groups of 16. At the new running peak, sum
each group by pairing lanes at strides 8, 4, 2 and 1. Accumulate group
totals serially. Multiply the old running sum by the weight of the old
peak relative to the new one, round, and add the tile sum. Recompute
each output weight at the final peak. This follows the arithmetic of
[the Metal kernel](../kernels/metal/asif_llm.metal) under separate
nearest-even operations. It does not verify the kernel, its synchronization
or the compiler's choice of instructions.

Each group contributes at most 16. At $2^{28}$ even 16 is a midpoint
increment that rounds away, so a tile sum never exceeds $2^{28}$.
The old contribution cannot grow under rescaling. The same argument now
bounds the running sum by $2^{52}$, with no tile-count bound. At a new
peak the incoming tile supplies a one. Otherwise the old sum survives.
Thus $D\ge1$ and the reciprocal stays strictly above the smallest normal.
For this bound the weight function need only return a word in $[+0,1]$
on nonpositive arguments and one on either zero. The final pass can
even use another function satisfying those same conditions.

The [executable fold](../AsIf/Optimizations/SoftmaxOnlineFold.lean)
gives a witness. Take eight copies of $-1$, eight of $1/2$, then sixteen
ones. The same first winner survives two different roundings.

| Partition | Running sum at exit | Reciprocal probability at index 16 | First winner |
| --- | --- | --- | --- |
| One tile | `41af7abb` | `3d3abbf1` | 16 |
| Split at 16 | `41af7abc` | `3d3abbf0` | 16 |

Over [72 constructed rows at four partitions each](../tests/observations/trace_softmax.py),
14 changed their denominator and 10 changed their first winner under
direct division by the online sum. None changed that index under reciprocal
multiplication. The [proof](../real/AsIfReal/SoftmaxReciprocal.lean)
uses the generated exponential for the comparison with the serial result.

## Streaming with the peak already known

Suppose a sender loses access to a prefix of length $m$. Both parties
know $M$ and $k$. The receiver sees the entire suffix and receives the
true rounded prefix subtotal for free. How many additional messages
are necessary in the worst case?

The [encoder](../AsIf/Optimizations/SoftmaxEncode.lean) and
[matching lower bound](../AsIf/Optimizations/SoftmaxLower.lean) give
one symbol for $m=0,1$, five for $m=2$, and $(m+1)(m+2)/2$ for $m\ge3$.
Write the [two hit positions](../AsIf/Optimizations/SoftmaxPrefix.lean)
as $(i_1,i_0)$, the first wide hit followed by the first narrow hit.
Count a missing hit as $m$. Since $i_1\le i_0$, number the pairs by
$i_0(i_0+1)/2+i_1$.
At length two $(0,1)$ and $(2,2)$ can share a message. The
former has subtotal two and the latter cannot. At length one the
subtotal already reveals the sole weight.
The decoder [locates the triangular row](../AsIf/Optimizations/SoftmaxPrefix.lean)
by binary search using natural numbers, then subtracts its starting label.

For $m\ge3$ [every pair occurs](../AsIf/Optimizations/SoftmaxWitness.lean)
at subtotal two with all prefix logits strictly below zero. The same
two possible suffixes, $(0,-2^{-21})$ and $(0,-2^{-22})$, select
different components. For any two different pairs pick the suffix
that distinguishes them. This is a [confusability clique](../AsIf/Semantics/Observation.lean),
so even a joint encoding of the entire prefix needs that many messages.
The result counts symbols for an arbitrary continuation. It leaves
the cost of computing the subtotal and looking up the peak unchanged.

With [reciprocal multiplication](../AsIf/Optimizations/SoftmaxReciprocalPrefix.lean)
only $i_0$ matters. Including a miss there are $m+1$ possibilities.
All are necessary for $m\ge2$, even with a free subtotal. A singleton
prefix still needs just one symbol. Remove the free subtotal and the
minimum becomes $m+1$ for **all** lengths.

## A test on archived scores

The [reader](../tests/inference/softmax_records.py) reconstructs the
[plain and traced streams](../benchmarks/evidence/readout.xz) using the
[edit table](../benchmarks/evidence/readout-edits.xz). All 74 distinct
score rows from the [two selected prompts](readout.md) pass the peak
test at unit scale. There are six first positions and 68 final positions,
including four unedited final rows. These correlated witnesses give no
estimate of the acceptance rate in production. The original decoder
already reads logits. These checks supply no end-to-end speedup.

For a separate stress test take the 49,152 scores for `[xd`, mask 3,
mode 15, edit 0. Divide every logit by the indicated power of two,
exactly. Both scales were chosen **after** inspecting the gaps.
Both give $i_1=28$, $i_0=77$ and weights $1-2^{-24}$ and 1 at those
positions. The [full-vector calculation](../tests/inference/softmax_records.py)
checks the probability words, including independent Taylor bounds for
every exponential.

| Divisor | $D$ | $p_{28}$ | $p_{77}$ | Winner |
| --- | --- | --- | --- | --- |
| $2^{16}$ | `473ffeab` | `37aaabd9` | `37aaabda` | 77 |
| $2^{17}$ | `473fffb6` | `37aaaaec` | `37aaaaec` | 28 |

The [native comparison](../tests/observations/softmax_row.py) checks
both variants on every lane. With a rounded reciprocal the first
winner is 77 at both scales. Relative to division, 16,540 and 16,495
probability words change, respectively. On the unscaled panel the reader
checks all 3,637,248 lanes. It splits the significand of each shifted
magnitude into three byte contributions. For each contribution $x$ it
bounds $\exp(-x/32)$ by a rational polynomial and remainder, squares
outward five times and multiplies the three intervals. The endpoints
must round to the same binary32 word. Integer operations then check
each rounded addition, division and multiplication.

## Reproduce and challenge

Use [the pinned shell](running.md#setup) and run `make observations`
for the conditional proofs, kernel replay and [Lean traces](../tests/observations/Run.lean)
checked by [integer oracles](../tests/observations/check.py).
The [normalization reader](../tests/observations/trace_softmax.py)
also checks both masks on 1,183 weight and denominator combinations.
`make proof-real` supplies the exponential law.
`make softmax-check` exercises the [compiled reference](../tests/observations/softmax.c).
`make softmax-sweep` additionally visits every nonpositive binary32 shifted
argument including both zeros and negative infinity on an FMA host. The
sweep reuses the repository exponential. It cannot establish independent
exponential accuracy or cover all pairs of logits.

[Blanchard, Higham and Higham](https://arxiv.org/abs/1909.03469)
analyze the rounding error of shifted softmax. Their Algorithm 4.1
adds the peak contribution last. The exact first-index question depends
on ties even when the error in each returned probability is tiny.
[Theano's historical rewrite](https://github.com/Theano/Theano/blob/7505f23edd66fcdbbe04953f53c650b4d7cec4dd/theano/tensor/nnet/nnet.py#L1597-L1617)
moves an index-only maximum before softmax. Its existence motivates the
question. The arithmetic contract here does not establish the behavior
of any specific Theano backend. [A llama.cpp routing test](https://github.com/ggml-org/llama.cpp/pull/31426)
also treats near ties explicitly, in a different setting involving
backend comparisons and top-k selection.
