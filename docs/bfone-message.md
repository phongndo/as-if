# How much of the BF16 addend must survive?

[Method](methodology.md) · [FMA arithmetic](bfone.md) · [Code and timings](bfone-results.md) · [Claim register](claim-register.md#what-information-determines-the-answer)

A binary32 fused multiply-add can land exactly on a BF16 midpoint even
when the exact sum lies just to one side. Suppose the consumer retains
the ordinary wide result and has to deliver the **single-rounded** BF16
word. How much other information does it need?

**The answer depends on which side can see the wide result.** If the
consumer can ask one of $k$ questions about the addend, the exact minimum
number of possible replies is $1+\lceil 54/k\rceil$. The question can
depend on the entire wide word. With no question the producer needs 55
symbols. A yes-or-no reply needs at least 54 possible questions. Both
limits follow from [one theorem](../AsIf/Optimizations/BFOne/PreviewLower.lean).

| When the extra information is produced | What the encoder sees | Exact minimum | Witness |
| --- | --- | --- | --- |
| After the wide result | Wide result and addend | One bit | [Collision and decoder](../AsIf/Optimizations/BFOne/Observation.lean) |
| After one question chosen from $k$ possibilities | Question and addend | $1+\lceil54/k\rceil$ replies | [Construction](../AsIf/Optimizations/BFOne/Preview.lean) and [necessity](../AsIf/Optimizations/BFOne/PreviewLower.lean) |
| Before seeing the result or either factor | Addend | 55 messages, hence six fixed-width bits | [Encoder](../AsIf/Optimizations/BFOne/Message.lean) and [clique of 55 addends](../AsIf/Optimizations/BFOne/Clique.lean) |
| Before seeing the result, with the rounded product also available at the decoder | Addend | Three messages | [Product test and fixed-factor collisions](../AsIf/Optimizations/BFOne/ProductMessage.lean) |
| Before seeing the results or factors of $L$ independent lanes | Whole vector of addends | $55^L$ messages even with joint coding | [Vector lower bound and packing](../AsIf/Optimizations/BFOne/Block.lean) |

These are zero-error, worst-case bounds. The cost unit is the alphabet
available to the sender. The decoder receives the wide result for free.
There is no promised improvement in latency, throughput or register use.
In particular a machine may be able to keep the original addend more
cheaply than it can extract a packed message.

## Fix the contract

Inputs are three BF16 words. Widen exactly, use one correctly rounded
binary32 FMA and retain its word $w$. The reference rounds the exact
product plus addend directly to BF16. Both use nearest-even with gradual
underflow. Both signs of zero and infinities are observed. When the wide
operation delivers a NaN, the target retains its sign and high payload and
sets the quiet bit. A payload entirely in the low bits must still give a
NaN. Flags and traps are excluded. The [specification and bit
implementation](../AsIf/Optimizations/BFOne/Bits.lean) supply the
arithmetic result on which the following bounds depend.

Write $c$ for the BF16 addend. The protocol is deterministic. The
decoder sees $w$ and chooses a question $q(w)$. The encoder sees only
that question and $c$. The decoder uses $w$ and the reply. There is
one exchange, no input distribution and no bound on local computation.
The encoder and decoder must work with every permitted wide NaN choice.
Only the product variant gives the decoder another floating-point word.

## After the FMA

Fix the factors at `3fc0` and `3f83`. Just one step in the addend changes
what the decoder must do.

| Addend | Wide result | Single-rounded result | Required decision |
| --- | --- | --- | --- |
| `0000` | `3fc48000` | `3fc4` | Keep the even endpoint |
| `0001` | `3fc48000` | `3fc5` | Increase the magnitude |

The [two triples](../AsIf/Optimizations/BFOne/Observation.lean) collide
even when the factors and the sign and exponent fields of the addend
are also known. Without another bit no deterministic postprocessing can
distinguish them. Conversely, keep just the [increment
bit](bfone.md) computed from $w$ and the addend. On a non-NaN,
`(w + 32767 + bit) >> 16` recovers the required word. A separate
branch quiets NaNs. The theorem `recover_actual` covers every input.

## Before the FMA

The increment depends on the result. A producer that can see only the
addend must prepare for every possible pair of factors. The following
[encoder](../AsIf/Optimizations/BFOne/Message.lean) works on unsigned
integers. Here `c` is the raw 16-bit word and division is floor division.

```text
m = c & 0x7fff
g = (m + 895) / 1152
if m == 0 or g >= 27
    send 0
else
    send 1 + 2*g + (c >> 15)
```

For message zero use the representative addend `0000`. For message $j>0$,
recover the sign from the low bit of $j-1$ and set the representative
magnitude to $128(9\lfloor(j-1)/2\rfloor+2)$. Apply the ordinary one-FMA
repair with this representative. **Do not change the input to the FMA.**

Why can such coarse groups work? At an ambiguous midpoint the
[arithmetic argument](bfone.md#why-the-addend-suffices) constrains the
addend much more tightly than its exponent alone would suggest. If the
repair must use its sign, the nonzero addend fits inside half a binary32
step. For group $g$ the midpoint's biased BF16 exponent is then at least
$9g+18$. Even the representative at the top of that group still passes
the magnitude comparison. In the other direction a larger representative
cannot turn a failing comparison into a passing one. Groups starting at
27 cannot meet the condition on a finite midpoint. The proof of
`Message.correct` handles the remaining words, including zero, overflow
and NaNs.

### Why a different code cannot use fewer symbols

Connect two addends when some two input triples yield the same $w$ but
require different BF16 answers. The factors may differ. A valid code
must assign different symbols across every edge. This is the
[characteristic graph construction, Definition 2](https://www.mit.edu/~medard/2010papers/funccomp.pdf)
for function computation with side information. The generic
[alphabet theorem](../AsIf/Semantics/Observation.lean) only needs a
clique, a set of pairwise adjacent vertices.

In units of the least BF16 subnormal, choose zero and both signs of
$2^{9g}$ for $0 \le g \le 26$. The [witness
generator](../AsIf/Optimizations/BFOne/Clique.lean) uses two products
with adjacent significands, $160\cdot244=39040$ and $169\cdot231=39039$.
For equal signs the smaller addend perturbs a midpoint. The larger
addend exactly fills the gap from the smaller product to that midpoint.
For zero or opposite signs a single sufficiently large product works.
The kernel checks all 1,485 unordered pairs. Each pair has a collision
of its own. This rules out every smaller alphabet regardless of the
decoder's complexity. All witnesses are finite. The formal lower bound
fixes the wide NaN convention to `7fc00000`.

### Why a block cannot do better

Choose any two different length-$L$ strings from the clique. At each
different coordinate use a collision for that pair. At an equal
coordinate reuse the same triple. Independence allows all these choices
at once. The resulting wide vectors are identical and the target vectors
differ. This gives $55^L$ mutually conflicting strings. Packing the
messages as base-55 digits attains the bound.

[The general block proof](../AsIf/Semantics/Block.lean) supplies both
inverses on their respective domains. [The BF16
instance](../AsIf/Optimizations/BFOne/Block.lean) shows that 11 digits
fit in a 64-bit word and 12 cannot, even if a different encoder processes
the entire block. Correlated lanes or additional information at the
decoder could change this conclusion.

## A question before the reply

Consider a finite midpoint. Its low 16 bits equal `8000`. Let $s$ be
the sign bit of $w$, $e$ the biased exponent and $b$ the low bit of the
retained half. Nearest-even would increment that half by $b$. The
[midpoint lemma](../AsIf/Optimizations/BFOne/Information.lean) gives
two ways this word can arise. The exact sum equals the midpoint, or a
nonzero addend was lost when the sum rounded to binary32. In the second
case the exact product itself equals the midpoint.

At an attainable midpoint the [band test](../AsIf/Optimizations/BFOne/Message.lean)
recognizes the second case exactly. For the magnitude $m$ and band $g$
of the addend defined above, it is $m\ne0$ and $9g+18\le e$.
The ordinary decision must **flip** precisely when that test passes and
the sign of the addend is $s\mathbin{\mathrm{xor}} b$. Other words need
no question. In particular, $e<18$ cannot pass the test.

### Construct the protocol

Make two lists of 27 questions, one list for each required sign.
Question $j$ within a list asks if a nonzero addend has that sign and
band at most $j$. At a relevant midpoint choose the list by the flip
rule and $j=\lfloor(e-18)/9\rfloor$. Sign first, then band, gives a
row number from 0 to 53.

For $r$ possible replies put consecutive rows in groups of $r-1$.
Send the group number to the encoder. The reply is the first one-based
position within that group that would say yes, or zero if none would.
The decoder flips just when the reply names a row on the same list at
or before the requested row. **Check the list even when the position
fits.** A group can cross from positive to negative at row 27. The
[generic proof](../AsIf/Semantics/ThresholdMessages.lean) handles this
boundary. The [BF16 decoder](../AsIf/Optimizations/BFOne/Preview.lean)
also covers earlier exponents, non-midpoints and NaNs.

### Force the same cost on any protocol

The lower bound needs a set of rows with **actual** input triples for
each distinction. Choose a midpoint for each sign and band $j$, with
$e=18+9j$ and retained magnitude $128e+24$. Its lower endpoint is even.
The [witnesses](../AsIf/Optimizations/BFOne/PreviewLower.lean) realize
three kinds of answers, in units of the least BF16 subnormal.

| Addend | Product significand | Required increment |
| --- | --- | --- |
| Zero | 39040 | 0 |
| Either sign of $2^{9i}$ for $i\le j$ | 39040 | 1 exactly for the matching sign |
| Matching sign of $2^{9(j+1)}$ if $j<26$ | 39039 | 0 |

The last product plus addend hits the midpoint exactly. Without that
row a lower bound based on arbitrary independent questions and addends
could rely on impossible triples.

Now group these 54 wide words however the proposed protocol chooses
its questions. In one group, take the bands of each sign separately
in increasing order $j_1,\ldots,j_t$. Select powers of that sign with
indices $0,j_1+1,\ldots,j_{t-1}+1$ when the list is nonempty. Include
zero once for the whole group. All selected addends require different
replies to this **same** question.

* Two powers of one sign disagree at the row immediately before the
  larger power's index. The smaller is hidden and the larger compensates.
* For opposite signs, use the row with the larger of the two lists'
  maximum bands. Both are hidden and only one has the matching sign.
* Zero disagrees with each power at the maximum band of its sign.

Thus a group with $t$ rows in total needs at least $t+1$ replies.
Summing capacities gives $k(r-1)\ge54$. The proof even permits a
different interpretation of the reply for each wide word. For example,
two questions need 28 replies, 27 questions need three replies, and
54 questions need two. Counting both directions at fixed width, the
bound gives $kr\ge54+k\ge55$. The sum of the two bit widths must
therefore be at least six. Sending one of 55 replies without a question
attains six bits. Insisting on a one-bit reply requires six bits for
the question, seven in total. The tradeoff matters when the two
directions have different costs.

## If the decoder also has the product

Let $p$ be the binary32 result of the same FMA with addend `0000`.
At a reachable midpoint, equality of the two **entire** words $p=w$,
together with nonzero $c$, detects a lost perturbation. This
[equivalence](../AsIf/Optimizations/BFOne/Information.lean) uses the
spacing of BF16 products. Send zero, positive or negative. The
[three-symbol decoder](../AsIf/Optimizations/BFOne/ProductMessage.lean)
then uses the sign at a lost perturbation and the ordinary tie rule
otherwise. The two signed zeros share a message.

Hold the factors fixed within each row. The entries are the required
BF16 words. All three addends in each row give the same wide word.

| Factors | $p=w$ | `0000` | `0001` | `8001` |
| --- | --- | --- | --- | --- |
| `0940 3f83` | `09448000` | `0944` | `0945` | `0944` |
| `08e0 3f94` | `09018000` | `0902` | `0902` | `0901` |

Each pair of columns disagrees somewhere. Even giving the decoder both
factors cannot reduce the alphabet below three. Checking only the high
halves of $p$ and $w$ fails on `08a9 3fe7 0180`. The product is
`09187f00`, the wide sum is `09188000` and the correct word is `0918`.
The [independent integer check](../tests/llvm/bfone_message.py) includes
that counterexample and both signs of the products.

## Try to break it

```sh
make observations
make bfone-recount
```

The first target compares [Lean output](../tests/observations/Run.lean)
to an [integer oracle](../tests/llvm/bfone_message.py). It checks every
pair, exercises all addend words in packed blocks and checks that using
ten exponent bins instead of nine merges distinct witnesses. The
[reader](../tests/observations/check.py) checks both answers at each
midpoint. For each packed block it checks the eleven unpacked message
tags. The block theorem connects those tags to output words.

The [preview check](../tests/llvm/bfone_preview.py) also reconstructs
1,618 attainable observations with integer arithmetic and tests all
54 group widths against every raw addend. Its enumeration of question
subsets through size three is a test of the lower-bound construction.
The Lean argument covers groups of any size.

The second target uses a [separate C census](../tests/llvm/bfone_recount.c)
on the reference CPU. It groups finite factor pairs by exact product,
uses a binary64 residual to obtain an independent reference, counts
finite addends actually visited and checks the message decoder alongside
the [original repair](bfone.md#how-often-does-double-rounding-change-the-answer).
Pairs with a zero factor are counted analytically. This is a weighted
census. It does not execute the kernel once per triple.

## Relation to prior work

[LLVM issue 131531](https://github.com/llvm/llvm-project/issues/131531)
already discusses repair after a single binary32 FMA. The
[prior-work comparison](bfone.md#prior-work) covers the numerical
algorithms. [Charpenay, Le Treust and Roumy](https://www.mdpi.com/1099-4300/26/4/338)
study designing encoder side information $g(Y)$ for zero-error computation
of $f(X,Y)$, including rates for sequences from a known distribution.
Here $X=c$, $Y=w$ and the preview is $g(w)$. We count available symbols
in a single exchange on the set of attainable triples. The specific
results are the reduction to two ordered lists and the matching
arithmetic witnesses. Priority for the exact BF16 bounds remains open.
