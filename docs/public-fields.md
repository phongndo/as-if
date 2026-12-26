# What does an output deadline cost?

[Method](methodology.md) · [Packet experiment](nan-packets.md) · [Schedule theorem](../real/AsIfReal/Causal.lean) · [Independent check](../tests/observations/public_fields.py)

Six ordered inputs fit into six public records. Does the producer
need a private bit?

Suppose the input digits have alphabets of sizes three and two. The
public fields have sizes two and three. A producer that sees the pair
can number the inputs from zero to five and write the digits of that
index. Now require the first field before the second input arrives.
Two of the first three possibilities must collide. Each has two possible
continuations. Four inputs behind one first field compete for just three
second fields. **One private bit is necessary.** Splitting those four
inputs into groups of two shows it suffices.

[Check this instance](../tests/observations/public_fields.py) by enumerating
every public strategy. The final decoder can wait for the whole record in
both cases. Only the producer's deadline changed.

## A fixed mask, four encoders

Consider a [packet](nan-packets.md#one-message-two-possible-calls) whose
NaN positions are public. At each position we reserve the all-zero field
for an ordinary word. The other 23-bit fields must carry information about
$2^{23}$ distinct tags. There is **one fewer usable field value than tags**.

With [32 marked positions](../tests/observations/public_fields.py)
we get the following exact costs. Each row keeps the same public width
and the same requirement to reveal the mask. A single private message
can depend on the entire input.

| When the producer chooses a public field | Private symbols | Fixed bits | Reason |
|---|---:|---:|---|
| Each field sees only its own word | 4,294,967,296 | 32 | [Independent collisions](../real/AsIfReal/BlockMessage.lean) |
| Each field sees the prefix through that word | 33 | 6 | [`immediate`](../real/AsIfReal/PublicFields.lean) |
| Same, but fill the first marked field at the end | 2 | 1 | [`header`](../real/AsIfReal/PublicFields.lean) |
| Choose all fields at the end | 2 | 1 | [`joint`](../real/AsIfReal/PublicFields.lean) and [`twice`](../real/AsIfReal/BlockMessage.lean) |

Run `python3 -BO tests/observations/nan_packet.py --marked 32`. These
are additional bits. The public fields already consume space. There
is no assumption of compression on ordinary data, no bound on working
memory and no timing measurement.

## The general rule

A schedule consists of stages $(q_i,p_i)$ with positive alphabet sizes.
At stage $i$ a deterministic encoder receives a digit in $[0,q_i)$ and
irrevocably emits a digit in $[0,p_i)$. It can see the entire prefix.
After the last stage it writes a final message with $m$ possible values.
The public record and the message must determine the entire input.
Include any initial information the decoder must learn as an initial
symbol with $s_0$ possible values. Use $s_0=1$ for an empty prefix.

[`Encoder`](../real/AsIfReal/Causal.lean) makes the order of events part
of the type. Its next public function takes the past and the current
input. Its final message has the complete history. [`sufficient`](../real/AsIfReal/Causal.lean)
identifies injectivity of the resulting record with our usual
[observation predicate](../AsIf/Semantics/Observation.lean).

Compute one integer per stage.

$$
s_i = \left\lceil \frac{s_{i-1} q_i}{p_i}\right\rceil .
$$

**Exactly $s_{\rm last}$ private symbols suffice.** The rounding happens
at each step. Rounding once after multiplying all ratios gives the
wrong answer in the opening example.

* **Lower bound.** Fix a public prefix with at least $s_{i-1}$
  compatible histories. Their extensions give at least $s_{i-1}q_i$
  distinct histories. Some public digit leaves at least $s_i$ in
  the same class. Continue inside that class. Distinct final histories
  must receive different messages.
* **Upper bound.** Number the remaining histories starting from zero.
  Given rank $r$ and new input $x$, divide $r q_i+x$ by $p_i$. Emit
  the remainder and keep the quotient as the new rank. The quotient
  is less than $s_i$. Send the last rank. Starting at the end, merge
  the retained rank and public digit in base $p_i$, then split in
  base $q_i$ to recover the previous rank and input. See
  [`step_injective` and `stream_ok`](../real/AsIfReal/Causal.lean).
* **Independent check.** Start at $c_{\rm last}=m$ and work backwards
  with $c_{i-1}=\lfloor p_i c_i/q_i\rfloor$. This is the largest
  population that can enter the suffix. [`feasible_iff` and `dual`](../real/AsIfReal/Causal.lean)
  prove that $s_0\le c_0$ exactly when $s_{\rm last}\le m$.

The lower bound assumes all continuations are legal at each stage.
Correlated inputs, tolerable errors, mutable public fields, communication
through the choice of field positions or timing, and a decoder that only
needs a coarser function can change the answer.

## Reserving a label

Write $q=p+1$. Each marked position admits $q$ tags but only $p$
public labels. For the [paired call](nan-packets.md#one-message-two-possible-calls)
restricted to a fixed mask, vary the quiet tag of each marked word and
fix every other input to negative infinity. The device logarithm is
constant and all host tag vectors differ. This makes the source-coding
lower bound applicable even if the receiver inspects the device output.
For the upper bound, use the tags at the marked positions and the
ordinary profile everywhere else. This reduction requires the same
word relations as the [packet proof](../real/AsIfReal/NaNPacket.lean).
The schedule theorems themselves concern digit sequences.

With $t$ marked positions, immediate output starts at one and applies
$s\mapsto s+\lceil s/p\rceil$ at each input. For $t\le p$ the final
answer is $t+1$. Any number of ordinary positions may be inserted. They
emit zero and leave the state unchanged.

Keep the first marked field open. Its tag initializes the state with
$q$ possibilities. Each remaining marked position adds at least two
possibilities and adds exactly two while the incoming count is at most
$2p$. At the end, use the deferred field and the private message together.
A single bit works precisely when

$$
q + 2(t-1) \le 2p \quad\Longleftrightarrow\quad 2t \le q .
$$

[`threshold`](../real/AsIfReal/PublicFields.lean) proves both directions.
The public position being deferred is determined by the mask.
[`marked`](../tests/observations/public_fields.py) locates that field
on the fly. Its radix step uses $rq+x=rp+(r+x)$ to avoid multiplying
by $q$. With every input tag equal to $q-1$ the deferred label reaches
$2t-1$ in the one-bit regime.

The cutoff is specific to the schedule. With five tags from an alphabet
of eight, [`price`](../real/AsIfReal/Causal.lean) gives successive class
bounds $8,10,12,14,16$. The deferred seven-valued field leaves
$\lceil16/7\rceil=3$ private symbols. The [truncation test](../tests/observations/public_fields.py)
loses the all-sevens input when the third symbol is removed.
[`separation`](../real/AsIfReal/PublicFields.lean) proves that two
symbols fail for this schedule and suffice for joint output since
$8^5\le 2\cdot7^5$. The same file proves the corresponding binary32 gap
at $2^{22}+1$ tags in `first_gap`. That proof bounds two smaller groups separately
to avoid expanding a power with millions of digits.

## Independent blocks

For a fixed mask let $t_i$ count the marked words of occupied block $i$.
A block may see its own words jointly. No public encoder sees the words
of another block. A private encoder can see them all. The
[`product` theorem](../real/AsIfReal/BlockMessage.lean) gives the exact cost

$$
\prod_i\left\lceil\frac{q^{t_i}}{p^{t_i}}\right\rceil.
$$

Choose a largest public class in each block simultaneously for the
lower bound. For the upper bound, balance each block's inputs among
its possible public records and combine the private ranks. With $q=p+1$
and $2t_i\le q$ each occupied block needs one bit. The
[fixed-mask theorem](../real/AsIfReal/NaNBlocks.lean) permits the
public encoding of each block to inspect the raw quiet bits as well.
The number of bits for a single fixed-width allocation across several
masks is the maximum over allowed masks. The empty mask costs no bits.

There is also an [explicit two-pass code](../tests/observations/block_message.py)
that leaves all tags unchanged in a block containing no zero tag. If
there is a zero at position $j$, choose a missing tag $c$ from $1$ to
$t$. Move the first tag into the free slot, replace remaining zeros by
$c$, and put $j(t+1)+c$ in the first field. The private bit tells the
decoder which case to use. [`in_range` and `left_inverse`](../real/AsIfReal/BlockEscape.lean)
cover any choice of zero and missing tag. This implementation requires
$t(t+1)\le q$. Its smaller domain is separate from the schedule theorem.

## What was checked

`make observation-oracles` runs the [strategy search](../tests/observations/public_fields.py),
including the two-stage counterexample, forward and backward counts,
inversion and damaged final states. [The mask tests](../tests/observations/block_message.py)
exhaust reduced alphabets and exercise each position and absent-symbol
choice for the supported binary32 examples. `make proof-real` replays
the general results. The GPU [packet experiment](nan-packets.md#device-check)
checks a different public width and two other encoders. No GPU benchmark
of these schedules is implied.

This is a finite worst-case problem. Work on [delay in lossless source
coding](https://arxiv.org/abs/1012.4225) studies redundancy for probabilistic
sources. The integer state and reverse decoding have precedents in
[asymmetric numeral systems](https://arxiv.org/abs/0902.0271) and
[range coding with ANS](https://arxiv.org/abs/2001.09186). Avoiding a
reserved symbol is also the problem behind [consistent overhead byte
stuffing](https://stuartcheshire.org/papers/COBSforToN.pdf). Here we fix
the public width, specify the writing schedule, and prove the minimum
additional alphabet. We make no priority claim for radix conversion.
