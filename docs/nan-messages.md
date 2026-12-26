# How much of a NaN must survive a GPU call?

[Observation model](methodology.md) · [Apple proof](../real/AsIfReal/NaNMessage.lean) · [Joint proof](../real/AsIfReal/NaNJoint.lean) · [Check a public view](#check-a-public-view)

Consider two inputs to `sinf`. One is positive infinity. The other is a
positive quiet NaN with zero low payload. In the [T4 experiment](#cuda)
the GPU gave them the **same word**. The CPU answered with quiet NaNs of
**opposite signs**. A comparison that treats all quiet NaNs alike passes.

Suppose the caller needs the CPU word after discarding the input. A small
message, saved before the call, can repair the answer. The minimum size
depends on which inputs the GPU result distinguishes, which other calls
must use the same message and which input bits the caller already knows.

| Required CPU result | Public information about the input | Minimum symbols | Bits |
| --- | --- | ---: | ---: |
| [Apple scalar, any of the 100 functions](#apple) | None | 8,388,608 | 23 |
| Same | Batch byte | 32,769 | 16 |
| Same | Low byte | 32,769 | 16 |
| [T4 host, `logf`](#cuda) | Batch byte | 32,768 | 15 |
| T4 host, `logf` and `sinf` | Batch byte | 32,769 | 16 |
| Same two calls | Low byte | 32,768 | 15 |

The [bounds](#why-the-extra-symbol-is-necessary) apply to a fixed-width
message for **one** input. The final row needs a nonlinear encoder. A
change to the encoding of a single word suffices. The numbers describe
information, without a claim about throughput. The experiments measure
which input and result words obey the hypotheses. The
[packet study](nan-packets.md) allows one message to cover an entire
array. [Output deadlines](public-fields.md) varies when each public
field must be committed.

## Who knows what?

The producer sees a binary32 word $x$ and saves $s(x)$. It does not get
the function $f$. The receiver knows $f$, the raw device result $d_f(x)$,
a public view $v(x)$ and the message. The target $h_f(x)$ is the word
from the *paired host build*, including sign and payload. The proof
requires the following implication for every choice of function.

$$
(d_f(x),v(x),s(x))=(d_f(y),v(y),s(y))\ \Longrightarrow\ h_f(x)=h_f(y).
$$

This is [`Sufficient`](../AsIf/Semantics/Observation.lean) applied to the
pair of function and input. The encoder may use any deterministic
computation. A $k$-bit linear view publishes at most $k$ fixed parities
of the input bits. The proof uses the property that which inputs look
the same depends only on their XOR difference. A constant offset or
relabeling of public values makes no difference. A wider public alphabet
may be padded with unused values. There is no free answer from previous
calls, nearby outputs, processor flags, a lane or a within-batch index.

That last restriction matters. The [Apple driver](../tests/oracle/apple_direct.m)
uses `slot(x) = x XOR ((x & 0xff0) << 20)`. This operation is its own inverse.
The top byte of the slot is our **batch byte**, the high input byte XOR
input bits 4 through 11. Give away the full slot and no message is needed.
We test the same public byte on CUDA even though CUDA visits inputs in a
different order. Publishing a byte has a cost if it is not already available.

## Why the extra symbol is necessary

Write a word as $(s,e,q,p)$ with a sign, biased exponent, quiet bit and
22 low fraction bits. Let $Q(t)$ be the quiet NaN with tag $t=(s,p)$.
There are $2^{23}$ distinct such words. For either processor pair, one
device result is shared by all of them and all the host words differ.
Consequently the public and private symbols together must distinguish
all $2^{23}$ tags. This counting bound applies to **any** public view.

The [Apple proofs](../real/AsIfReal/NaNMessage.lean) give the exact
minimum private alphabet, optimized over linear public views of each
width. The [joint bounds](../real/AsIfReal/NaNJoint.lean) concern a
different device where one function merges infinities with input NaNs.

| Public bits $k$ | Apple, all functions | T4 host, both functions |
| --- | ---: | ---: |
| 0 | $2^{23}$ | $2^{23}$ |
| 1 through 22 | $2^{23-k}+1$ | $2^{23-k}$ |
| 23 | 2 | 2 |
| 24 through 31 | 2 | 1 |
| 32 | 1 | 1 |

These are the costs of the **best** view at each budget. The two byte
choices in the first table show why a budget alone cannot specify
the cost of a given view.

### Apple

On the `logf` inputs that give quiet NaNs, the Metal word is always
`7fc00000`. The CPU returns $Q(s,p)$ on input NaNs and $Q(0,0)$ on
negative nonzero arguments, including negative infinity. Denote the
required tag by $t(x)$. Set it to zero on every non-NaN input. This one
tag also suffices for every other measured function, as checked below.

Suppose $k$ public bits and $23-k$ private bits sufficed, with
$1\le k\le23$. The quiet inputs would use **every** public and private
pair. A negative nonzero argument with canonical host result must
therefore use exactly the pair of $Q(0,0)$. The proof of `strict_product`
uses negative inputs of exponents 1, 2 and 252. Their exponent XOR is
255. Vary the payload and translate equalities by XOR. Every quiet input
then has the same public view. This contradicts the requirement to use
all public values.

For a larger budget, a one-symbol message would require **every** bit
of the input. The lemma `difference_witness` realizes each nonzero XOR
difference between two `logf` inputs with identical device results and
different required tags. The public view would have to be injective.
Conversely, reveal low bits of the raw tag and send its remaining bits
on a NaN input. Reserve a separate symbol for an ordinary input. At 23
or more public bits this message is just a flag. The two endpoints use
the whole tag or the whole input. The formal statements are `lower`,
`attainable`, `Correct.separates` and `Recovers.correct`.

For the batch byte, explicitly send the sign and payload bits 0–3 and
12–21 on input NaNs. The sign determines the high input byte, so the
batch recovers the missing eight bits. Reserve the extra ordinary symbol.
This meets the lower bound (`batch_exact`). For example, `ffc00001` and
`fec00011` have the same batch and the same selected 15 bits. On Metal
they give the same `logf` result and require different host words.

### CUDA

For `logf` the device word `7fffffff` identifies an input NaN exactly.
The receiver can ignore the message on any other result. The preceding
batch code therefore works without an ordinary symbol. See `result_lower`,
`WithFlag.recover` and `flagged_batch` in
[NaNMessage.lean](../real/AsIfReal/NaNMessage.lean).

Add `sinf`. Its device word `7fffffff` now also covers both infinities, for
which the host returns `ffc00000`. This changes the cost by one symbol.

| `sinf` input | Device | Host | Batch | Low byte |
| --- | --- | --- | --- | --- |
| `7f800000` (+∞) | `7fffffff` | `ffc00000` | `7f` | `00` |
| `7fc00000` | `7fffffff` | `7fc00000` | `7f` | `00` |
| `ffc00000` | `7fffffff` | `ffc00000` | `ff` | `00` |

The [raw controls and comparisons](../tests/colab/nan_words.cu) expose
the collision. A single pair refutes this particular compact code. The
lower bound is stronger. If all public and private pairs are already used
by quiet inputs, a marked argument must use the pair of the quiet input
with its required tag (`Enough.saturated`). The first and third rows must
then have identical public bytes. They do not. The extra ordinary symbol
suffices for both calls. See `batch_lower` and `batch_upper`.

Instead publish the low byte and send the remaining 15 bits of the raw
tag. For **positive infinity only**, change the sent sign to negative.
That matches the message of the required quiet representative. At every
unmarked result, return the device word unchanged. This decoder works
for both functions (`low_byte` and `Enough.correct`).

Why must at least one part of any 23-bit solution be nonlinear? The
signaling input `7f800001` must use the pair of `7fc00001`. They differ
only in the quiet bit. If both parts were linear, flipping that bit could
never change the pair. The first two rows of the table would collide.
This is the proof of `nonlinear`. With 24 linear bits one can retain sign,
quiet bit and payload (`raw_upper`). The general bounds are `lower` and
`attainable` in [NaNJoint.lean](../real/AsIfReal/NaNJoint.lean).

## What the devices did

The [100 functions](../tests/oracle/functions.inc) are this repository's
binary32 kernels. The paired builds use nearest-even and gradual
underflow. The target is exact **return words**. The comparison leaves
exception flags, traps, `errno`, vector neighbors outside the tested
layouts and compiler behavior on other builds open. Treat the particular payloads as measured properties. For example,
[LLVM's NaN rules](https://llvm.org/docs/LangRef.html#behavior-of-floating-point-nan-values)
permit several outcomes for ordinary floating-point operations.

### M5 Pro

Each sweep placed every word of every function on Metal and once in each
of four NEON lanes. For a fixed lane the four passes take distinct
residues modulo four, and XOR permutes groups within each residue.
The [host](../tests/oracle/apple_direct.m) checked the slot assignment,
compared the five replies with a single scalar evaluation and checked
that all channels visited each input. It used Metal safe math and precise
functions. The archives retain the batch statistics and controls. The
individual comparisons ran on the Mac.

* The [first sweep](../tests/oracle/evidence/apple-words.gz) at
  `2080553153f1` recorded raw disagreement counts and scalar checksums
  with quiet NaNs merged. It detected a payload change but did not say
  which bits differed. Its source predates the
  [cube-root shift correction](math-core-cr.md#the-cube-root-shift).
* The [second sweep](../tests/oracle/evidence/apple-direct.gz) at
  `57dae535a147` used the corrected sources. It checked the returned
  words against a decoder and predicted **each** `logf` answer in the
  NaN-producing domain directly from the input. Both processors matched
  these predictions on all 2,155,872,254 such arguments.

The [offline reader](../tests/oracle/apple_direct.py) checks all 25,600
batches per run. Each run compared 429,496,729,600 Metal results and
1,717,986,918,400 NEON lane results. No NEON word differed from its scalar
counterpart. There were 72,012,244,117 quiet scalar results, checked by
[independent input counts](../tests/oracle/apple_domain.py), and
1,509,949,170 raw Metal differences, all between quiet NaNs.

The second run checked this rule for every word. For an input NaN, Metal
returns `7fc00000`. For 90 functions the scalar answer keeps sign and
low payload. The other ten ignore both fields and return the Metal word.
These are `erfinvf`, `normcdfinvf`, `rcbrtf`, `erfcinvf`, `tgammaf`,
`lgammaf`, `j0f`, `j1f`, `y0f` and `y1f`. On non-NaNs both paths
agree. Thus one function-independent tag suffices. Only one input NaN
already has the positive zero-payload tag. This predicts exactly
$90(2^{24}-3)$ differences. The [driver](../tests/oracle/apple_direct.m)
tested the full tag. The shorter Apple codes are mathematical consequences
of the checked relation.

An important failed test was **changing all paths together**. Flip the
sign of the canonical quiet NaN at a negative finite `logf` input on
the scalar, NEON and Metal paths. Pairwise agreement, counts, normalized
sums and even the tag decoder still pass. The direct raw predictions
catch both errors. The [last four control rows](../tests/oracle/test_apple_direct.py)
distinguish a clean case from a shared fault and faults on either path
alone.

### Tesla T4 and its x86 host

The [CUDA driver](../tests/colab/nan_words.cu) sends no predicted word
to the device. It copies back both the input and the raw output and
checks the input against an independent enumeration by block and count.
The [run](../tests/oracle/evidence/nan-words-t4.txt) used the source and
predictions frozen at `a0b3d4ac0a80`. The [reader](../tests/oracle/cuda_words.py)
checks the compiler flags, bundle, device identity, controls and every
row. The experiment covered all inputs for `logf` and `sinf`, and every
input NaN for each of the other 98 functions. This is 10,234,101,564
host/device pairs. The [other port sweeps](../tests/oracle/evidence/ports-full.json)
use normalized sums and cannot extend the raw relation to those other
finite inputs.

The 90 propagating functions return `7fffffff` on the device for input
NaNs. Two positive words, `7fbfffff` and `7fffffff`, already have this
tag after quieting. The other ten functions again use `7fc00000`.
The predicted raw difference count for the tested domain is
$90(2^{24}-4)+2$, with two extra differences at the sine infinities.
Of the three reconstruction tests on the two full functions, the
15-bit batch code failed only at `sinf(+∞)`. The 16-bit batch code and
the 15-bit low-byte code both reproduced every host word.

A previous comparison initialized both the input copy and result to
zero. Omitting `sinf(+0)` would then have produced a correct pair.
The [controls](../tests/colab/nan_words.cu) retain the false pass in
`zero-fill`. The revised launch fills both fields with `ff` bytes, or
`7f` bytes for the chunk ending at `ffffffff`. The device test skips
a launch at each endpoint and requires detection. The same capture
also checks [shared messages for 32-word packets](nan-packets.md#device-check).

These are per-build comparisons. Matching normalized sums across hosts
can miss canceling errors. The two devices were paired with different
CPUs. This experiment alone cannot isolate the compiler, the hardware
or the implementation as the cause of a difference. No timing or actual
transfer of compressed messages is part of the result.

## Check a public view

The [independent calculation](../tests/observations/nan_message.py)
can price a proposed public view without enumerating binary32. Run the
following from the repository root. Each hexadecimal argument is the
mask of one parity of the **slot**.

```sh
python3 -BO tests/observations/nan_message.py --table
python3 -BO tests/observations/nan_message.py --rows 1 2 4 8 10 20 40 80
python3 -BO tests/observations/nan_message.py --rows 400001
```

The second command gives the low byte. The last mixes the quiet bit with
one payload bit. It leaves a class requiring all $2^{23}$ tags on **both**
systems. Counting independent public bits on quiet inputs alone would
miss this case.

The table groups all $2^{32}$ subsets of slot coordinates by how many
independent tag bits they carry. Seven pairs are redundant on quiet
inputs. For an optimal byte, choose at most one of each pair, then fill
from the remaining independent singles. Exclude the top bit too on the
T4, where it would separate the two signs of infinity. Among
$\binom{32}{8}=10{,}518{,}300$ masks, the counts are

$$
\sum_{j=0}^{7}\binom{7}{j}2^j\binom{n}{8-j}
=
\begin{cases}
3{,}520{,}070 & n=16\quad\text{(Apple)},\\
2{,}476{,}905 & n=15\quad\text{(T4)}.
\end{cases}
$$

These counts are for coordinate subsets. The following argument also
works for arbitrary parity rows, including dependent ones. It is a
written derivation checked against [all 2,825 row spaces](../tests/observations/nan_message.py)
of a six-bit analogue. The Lean theorems above establish the optimal
budgets and specific views. They do not formalize this entire algorithm.

### Counting without enumerating tags

For each public value count the distinct required tags among inputs
with a common device result. Take the largest count. This is exact
because each count gives a lower bound and the encoder may reuse a
codebook index across different public values. The `logf` fiber on
Apple and the `sinf` marker on T4 each contain every input where a
correction might be needed for their respective interfaces.

Translate the public label of positive infinity to zero. Write $s,u$
for the projected sign and quiet columns. Let $H$ be the span of
the sign and payload columns and $B=2^{23-\dim H}$. Quiet tags appear
in $u+H$ with $B$ distinct tags per label. The other half of the
all-ones exponent slice has labels in $H$.

* On T4, if $u$ lies outside $H$, the two halves are disjoint. The
  maximum is $B$. If $u$ is nonzero in $H$, they give disjoint tag
  sets at each label. Only the label of positive infinity can lose a
  tag when we change its answer. Another label still needs $2B$.
  If $u=0$, the two copies coincide. Positive infinity adds one tag
  precisely when $s$ is nonzero.
* On Apple, at label $h$ start with $B$ if $h\in u+H$ and zero otherwise.
  If $u\ne0$ and $h\in H$, add $B$ and subtract one for each infinity
  at $h$ (labels $0,s$). If $u=0$, all the signaling tags are already
  represented. Finally add one when a negative nonzero non-NaN argument
  occurs and $h\ne u$. Only at $u$ is the canonical tag already present.

Only labels $0,s,u$ need individual tests. For each remaining part of a
coset it suffices to know whether **any** ordinary negative argument maps
there. For a source matrix $A$ with $m$ columns and target coset $b+K$,
the number of preimages is zero unless $b$ belongs to the sum of the
image of $A$ and $K$. Otherwise it is
$2^{m+\dim K-\dim(\operatorname{im} A+K)}$ by rank-nullity in the quotient
by $K$. Apply this once to all negative words and subtract the all-ones
exponent slice. Add negative infinity, remove negative zero and subtract
the exceptional labels already tested. The remaining count answers the
existence question even for a full-width view.

## Replay and scope

```sh
make observation-oracles oracle-coverage oracle-port-controls
make proof-real
```

The [run guide](running.md#independent-math-reference) covers fresh
acquisition. Use [the proof guide](../VERIFICATION.md) to audit the
hypotheses. The portable checks read retained transcripts and exercise
the comparison logic. Only another device run repeats the measurements.

The general questions have precedents in
[zero-error coding with side information](https://www.mdpi.com/1099-4300/26/4/338)
and [linear sketches over the binary field](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2018.8).
Here the contribution is a pair of concrete word relations with matching
bounds, constructions and counterexamples. The experiments distinguish
the information supplied by the two result words. They establish no
priority claim about coding theory.
