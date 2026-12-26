# One message for a packet of floating-point words

[Single words](nan-messages.md) · [Output deadlines](public-fields.md) · [Proof](../real/AsIfReal/NaNPacket.lean) · [Calculator](../tests/observations/nan_packet.py)

A packet contains 32 binary32 inputs and at most one NaN. We keep one
public byte per word and discard the inputs. The eventual caller chooses
a device and a function. How much more information must survive to
reconstruct the raw results of the corresponding CPU call?

| What the public byte may contain | Minimum private symbols for the whole packet | Fixed bits |
|---|---:|---:|
| [The low byte, the batch byte, or the best eight parities](#parity-views) | 1,048,577 | 21 |
| [Best byte-valued function chosen once for all positions](#one-exception) | 32,893 | 16 |

Both bounds allow a private encoder to inspect the whole packet. The
receiver sees all public bytes and device results. These are costs for
the contract below. They exclude the public bytes, encoding work and
device traffic. A user paying for the public data too should consider
a code with [no public fields](#class-sizes).

## One message, two possible calls

Let a word's *profile* be ordinary if it is not a NaN. Otherwise record
its sign and low 22 fraction bits as a tag. There are $Q=2^{23}$ tags.
A signaling NaN and its quiet counterpart have the same tag.

The sender sees $n$ words, of which at most $r$ are NaNs. It saves a
single private message and applies the **same** public function separately
to each word. After that, the receiver may select either of these calls
for the **entire** packet.

| Call | Inputs giving a common device word | Device word | What the paired CPU distinguishes there |
|---|---|---|---|
| [M5 Pro Metal `logf`](nan-messages.md#apple) | NaNs and negative nonzero words | `7fc00000` | NaN tags, with ordinary arguments mapped to the positive zero-payload tag |
| [Tesla T4 CUDA `sinf`](nan-messages.md#cuda) | NaNs and infinities | `7fffffff` | NaN tags, with infinities mapped to the negative zero-payload tag |

The [Lean statement](../real/AsIfReal/NaNPacket.lean) separates the
hypotheses. `Probes` requires two constant-output domains and that equal
host answers there imply equal required tags. `Repairable` says that
the profile and device answer determine the host answer for each
admitted call. Other calls may be added if they satisfy this latter
condition. We use the observed word relations, including gradual
underflow and nearest-even rounding, for the specified builds.
The model assumes that each call operates pointwise. It excludes
status flags, traps, errors and information from earlier calls.

**Why two calls matter.** Restrict each position to negative infinity
$e$ and one quiet NaN per tag. Each device produces a constant vector.
An ordinary symbol can look like the positive canonical NaN $a$ to
the logarithm, and like the negative canonical NaN $b$ to the sine.
Together the two host results identify every profile. Since the same
message must work for either selection, any two distinct permitted
profile vectors with the same public record need distinct messages.

Try just $(e,e),(a,e),(e,a),(b,e),(e,b)$. All low bytes are zero.
The [five-packet check](../tests/observations/nan_packet.py) gives
three distinct host vectors for either operation alone and five
distinctions for a common encoder. There is no need to let a packet
switch operations between positions. This argument restricts inputs
for the lower bound. It does not require every successful raw-word
decoder to recover the profile on arbitrary inputs.

## Class sizes

Write $S(d,n,r)$ for the number of strings with an ordinary symbol and
$d$ possible tags, of which at most $r$ positions carry tags.

$$
S(d,n,r)=\sum_{j=0}^{\min(n,r)} {n\choose j}d^j .
$$

With no public fields, the lower-bound experiment needs $S(Q,n,r)$
messages. Ranking the positions and tags attains it. The
[cardinality proof](../real/AsIfReal/SparseCode.lean) splits at one
position. An ordinary symbol leaves the budget intact. Each of the
$d$ tags consumes one unit. The [closed form](../real/AsIfReal/SparseIntervals.lean)
follows by adding a weight at a time. This is an instance of
[enumerative source coding](https://doi.org/10.1109/TIT.1973.1054929).

Now give the sender $p+1$ public labels. Call the label of $e$ the
ordinary label. Suppose $d$ tags share it and the largest other class
contains $b$ tags. On the restricted alphabet of the lower bound, only
$e$ is ordinary, so a different label forces an exception. The achieving
encoder assigns the same label to every ordinary word. An externally
fixed field need not have this property. For example, `3f800001` and
`ff800000` are both ordinary and have distinct low bytes.

For a public record with $a$ forced positions, the worst case uses a largest class
at every forced position. There are $b^a$ choices there. The other
$n-a$ positions must share the remaining budget $r-a$.

[`capacity_iff`](../real/AsIfReal/SparseCapacity.lean) and
[`arbitrary`](../real/AsIfReal/NaNPacket.lean) give an exact criterion.
A private alphabet of size $m$ is possible precisely when there are
nonnegative integers $d,b$ such that

$$
Q \le d+p b,\qquad
b^a S(d,n-a,r-a)\le m\quad(0\le a\le\min(n,r)).
$$

For necessity, apply the class count to the restricted raw inputs
above. For sufficiency, use $d,b$ as capacities. Assign tags to the
available slots, allow unused slots and map every non-NaN to the
ordinary label. Number the completions of **each** public record
separately. The same message can be reused across different records.
The [executable code](../tests/observations/sparse_code.py) uses
mixed-radix digits at forced positions and enumerates the remaining
sparse string. Set $b=0$ when there is just one public label.

### One exception

For $r=1$ the inequalities are $1+nd\le m$ and, when $n>0$, $b\le m$.
Eliminating $d,b$ gives

$$
m_{\min}=\left\lceil\frac{1+nQ}{1+np}\right\rceil.
$$

[`fits_one`](../real/AsIfReal/SparseCapacity.lean) proves necessity and
sufficiency including the empty packet. With a byte, $p=255$. For 32
words, put 893 tags on the ordinary label and 32,893 on each of the
others. A nonzero public label gives the position for free. Otherwise
the private message ranks the ordinary packet and all choices of a
position and one of the 893 hidden tags.

### More exceptions

The [checked examples](../real/AsIfReal/SparseExamples.lean) rule out
two tempting shortcuts.

* **Testing just the extreme counts.** At the optimum for 10 words,
  two exceptions and three public bits, $d=131072$ and $b=1179648$.
  The classes with zero, one and two forced positions have sizes
  773,095,424,001, **1,391,570,583,552** and 1,391,569,403,904.
  Only the middle count refutes a private alphabet sized for the
  fully forced case.
* **Exponentiating the first answer.** For 32 words with one public
  byte each, two exceptions cost $32893^2$ symbols. Eight cost
  $32892^8$. The best allocation changes with the budget.

For $12\le k\le23$ public bits let $B=2^{23-k}$. The exact minimum is
$(B+1)^{\min(n,r)}$. Reserve the ordinary label and allow $B+1$ tags on
each other label. Conversely, any allocation must have $d\ge B$ or
$b\ge B+1$. Vary just $\min(n,r)$ positions in the corresponding
class. [`fits_reserved`](../real/AsIfReal/SparseCapacity.lean) proves
the general criterion. With at least 24 bits a label can identify the
whole profile.

### Checking an optimum without trusting the search

Given $b$, the smallest possible $d$ is $\max(0,Q-pb)$. For one **fixed**
$a$, define

$$
H_a(b) = b^a S(Q-pb,n-a,r-a) \quad (0\le pb\le Q).
$$

[`endpoints`](../real/AsIfReal/SparseIntervals.lean) proves that the
interior of an interval cannot fall below both endpoint values of this
function. Its key inequality requires $i\le j$ and $p(j+1)\le Q$.

$$
H_a(i)H_a(j+1)\le H_a(i+1)H_a(j).
$$

The upper bound on $j+1$ matters. Extending the definition by truncated
subtraction at $p=n=r=1$, $a=0$, $i=Q-1$ and $j=Q$ would give $2\le 1$.

For the sparse factor, split a larger alphabet into old tags and extra
tags. Conditional on using $j$ old tags, there are $S(e,n-j,r-j)$
ways to add tags from an extra alphabet of size $e$. This multiplier
decreases with $j$. Increasing the original alphabet gives more relative
weight to larger $j$. Pairing the $(i,j)$ and $(j,i)$ terms in the
cross products proves [`add_ratio`](../real/AsIfReal/SparseIntervals.lean).
The power factor obeys the same inequality by direct multiplication.
A strict descent now precludes a later rise. No logarithm or division by
a possibly zero count is needed.

The [solver](../tests/observations/sparse_code.py) proposes an allocation
and covers the possible $b$ values with intervals. The checker verifies
all forced counts at the proposed allocation. It also checks the same
witness $a$ at each end of each interval, checks the cover and handles
the tail $pb\ge Q$ using $a=\min(n,r)$. [`Covers.lower`](../real/AsIfReal/SparseIntervals.lean)
proves the lower bound independently of how the intervals were found.
For the ten-word example, [three intervals](../real/AsIfReal/SparseExamples.lean)
and the tail cover every allocation.

Switching witnesses inside an interval would invalidate the argument.
At five tags, one other label and one position, the worst class is
$\max(6-b,b)$. Its values at zero and four are six and four, yet three
symbols suffice at $b=3$. The [negative tests](../tests/observations/nan_packet.py)
also catch a single-label certificate assigning a fictitious second
class a capacity larger than the claimed answer.

## Parity views

Parity functions matter because a raw bit slice or an XOR shuffle is
already available in some layouts. The
[minimum and construction](../real/AsIfReal/NaNOptimum.lean) hold for
any number $k$ of public parities, with arbitrary relabeling and unused
labels allowed. Put $t=\min(n,r)$.

| $k$ | Minimum symbols | A matching strategy |
|---|---:|---|
| 0–22 | $S(2^{23-k},n,r)$ | Reveal $k$ bits of the raw sign and payload. Rank the positions and residual tags. |
| 23–30 | $S(1,n,r)$ | Reveal the full raw sign and low payload. Send the mask. |
| 31 | $2^t$ | Reveal magnitude. Send the signs of the marked words. |
| 32 or more | 1 | Reveal the input. |

For $k\le22$ restrict the public view to words with exponent 255.
Translation by XOR shows that the public class of negative infinity
has at least $2^{24-k}$ such words. If flipping the quiet bit leaves
the label unchanged, each pair supplies a tag. Otherwise at most the
two infinities fail to supply distinct tags. Either way there are at
least $2^{23-k}$ tags hidden behind an ordinary label.
[`alternatives` and `tags`](../real/AsIfReal/NaNFiber.lean) prove these
counts without assuming a particular choice of parities.

For a nonzero hidden difference other than a sign change, the
[parity proof](../real/AsIfReal/NaNParity.lean) translates the collision
to a NaN and an ordinary word. The allowed positions alone demand
$S(1,n,r)$ symbols. With at most 30 public bits, even restricting to
negative words gives such a difference. With 31 bits the only hidden
difference may be sign, in which case varying the signs on a fixed
mask forces $2^t$ symbols. When $0<r<n$, $S(1,n,r)>2^r$.
[`unique_partition`](../real/AsIfReal/NaNOptimum.lean) proves every
optimal 31-bit view then identifies exactly the same pairs as magnitude.

The [batch byte](nan-messages.md#who-knows-what) is also optimal here.
Knowing a NaN's sign fixes the high input byte. XOR with the batch byte
recovers eight of the low payload bits. The low-byte code is simpler.
Send the other 15 tag bits on each occupied position. With one NaN the
cost of the latter is $1+32\cdot2^{15}$ symbols. The extra ordinary
packet is why 20 bits fail.

## Device check

The [common producer and receiver](../tests/oracle/nan_packet.h) were
frozen with the drivers at `a0b3d4ac0a80`. They encode before dispatch.
Only the input words go to the GPU. Each decoder reads its own public
bytes and private symbol. The driver retains the inputs separately for
reference checks. It uses ordinary C integer containers for the codes.
The bounds are for alphabet sizes, independent of container padding.

Both [M5 Pro Metal](../tests/oracle/evidence/packet-metal.json) and
[Tesla T4 CUDA](../tests/oracle/evidence/nan-words-t4.txt) exercised
10,485,697 packets of 32 words. Each starts from negative infinities.
The test covers the entire zero-low-byte class of quiet representatives
and the ordinary packet, every signaling alias of those representatives
that exists, then every quiet tag at a chosen position. The first
nonzero nonlinear bucket always uses the same position. These last
trials overlap some earlier inputs.

The [predictions](../tests/oracle/packet_record.py) and [raw CUDA reader](../tests/oracle/cuda_words.py)
require the following counts. The last three rows damage a decoder on
the zero-low-byte trials including the signaling aliases.

| Required observation | Metal logarithm | CUDA sine |
|---|---:|---:|
| Lane results checked for each decoder | 335,542,304 | 335,542,304 |
| Distinct private codes with every low byte zero, quiet representatives plus ordinary | 1,048,577 | 1,048,577 |
| Distinct private codes with the same first nonzero label at position zero | 32,893 | 32,893 |
| Wrong words when discarding the positive canonical tag | 0 | 32 |
| Wrong words when discarding the negative canonical tag | 32 | 0 |
| Wrong words when truncating the position code to 20 bits | 2 | 2 |

The two errors in each final cell are the last code's quiet and signaling
forms. A decoder that drops either canonical tag can pass a test using
just one operation. This directly exhibits the cost of sharing a message.

The entire packet class has constant GPU outputs for each operation.
To catch a constant or stale launch, the drivers also require 40,960
finite guard results per device, outside the table. See the
[Metal](../tests/oracle/packet_metal.m) and
[CUDA](../tests/colab/nan_words.cu) dispatches. These guards cannot
detect every permutation of equal marker results. The trials cover the
chosen layouts, one operation per device and the one-NaN promise. The
[separate word sweeps](nan-messages.md#what-the-devices-did) address
the per-input hypotheses. Neither checks every possible packet or
proves the shader semantics.

## Reproduce and challenge

```sh
python3 -BO tests/observations/nan_packet.py --packet 32 1 8 --explain
python3 -BO tests/observations/nan_packet.py --packet 10 2 3 --explain
python3 -BO tests/observations/nan_packet.py
python3 -BO tests/oracle/packet_record.py
python3 -BO tests/oracle/cuda_words.py
make proof-real
```

The [run guide](running.md#raw-cpu-and-gpu-words) covers fresh device
runs. The [reduced checks](../tests/observations/nan_packet.py) enumerate
all public functions on a small alphabet, examine all distinct parity
views of a reduced word, and test ranking and decoding. Lean checks the
general bounds and the listed interval certificates. It does not verify
the Python, C or GPU implementations.

Changing the sender's access changes the result. For example, a byte
computed jointly across the packet need not be a legal public byte in
this study. [Output deadlines](public-fields.md) holds the mask and
field width fixed and varies just when the encoder can use other words.
The broader precedents are [zero-error coding with side information](https://www.mdpi.com/1099-4300/26/4/338)
and [enumerative coding](https://doi.org/10.1109/TIT.1973.1054929).
Here the joint host observations let a restricted set of real word
inputs certify necessity, while a profile code proves sufficiency on
the full promised domain.
