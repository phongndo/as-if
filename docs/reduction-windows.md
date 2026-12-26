# How many tests certify a range-reduction table?

[Method](methodology.md) · [Word programs and bounds](../real/AsIfReal/ReductionProbes.lean) · [Entry checks](../tests/oracle/reduction_prefix.py) · [Replay](running.md#range-reduction) · [Archive](../tests/oracle/evidence/reduction-windows.json)

Suppose a replacement for the ten words of `2/π` in the
[scalar header](../kernels/x86_64/math_core_cr.h) is hidden. A tester can
supply inputs to either of two reduction loops and read the resulting
quadrant and fraction. The loop bodies stay fixed. How many answers
settle whether **every** answer agrees with the original table?

| Contract | Allowed questions | Minimum in the worst case | Which replacements pass? |
| --- | --- | ---: | --- |
| [Both reducers](../real/AsIfReal/WindowProbes.lean) | Either reducer | 3 | The same 284 bits, with 36 other bits free |
| [Trigonometric reducer alone](../real/AsIfReal/TrigProbes.lean) | Only this reducer | 4 | Any of 32,673 consecutive values of its 240 bits, with the remaining 80 bits free |

The [minimum theorems](../real/AsIfReal/ReductionProbes.lean) allow each
question to depend on all the earlier replies. The smaller contract also
has a smaller set of allowed questions. A Bessel reply shows more bits
of the product. Access to that reply is what makes the first test cheaper.

The table above allows all ten words to change, including the leading
zero word. [Fixing that word](#what-if-the-leading-zeros-are-known) keeps
both minima. The counts of free bits in the table refer to the unrestricted
problem.

These bounds apply when a tester knows the code and the reference table
and can observe the intermediate words of one fixed candidate. Reading
the candidate table directly would make a byte comparison possible.
Equality of the final `sinf` or `j0f` outputs is a different contract.
If the code itself can change, a program could behave differently on
a single untested input.

## Try the probes

Use the input as a raw binary32 word. All inputs are positive finite
magnitudes. Stop after the helpers compute `q` and `frac64` or `f0` through
`f3` and before `neg_r`. The shared suite calls the Bessel helper for
all three questions. The [replay](../tests/oracle/reduction_run.py)
checks the following [expected replies](../tests/oracle/reduction_record.py)
in two compiled builds. Hexadecimal replies have leading zeros to fill
the same output field.

| Suite | E | Significand | Input word | Packed reply |
| --- | ---: | ---: | --- | --- |
| shared | 254 | 8388735 | `7f00007f` | `69ecfde8a1963341a0ee5bc013f4098c` |
| shared | 254 | 8389114 | `7f0001fa` | `bb001f1b5e74aa4fa292c8a0b397e63b` |
| shared | 130 | 8388609 | `41000001` | `45f309688295e38d08a3579487c90356` |
| trig | 254 | 14318497 | `7f5a7ba1` | `000000000000000305f1a5bb5e06dc35` |
| trig | 254 | 9857633 | `7f166a61` | `0000000000000003da6cad9a15719a55` |
| trig | 198 | 8388609 | `63000001` | `000000000000000228d5e521f240d5a2` |
| trig | 142 | 8388609 | `47000001` | `0000000000000000c25a20a578e34228` |

A disagreement rejects the candidate. Agreement on the indicated suite
certifies the contract. Try omitting a row. In the shared suite, subtract
one from the 284-bit value, add one, or flip its top bit, respectively.
Each edit fails exactly the omitted row. The four corresponding edits
to the 240-bit value are $-17730$, $+14944$, $+2^{128}$ and $+2^{239}$.
The [control generator](../tests/oracle/reduction_run.py) also tries every
single-bit change in the entire table. These examples establish that
the displayed rows are individually necessary for **these suites**.
Ruling out every shorter suite takes a separate argument.

## The observation

Number the stored bits from zero at the most significant end. Let $E$
be the binary32 exponent field and $m$ the significand with the leading
bit restored, $2^{23}\le m<2^{24}$. Extract $W$ bits starting at $E-120$
as an unsigned integer $C$. In both reducers the observation is

$$
q(C,m)=\left\lfloor \frac{mC}{2^s}\right\rfloor \bmod 2^{W-s}.
$$

| Helper | $E$ | $W$ | $s$ | Returned bits | Part of the table read into the product |
| --- | --- | ---: | ---: | ---: | --- |
| `asif_mc_payne_hanek` | 142 through 254 | 128 | 62 | 2 + 64 | $[22,262)$ |
| `asif_bessel_payne_hanek` | 130 through 254 | 160 | 32 | 2 + 126 | $[10,294)$ |

The [encoding proof](../real/AsIfReal/ReductionEncoding.lean) recovers
every ten-word list from its integer value, including leading zeros.
Conversely, encoding the decoded list gives the input modulo $2^{320}$.
The same proof shows that the probe arguments range over exactly the
positive words in `[0x41000000, 0x7f800000)` for Bessel and
`[0x47000000, 0x7f800000)` for trig. These are helper entry domains.
The [load proof](../real/AsIfReal/WindowLoad.lean) covers arbitrary
ten-word arrays, including the lookahead word. The [product proof](../real/AsIfReal/ReductionSlice.lean)
uses the existing [four-limb](../AsIf/MathCore/TrigReduce.lean) and
[five-limb](../AsIf/MathCore/BesselJReduce.lean) multiplication theorems.
The [transfer lemma](../real/AsIfReal/ProbeTransfer.lean) requires both
directions of agreement on each probe. Every possible value of the
retained bits must also have a real table witness. Otherwise the lower
bound could depend on an impossible replacement.

## Which changes are invisible?

Fix one window and write $Q=2^s$, $R=2^{W-s}$ and $r_m=mC\bmod Q$.
If the whole quotient is visible, replacing $C$ by $C+D$ preserves it
exactly when $0\le r_m+mD<Q$. Thus the allowed interval over all
significands is $[-L,U]$ where

$$
L=\min_m\left\lfloor\frac{r_m}{m}\right\rfloor,\qquad
U=\min_m\left\lfloor\frac{Q-1-r_m}{m}\right\rfloor.
$$

Could a large change pass because the loop discards the high quotient
bits? It can at a single input. The [interval theorem](../real/AsIfReal/WindowSlack.lean)
rules it out over the full domain. Subtract the equations at consecutive
significands. The change is within $2Q$ of a multiple of the period $QR$.
After subtracting that multiple the quotient changes are smaller than
$R$ in magnitude. The observed equalities force them to be zero. The
canonical range $[0,QR)$ then fixes the period.

The [integer reference](../tests/oracle/reduction_windows.py) finds both
edges by searching for the first change in a sum of floors. Increasing
the constant can only increase each summand. Equal sums certify **every**
term. At the first failing unit step each quotient moves by at most one,
so the change in the sum counts the disagreements. A second search on the
length of the sum finds the first disagreeing input. The
[transpose proof](../real/AsIfReal/FloorSum.lean) and
[bounded evaluator](../real/AsIfReal/FloorTotals.lean) justify the floor
sum used by the Lean certificates. A [separate C walk](../tests/oracle/reduction_walk.c)
takes the minima literally.

For the last trig window the first failures occur at the significands in
the first two trig rows. Both have multiplicity one in the
[archive](../tests/oracle/evidence/reduction-windows.json). Lean checks
the [endpoint sums](../real/AsIfReal/TrigClass.lean) across all exponents.
Even the first failures of the last window pass every earlier window.
The final interval contains $17729+1+14943=32673$ values.

## Why the suites suffice

For two coprime significands $m,n$ with $m+n\le R$, the
[common lift](../real/AsIfReal/CoprimePair.lean) turns agreement on
both low slices into agreement on both whole quotients for canonical
constants. Each equation has an unknown period count. Multiply the first
by $n$ and the second by $m$ and subtract. The remainder bounds force the
cross difference of the counts to be zero. A Bézout identity then
recovers a single period adjustment.

Apply this to the [last two products](../real/AsIfReal/WindowPair.lean)
at $E=254$ in each suite. For Bessel, they determine all 160 bits. The
window at $E=130$ overlaps them in 36 bits, covering the 32 discarded
low bits. The odd multiplier in the third question recovers the rest.

For trig, the two products constrain the low window to the interval above.
Its high 72 bits are constant. The window at $E=198$ overlaps in those
72 bits, more than the 62 discarded bits. One odd multiplier determines
the full middle window. The same argument applies at $E=142$.
[Joining the windows](../real/AsIfReal/TrigProbes.lean) gives exactly the
claimed interval for the whole 240-bit value.

## Why fewer cannot work

Follow a deterministic tester on the reference table. Every candidate
that agrees along that path gets the same verdict. This is the
[certificate argument](../AsIf/Semantics/Verification.lean) used for
both lower bounds.

* **Shared.** Only the earliest Bessel window reads the top bit of the
  view. That question misses the two immediate neighbors of the reference.
  Any one remaining question accepts at least one neighbor. For the last
  window, two unit steps change the unshifted product by less than
  $2^{32}$. At other shifts the lower neighbor already has the same slice.
  See [`necessary`](../real/AsIfReal/WindowProbes.lean).
* **Trig.** The two first failures demand two separate tests at $E=254$.
  At smaller exponents the extracted window can change, but
  [every packed reply stays the same](../real/AsIfReal/TrigClass.lean).
  At $E=254$ one product cannot cross two quotient boundaries over that
  interval. Only $E=142$ sees the top bit.
  A change of $2^{128}$ in the view passes **every** question at both
  extreme exponents. A fourth, interior question is necessary.
  See [`necessary`](../real/AsIfReal/TrigProbes.lean).

### What if the leading zeros are known?

Both top-bit changes above alter the leading zero word. The
[stronger lower bounds](../real/AsIfReal/FixedPadding.lean) hold even
when that word stays zero. For each contract it suffices to let the
stored bits in the range below vary freely and fix every other bit to
its reference value. Stored bit zero is still the most significant bit.

Let $k$ count the low bits of the view skipped before extracting a window.
In the [shared view](../real/AsIfReal/WindowProbes.lean), $k=254-E$ for
Bessel and $k=286-E$ for trig. The [trig-only view](../real/AsIfReal/TrigClass.lean)
already omits the lowest 32 bits of the shared view, so it uses $k=254-E$.

* **Shared.** Stored bits $[132,294)$ are the low 162 bits of the 284-bit
  view. Rejecting both immediate neighbors of the reference takes two
  Bessel probes with $k\le 1$. The lower neighbor requires $k=0$. The upper one can
  also be seen at $k=1$, as `shift_one` demonstrates. Even a 160-bit
  window at either position misses an increment of $2^{161}$. This
  third alternative needs a third probe.
* **Trig.** Stored bits $[65,262)$ are the low 197 bits of the 240-bit view.
  As before, two questions must have $k=0$. For any third question
  $(k,m)$, consider the increments $j\,2^{128}$ for $0\le j\le 2^{67}$.
  Group $m j\,2^{128-k}\bmod 2^{128}$ by its high 67 bits.
  Two increments land in the same group, since there is one more
  increment than groups. Their positive difference $d$ is between
  $2^{128}$ and $2^{195}$. Its product contribution modulo the period
  is less than half a quotient interval from zero on the modular scale.
  Thus at least one of the two changes $+d$ and $-d$ keeps the third reply. Both
  changes preserve the $k=0$ replies, fit inside the permitted bits of
  this particular table and lie outside the equivalence interval.

These promises suffice for the lower bounds. We have not minimized
the number of freely editable bits. The original suites remain valid
because every table satisfying either promise was already allowed.

## Separate edits do not compose

In the 240-bit value, number bits from the **low** end for XOR.
Flipping bit 13 preserves all answers. So does flipping bit 14.
Together they subtract 24,576, outside the permitted interval. The
first trig reply changes from `305f1a5bb5e06dc35` to `305f1a5bb5e06dc34`.
The [proof](../real/AsIfReal/TrigProbes.lean) and
[test](../tests/oracle/test_reduction_record.py) expose the interaction.
This is why a set of passing single-bit experiments gives no license
to drop all those bits at once.

There are also two different places to shorten the constant.

| Change | Sufficient | First failure when keeping less |
| --- | --- | --- |
| Clear the low bits of each extracted trig window | Keep 118 of 128 | At $E=230$, keeping 117 clears 1,940 units with only 1,580 available |
| Allow arbitrary low bits in each such window | Keep 119 of 128 | At $E=234$, keeping 118 allows an increase of 698 with only 270 available |
| Clear or replace a common suffix of the trig view | Keep 226 of 240 | Clearing 15 low bits fails the first trig question |
| Replace a Bessel window | Keep all 160 | Each of the 125 windows has a singleton class |

The [window precision proof](../real/AsIfReal/WindowPrecision.lean)
checks the first, second and fourth rows. [`suffix`](../real/AsIfReal/TrigProbes.lean)
checks the third. These are precision bounds for exact intermediates.
They provide no timing result. The unchanged layout still reads whole
machine words.

## From typed C to an experiment

The [source checker](../tests/oracle/reduction_prefix.py) compares typed
Clang trees against one parameterized loop schema, traces immutable input
aliases and checks eight direct caller edges. It also requires the full
[generated word module](../AsIf/MathCore/Source.lean) to agree with the
header. The [safety lemmas](../real/AsIfReal/ReductionBounds.lean) cover
the exponent arithmetic, table indices, selected shift arm, initialized
reads in loop order, carry, product and result packing. They assume
32-bit `int` and unsigned words of the indicated widths. The Clang
front end, the schema comparison and the connection to C semantics
remain trusted.

Try evaluating both shifts even on an aligned load. The word model
gives the very same list for every table. The C expression would shift
a 32-bit value by 32 at exponent fields 152, 184, 216 and 248. This
invalidates the expression at $4\cdot2^{23}$ magnitudes per entry domain.
The checker rejects that edit before execution. See `eager_same` and
`eager_invalid` in the [safety proof](../real/AsIfReal/ReductionBounds.lean).

The driver keeps the checked prefix, supplies the table as an argument
and packs the observation. Its reference extracts each table bit directly
and splits the product at the discarded bits. The [two recorded builds](../tests/oracle/evidence/reduction-windows.json)
each matched the reference on $(113+125)\cdot2^{23}=1,996,488,704$
helper inputs and on [4,152 distinct directed queries](../tests/oracle/reduction_run.py).
The full walk covers the literal table. The directed check removes
repeated table and input pairs, and includes the joint edit above.
Both builds use the absolute path of the freshly extracted header.
A caller may bypass a particular input via a
special case. No coverage count here extends to the later sign fold,
floating operations, exceptions, return through the ABI or an arbitrary
compiled replacement. For the literal table the
[Bessel normalization proof](../real/AsIfReal/BesselGuard.lean) gives
separate bounds on the leading word and on the later shifts.

## Relation to prior work

[Brisebarre and coauthors, section II.A](https://perso.ens-lyon.fr/jean-michel.muller/RangeReductionIEEETC.pdf)
describe the Payne–Hanek digit selection and its numerical accuracy goals.
[AtCoder's floor-sum derivation](https://atcoder.jp/contests/practice2/editorial/579?lang=en)
gives the Euclidean recurrence. The question studied here is exact
observational equivalence to the **stored** table under a restricted
interface. The contribution is the matching certificate and lower bound
for each word program, with explicit counterexamples when the observer
or the allowed changes differ. No accuracy claim about the exact real
number $2/\pi$ follows from this equivalence alone.
