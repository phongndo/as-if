# How many vector lengths identify the rule?

[Method](methodology.md) · [Architecture model](cross-audit.md) · [Emulator experiment](multi-arch.md#four-changes-the-old-driver-missed) · [Run guide](running.md#cross-cpu-probes)

An RVV norm comparison computes two masks and returns how many lanes it
processed. We changed the return value to one on every nonempty request.
The previous driver still reported success on every [recorded
configuration](../tests/cross/leaves.json.gz). It checked only the part
of the result that the function itself declared valid.

Checking the length separately catches that error. But how much can a
small set of correct returns tell us about the rule being used? Suppose
we can request a length and read just the returned count. We want to
predict the response to **every** request. The answer depends sharply on
what we assume before testing.

| [Promise about the responder](../real/AsIfReal/VectorPolicy.lean) | [Distinct functions](../real/AsIfReal/VectorPolicyCount.lean) | Fewest fixed requests | Fewest adaptive requests in the worst case |
| --- | ---: | ---: | ---: |
| One of the six configured modes | 6 | 3 | 2 |
| Any deterministic rule allowed by the length constraints at those capacities | 1,625,702,980 | 22 | 14 |

This is an identification problem with a promise. Neither optimal test
certifies that an arbitrary program satisfies the promise. In the live
test we control the emulator and compare every returned count, including
repeated requests. We have no reason to economize on those comparisons.

## What a request can distinguish

Fix `e32,m1` and a nonzero source register for the application vector
length. The hidden capacity $m$ is 4, 8 or 16 lanes. A query sends a
nonnegative integer $n$ and receives one number $f(n)$. Each request
costs one, including repetitions. No register revealing the capacity, time,
address trace, mask or CPU name is available. One deterministic function
answers the whole sequence.

The [RVV length constraints](https://docs.riscv.org/reference/isa/v20260120/unpriv/v-st-ext.html#constraints-on-setting-vl)
are represented by [`Allowed`](../AsIf/RISCV/VectorLength.lean).
A request that fits returns $n$. At or above $2m$ the result is $m$.
In between, every integer from $\lceil n/2\rceil$ to $m$ is allowed by
this model. At $2m-1$ the two endpoints already coincide.

The configured rules always take the upper endpoint or always take the
lower endpoint in that interval. In the larger family, changing the reply
to just one ambiguous request is allowed. These are mathematical functions
on natural numbers. All choices occur at small representable requests.

| $m$ | Requests with more than one legal reply | Possible functions at this capacity | Replies at 17 under the two configured rules |
| ---: | --- | ---: | --- |
| 4 | 5–6 | 4 | 4 and 4 |
| 8 | 9–14 | 576 | 8 and 8 |
| 16 | 17–30 | 1,625,702,400 | 16 and 9 |

To [count the functions](../real/AsIfReal/VectorPolicyCount.lean), walk
backwards through the ambiguous band, starting at $2m-2$. Record the
shortfall from $m$ at each position. At offset $i$ there are
$\lfloor i/2\rfloor+2$ choices. `legalEquiv` gives both directions of
this encoding for any positive capacity. For $m=2r$ the factors pair
up as $2,2,3,3,\ldots,r,r$, giving $(r!)^2$. A request of 32 returns
the capacity for all three rows, so their sets of functions are disjoint.
No enumeration of a billion functions is needed.

## Certificates, fixed tests and adaptive tests

The observation in [`Forces`](../AsIf/Semantics/Observation.lean) is
the whole function. Its possible completions are the promised functions
agreeing with the replies so far. A certificate singles out the true
function among those competitors. At any request in the true capacity's
band, a smaller capacity cannot reach the minimum legal answer and a
larger one must return the whole request. One such reply identifies the
capacity.

* For a configured mode, a single request in that band also distinguishes
  the two rules. Without it the opposite rule gives identical replies.
* For the larger family, **every** position in that band is necessary.
  Change just an omitted reply to a different legal value. The transcript
  stays the same. Reading the whole band suffices since all other replies
  are forced once the capacity is known.

These are the two directions of `configured_certificate` and
`legal_certificate` in [the proof](../real/AsIfReal/VectorPolicy.lean).
A fixed test must work in all three disjoint bands at once. For the six
modes `[5, 9, 17]` works. There are $2 \cdot 6 \cdot 14=168$ unordered
minimum triples. For the larger family the union of the three bands is
mandatory.

An adaptive test can start at **17**. The first answer identifies the
capacity. Read only the outstanding requests for that capacity.

| First reply | Capacity | Additional requests for the configured family | Additional requests for the larger family |
| --- | ---: | --- | --- |
| 4 | 4 | 5 | 5–6 |
| 8 | 8 | 9 | 9–14 |
| 9–16 | 16 | None | 18–30 |

Why can no adaptive strategy do better? [`path_certificate`](../real/AsIfReal/VectorPolicy.lean)
applies to any decision tree in the model, with arbitrary output labels.
A competitor that agrees on the actual path follows the same branches.
So every successful path has to contain a certificate.

In the configured case one fixed first question cannot hit all three
bands. Any first request above eight identifies the capacity, leaving
at most one question. At eight or below the two larger capacities can
still agree, and one more question cannot hit both bands. This costs
exactly one extra request in the worst case.

In the larger family the capacity-16 branch already needs 14 replies.
Every optimal first request must lie in 17–30, and each of those starts
works. Starting elsewhere costs exactly one extra request. Even on
smaller capacities an optimal worst-case strategy pays for that first
request. The plan in the table simultaneously attains the corresponding
lower bounds of 3, 7 and 14 requests on the three capacities. See
`legal_optimal`, `configured_with_first` and `legal_with_first`.

## What if the configuration is advertised?

Checking a proposed rule is cheaper than identifying an unknown one. The
test can now choose its first request using the advertised capacity. It
must accept precisely when **all** replies agree with the advertised
function, even at requests the test skips.

[`Verification.checks_iff`](../AsIf/Semantics/Verification.lean) connects
this task to the certificate calculation. On the advertised function a
correct adaptive checker follows an accepting path. A competitor giving
the same replies follows the same path. Conversely, check a certificate
in order and reject on the first disagreement. This gives the same
worst-case budget. The [product windows](reduction-windows.md) and
[buffering schedules](../AsIf/Optimizations/LineQueries.lean) use the
same theorem.

In [`configured_verify` and `legal_verify`](../real/AsIfReal/VectorPolicy.lean)
the exact budgets for checking one advertised rule are one request and
$m-2$ requests, respectively. Without either promise, verifying agreement
on requests 0 through 32 costs all 33 replies even for a deterministic
responder. `unrestricted_verify` proves this for any finite initial
segment by changing just one omitted answer. The target need not be
random or hard to compute. The uncertainty is in the responder.

## Replay against the recorded calls

The [archive reader](../tests/cross/leaf_record.py) checks all 4,096
returned lengths per configuration against requests cycling from 0 to 32.
The [independent search](../tests/cross/vector_policy.py) uses the first
complete cycle of each trace. It checks every fixed pair and triple there
and, for each possible first request, searches for a second request in
each group with the same reply. It compares this finite result with
[the Lean strategies](../real/AsIfReal/VectorPolicy.lean), including every
request and reply on the actual paths. The extension of the recorded
trace by zeros beyond 32 is for lookup only. Neither path reads it.

Try changing just request 30 at capacity 16 from 16 to 15. The answer
at 17 still looks exactly like the maximal rule. The change is legal and
the longer test catches it. The replay makes this edit at the last
ambiguous request for each of the six modes, in both directions. It also
exchanges the two full modes at each capacity. The short test catches
those exchanges. These are edits of response functions, separate from the
[faults executed in QEMU](multi-arch.md#four-changes-the-old-driver-missed).

Agreement on lengths tells us nothing by itself about masks, stores,
instruction decoding or physical silicon. A defective responder can agree
on the entire ambiguous band and lie elsewhere. The original return-one
fault already violates the constraints at request two. This is why the
driver checks requests outside the optimal identification plan too.
