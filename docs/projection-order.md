# Can changes in summation order explain the T4 scores?

On one Tesla T4, cuBLAS gave different binary32 scores for one query and for
sixteen. Two fixed summation orders reproduce every captured score word. This
shows that the orders suffice. It does not identify the cuBLAS code. A second
result gives the least number of sparse probes that can check a proposed
binary summation tree.

## Predictions before testing every score

[Raw experiment](../tests/colab/evidence/t4-projection.txt) at `c833b210`.
The following hypotheses were selected using only the first 256 rows of
the first query. Aggregate discrepancies
against exact rounding and certain worst cases for all queries were
already known. This is a check on the rest of a captured output, not
a blind study. The candidates use exact BF16 products, binary32
round-to-nearest ties-to-even at each sum, and positive zero for the
initial partial sums.

* For `CUBLAS_OP_T, CUBLAS_OP_N` with 151936 rows, width 4096 and
  one query, accumulate 32 independent lanes. Lane `r` sees columns
  `r, r+32, …`. Combine the first 16 with the last 16 in order, then
  reduce at distances 8, 4, 2 and 1. Take lane 0.
* For the same matrix with 16 queries, accumulate four partial sums.
  Within each successive block of 32 columns add columns 0–7 serially
  into the first partial sum, 8–15 into the second, 16–23 into the third,
  and 24–31 into the last. Combine as `(a+b)+(c+d)`.

Compare every resulting binary32 word against its device capture.
One discrepancy refutes that exact prediction. Even complete agreement
would only establish observational compatibility on these inputs. It
cannot identify the actual cuBLAS code or certify another shape, GPU,
version, layout or datatype.

## Discriminating synthetic input

In the first three columns alone, try products `(1,2^-24,-1)`.
The first schedule adds 1 and −1 before incorporating the middle
term. The second loses the middle term at the first midpoint. Thus
the outputs predicted for this row are `33800000` and `00000000`.
Changing the middle term to `3·2^-25` moves the sum off the midpoint,
predicting `33c00000` and `34000000`. Use the original matrix dimensions
and leading dimensions for a physical test. Three nonzero products
are sufficient in this reduction model. With at most two, finite
exact products, no overflow and an initially zero sum, the sole
addition joining the two leaves is correctly rounded in either order.
This last argument concerns numerical values including exact cancellation.
It does not distinguish signs of zero in a different evaluation scheme.

## Physical probe plan before observing the synthetic outputs

Hold the leading dimensions, SGEMM operation, transpose flags and
default math mode of the T4 experiment fixed. Widen BF16 values,
use ones for every activation, write positive zeros elsewhere.
Pack 2,047 distinct probe requests per proposed tree and style
(signed and positive), then the two three-column rows above. Repeat
this 8,190-row period, truncated to 151,936 rows. Start once at
offset zero and once at 17. Compare all FP32 results for one query
and for all sixteen columns. The fixture digest and two independent
C calculations are checked by [the portable test](../tests/cross/trees.py).
The single-query probes have 15 disagreements with the second tree
per style. All 2,047 probes for the second tree disagree with the first.

A third matrix asks only for the decision. Use `(1,2^-24,-1)` in
row zero, just `2^-25` in row one and zeros everywhere else.
Predict a unique maximum in row zero for one query and in row one
for each of sixteen repeated queries. Compare every score first,
including the zeros. Preserve any failed predictions. These are
synthetic inputs in the shape of the Qwen3-8B output layer.

A probe in one row constrains another row only under a shared
fixed-tree assumption. The dimensions match one specific capture.
The positions of nonzeros, query index and contents, memory alignment,
version and number of rows can all matter. This experiment cannot
rule out a tree specific to a row, a nonbinary reduction or a
different implementation on dense data.

## Results on the original model scores

Both candidate orders predicted every captured binary32 word, including
all losing scores. The check covers the same 151,936 vocabulary rows for
one query and sixteen queries, 2,582,912 outputs in total. Compare against
the separate `fp1` and `fp16` hashes in the [device log](../tests/colab/evidence/t4-projection.txt).
The concatenated bytes also have SHA-256
`fff76a71b11f831986ed6924e41650dcb6c93a30479afe1f7138e7ce91930c7e`.

[Native and integer replays](../tests/inference/qwen/order.c) at
`6c914444` matched on both a Ryzen 9950X and an Apple M5 Pro.
The integer version rounds after each node on a lattice with unit
`2^-96`. Input bounds exclude overflow and nonzero subnormal partial
sums. The two CPU calculations share the parsing and intended orders.
The original cuBLAS scores were computed separately. These orders
suffice to explain the differences without invoking changes to the
weights, data types or nonlinearities. The data do not uniquely
determine a program.

The tracked device log identifies the captured arrays by digest.
Repeating this all-row check needs the BF16 weights and saved query
vectors. `make reduction-order` exercises the [synthetic probe
suite](../tests/cross/trees.py). It cannot regenerate those model
outputs from the log.

## How many sparse tests does a fixed tree need?

Consider an unknown full rooted binary tree on a **known** set of `n`
labels, each used once. The question is whether it equals a proposed
tree up to swapping siblings. Allow at most four active labels per
test. Charge per test even if many tests fit in one matrix operation.
For `n≥2` the exact minimum on the proposed tree is

* `floor((n−1)/2)` tests, and
* `n−2 + 2 floor((n−1)/2)` active labels summed across tests.

Both costs are attainable together. A single leaf needs no test.
For 4,096 leaves the optimum is 2,047 tests and 8,188 nonzeros.
This counts support, **not** the memory traffic of a dense SGEMM.

1. Every internal edge must be witnessed. For `((A,B),C)` a query
   needs leaves in all three subtrees. Otherwise a local rotation
   preserves its entire ordered restriction. The [rotation proof](../AsIf/Optimizations/ReductionRotation.lean)
   constructs a competing tree and checks that no sequence of sibling
   swaps explains it.
2. A query on `k` leaves witnesses at most `max(k−2,0)` edges.
   There are `n−2` to cover. The [capacity proof](../AsIf/Optimizations/ReductionBudget.lean)
   and [cost argument](../AsIf/Optimizations/ReductionTraffic.lean)
   hold even for a perfect adaptive verifier receiving the entire
   ordered tree after pruning inactive leaves and suppressing unary
   nodes. On the true tree, any competitor agreeing along the observed
   path induces the same subsequent questions.
3. [Pair adjacent edges](../AsIf/Optimizations/ReductionCover.lean)
   using the parity of subtree sizes. Each even subtree leaves its
   incoming edge available. Pair two such child edges as a fork.
   Pair a single available child edge with the incoming edge as a
   comb. At the root a leftover edge takes one triple. A comb tests
   both `ab|c` and `ac|d`, and a fork both `ab|c` and `cd|a`, where
   `ab|c` means that `a,b` meet below their common ancestor with `c`.
4. The [numerical monitor](../AsIf/Optimizations/ReductionMonitor.lean)
   checks finite sets of states closed under binary32 nearest-even
   addition. The probes multiply widened BF16 inputs by one and pad
   with positive zeros. One bit per answer suffices. For nonnegative
   probes use bit 1 of the binary32 word. For signed probes use
   equality of its top 16 bits to a shape-specific constant. This
   truncation is distinct from nearest-even narrowing to BF16.
   [Recognition](../AsIf/Optimizations/ReductionVerify.lean)
   and the [protocol theorems](../AsIf/Optimizations/ReductionProtocol.lean)
   connect these answers to the tree test. They use the project's
   floating-point model. The Python fixture generator visits the
   same bundles in a different order and has no formal translation proof.

The lower bound transfers to observations determined by the query
and ordered restriction. Pruning is proved for the constructed
probes. It needs justification for other numerical interfaces.
For instance, adding positive zero to negative zero can change the
raw word even though the added leaf was deemed inactive. Input-dependent
schedules, multiway operations and repeated leaves are outside the
theorem. The [executable controls](../tests/cross/trees.py) show
two wrong trees passing together by switching between tests on five
labels. Duplicating one leaf can also go undetected in a four-label test.

**The lower bound on the number of tests is known.** [Böcker, Eq. 4](https://bio.informatik.uni-jena.de/wp-content/uploads/2025/07/Boecker_UnrootedSupertrees_CompBiolBookSeries_2004.pdf)
states `|L(T)| − 3 ≤ Σ(|L(Tⱼ)| − 3)` for unrooted trees that uniquely define
a binary tree `T`. Add the root as one more leaf. The target then needs
`n − 2`, and a query of four labels contributes at most 2. That gives
`⌈(n−2)/2⌉ = floor((n−1)/2)`. What this page adds is that queries of at most
four labels attain the bound for every tree, the joint minimum for active
labels, and the numerical probes with one-bit answers. None of these was
found elsewhere. Priority is unresolved.

[Steel (1992), corollary to Theorem 3, p. 111](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/complexity.pdf#page=21)
shows that a set of rooted triples defining a rooted binary phylogenetic
tree contains a defining subset of size `n−2`. The four-label budget here
requires a separate argument about which restrictions can be grouped.
[FPRev](https://www.usenix.org/system/files/atc25-xie.pdf) reconstructs
unknown reduction orders via floating-point probes, including work
on multiway operators. Here the proposed binary tree is supplied and only
its identity is checked.

## Predictions on fresh synthetic data

The [physical T4 experiment](../tests/colab/sparse.cu) at `bbcf04ef`
used cuBLAS 130101, default math mode, with both shapes above.
The [retained outputs](../benchmarks/evidence/cubic/asif-scores.00) matched every
one of the 7,748,736 predicted score words across three matrices.
The minimal midpoint and off-midpoint examples both split as predicted.
The final matrix changed the unique winner from row zero to row one
in **all sixteen** repeated queries. This is a synthetic numerical
decision, with no inference about model quality. The real weights and
states above showed no such change in the greedy winner.

A runtime might use these tests to rule out a proposed common reduction
order before specializing a kernel. Passing the probes alone cannot
license a batch-dependent substitution. Showing that every row uses
the same read-once binary tree is an independent obligation. The
[offline replay](../benchmarks/cubic.py) checks the
[device log](../benchmarks/evidence/cubic/t4.txt), even the nonwinning
scores, both matrix offsets and all 17 winner records for the decision
matrix. `make evidence-math` exercises that reader without a GPU.
