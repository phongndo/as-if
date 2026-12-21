# Can changes in summation order explain the T4 scores?

## Predictions before testing every score

[Raw experiment](../tests/colab/evidence/t4-projection.txt) at `c833b210`.
I selected the following hypotheses using only the first 256 rows of
the first query to compare candidate schedules. Aggregate discrepancies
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
