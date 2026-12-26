# Which code does the evidence cover?

Use the [claim register](claim-register.md) for the actual statement, conditions,
counterexamples and replay commands. Find its number here to see where the
evidence stops. Each row gives one observable and one way to challenge it.
The challenge describes a test or counterexample. Only the linked evidence can
tell you whether a test ran.

**No proof covers a complete timed application.** The
[BF16 row](bf16-masked.md) and [uniform filter](ndimage-linked.md)
check mapped code and dispatch in the timed process. Those checks rely on
the harness and the machine. They do not prove the surrounding caller or
the clock. Elsewhere a speedup and a proof in the same row can concern
different code. For example, the RMSNorm guard has a proof about sums. Timing the
optimizing pass also exercises code generation, memory accesses and fallback
decisions. The [comparison with eight rows in parallel](ordered-llvm.md) includes
cases where redoing the work loses.

## Reading the columns

- **Proof** names the object covered. Model includes arithmetic and algorithms.
  Translation uses Lean definitions generated from C and trusts the translation.
  Bytes means a decoded image or leaf under its machine model. IR covers an
  intermediate representation. Certificate means a separate finite check.
- **Execution** records the extent cited for the claim. Exhaustive means the
  specified finite domain, with the reference and exceptions in the register.
  Sample covers selected cases. Mixed means exhaustive for one subset and
  sampled for another. Census counts equivalent cases together. Emulation
  has no physical device guarantee. Timing by itself gives no correctness coverage.
- **Timing** identifies a performance comparison. Measured includes losses.
  Trial covers exploratory work. Excluded means no accepted timing.
- **None** means no support of that kind credited here. History points to a
  correction, withdrawal or counterexample. It gives no clearance to reuse the
  original statement. A claim can be useful with a missing layer.

## Review by claim

Numbers omit the common `CLM-` prefix. To see the statement, limits,
challenge and direct evidence together, run `python3 -BO tools/claims.py --show 124c`.
The [review procedure](../VERIFICATION.md#reviewing-a-finding) explains how to
investigate a change. The [method](methodology.md) describes when a missing
observation invalidates a result.

### What information determines the answer?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 124a | Model | Sample | None | Single-rounded BF16 result word, given one binary32 result | Fix the factors at `3fc0` and `3f83`. Try `0000` and `0001` as addends. The same wide midpoint needs opposite rounding decisions. |
| 124b | Model | Mixed | None | Vector of correctly rounded BF16 words from wide results and one side message | Merge any two of the 55 chosen addends. Choose factors separately on the two sides. The same wide word can require two different answers. Requiring the same factors for both addends changes the problem. |
| 124c | Model | Sample | None | Boolean result after narrowing and the specified chain of positive rational scalings and square roots | Select just `3f800001`. Both ends can return false while the interior returns true. Also try the two-square case where the guard refuses even though both orders agree. |
| 124d | Model | Exhaustive | None | Winner index alone and number of exact row probes relative to the shortest certificate on the realized input | For two rows in [0,2], vary the winner and rival together. For any m, fix row zero at zero and bound the others in [0,1] to see why the ratio need not be sharp on every box. |
| 124e | Model | Sample | None | Winning index and the number of exact row values needed to certify it, with and without the winning value | Compare which two summaries need no score probes. A count that cannot distinguish the rivals from their leader must not yield an invented minimum. |
| 124f | Model | Mixed | None | Single-rounded BF16 result with one question before the addend message | Group any t of the threshold questions. Test zero and the hidden powers from both signs. Try to distinguish all t+1 required answers with t replies. |
| 124g | Model | Exhaustive | None | BF16 word given the full rounded product, rounded sum and addend message | Use addends `0000`, `0001` and `8001`. Try to merge a pair over the two fixed products. Then compare only the high halves on `08a9 3fe7 0180`. |
| 124h | Model | Mixed | None | True, false or refusal as a function of the center word | At length three test `3eaaaab2`. Returning true, refusal for four ranks and false needs two cuts on the center despite only one on the exact sum. Try a jump across two adjacent boundaries. |

### Which choices must stay together?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 127a | Model | Sample | None | Set of possible joint traces, with one choice shared within each group | Use three bits of even parity. All pairs vary independently, yet independent picks can produce odd parity. |
| 127b | Model | Sample | None | Possible returned bits after two comparisons against one half | Let one iteration choose 0 and the other choose 2. The unary comparisons are each possible but the XOR changes. |
| 127c | Model | Sample | None | Answers returned when each comparison can see a different rank | Allow ranks 0 and 2. A test for equality to 1 must be able to return true. Then use the four-rank example with a dead leaf to test the depth claim. |
| 127d | Model | Sample | None | Answer and ordered questions and replies on one selected token | Require an exact trace length rather than a maximum. Dropping a private query can then violate the constraint. Check the extracted trace against full runs. |
| 127e | Model | Sample | None | Whether some one token justifies the complete answer | Take one bit from each of two tokens and return XOR. Cartesian products of sets of bits pass. The set containing only 00 and 11 refutes the construction. |
| 127f | Model | Sample | None | Public input, success or failure and the return value on success | Pool calls on bits and substitute negation for identity. Then erase an input or hide an abort before checking the successful returns. |

### The first maximum after normalization

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 128a | Model | Sample | None | Least index attaining the maximum rounded probability | Compare +1 and −1 as peaks. Only the former admits a predecessor at distance 2^−24. Demand actual rows with the requested index even when k is the last position. |
| 128b | Model | Sample | None | First index under each normalization, including the tie rule at signed zeros | Use −2^−24, 0 and −2^−21. The direct quotient can tie where reciprocal multiplication separates the two leaders. Try −0 before +0 in the peak scan. |
| 128c | Model | Sample | None | Tie versus strict loss at the largest rounded probability | Use the eight denominators with direct peak word 00200001. Then try D = 2^126, where multiplying the predecessor of one by the rounded reciprocal ties. |
| 128d | Model | Sample | None | First normalized winner after an arbitrary continuation | Take different candidate pairs with subtotal two and choose the continuation that separates them. At m = 2 check the two pairs sharing a code have distinguishable subtotals. |
| 128e | Model | Sample | None | First index, distinguished from the denominator and the probability at that index | Use eight copies each of −1 and 1/2 then sixteen ones. Split at 16. The maximum probability must move by one step while the first winner stays 16. |
| 128f | None | Sample | None | First maximum after normalization for retained and rescaled logits | For each rescaling reconstruct every probability and compare the two leading positions. Reusing only a top logit masks the switch. |
| 128g | Model | Sample | None | First winner and the complete set of maximizing positions on a common weight row | Use weights (1, 1−2^−24) and D = 403ffffe. Only the mask changes. Reverse the weights. Then set the multiplier to the smallest normal to attack the strict endpoint. |
| 128h | None | Mixed | None | First index for each arithmetic program and actual rounded weight class of each shift | Displace an endpoint by one binary32 step or omit a shifted word. Repeat the comparison with a changed tie rule. |

### Exact queries under a work budget

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 129a | Model | Sample | None | First maximizing index and probe count, with the score hidden from the caller | Keep the leader fixed at zero and let every later row range from zero to one. Each rival’s upper rank beats the fixed leader’s ceiling. The worst-box ratio would overstate the cost. |
| 129b | Model | Sample | None | Expected excess probes on each realized input as a function of the number of trees with positive mass | Raise the last rival of a tree that skips the floor leader. A second survey can put that rival first. Constrain draw weights to tickets separately. |
| 129c | None | Sample | None | Support needed to meet an expected probe budget at each input | Assign 79/96, 2/96, 64/96 and 0 excess at sizes one through four. Test feasibility with three and four trees. |
| 129d | Model | Sample | None | Vector of expected probe counts over all realizations of one box | With floors zero, ceilings (2,1,2,1) and scores (1,0,1,0), finishing both surveys wastes work. Change the order and check every input, including ties. |
| 129e | Model | Sample | None | Least winner and expected price above the cheapest certificate at every input | Make a tree query a rival twice. Map by first visits on the floor path. Check the all-weak, raised-leader and every raised-pair adversary, including free queries. |
| 129f | Model | Sample | None | Minimum worst-case relative or additive excess over an index certificate | Give the leader price four and two middle rivals price one each. The optimal relative excess is 6/19. Drop the all-weak test on a cheaper leader to challenge the maximum. |
| 129g | None | Sample | None | Number of distinct trees or survey permutations needed to reach the optimum | Use prices (1,2,3,8) and leader price 14. Check every triple of orders. For (1,1,2), compare the two-order prefix optimum 14/5 with 11/4. |
| 129h | None | Sample | None | Worst relative price for a policy using at most a given number of distinct trees | Price the leader at four and both rivals at one. With two trees the all-survey excess is 3/8. Reserving one place for score search costs 2/5. |
| 129i | Model | Sample | None | First winning index and worst-case expected cost relative to the realized minimum | Take binary scores on two rows and prices in [0,1]. Either first query can be costly when the other row would certify the result for free. |
| 129j | Model | Sample | None | Least worst expected extra price at fixed draw weights | Set the floor leader price high and its raised price low while making middle rivals expensive throughout. Try the same reduction with a relative allowance. |
| 129k | Model | Sample | None | Expected price divided by the minimum index certificate price on each input | For q = 3, R = 2, compare 17/11 with the optimal hidden 27/17. With the paid-price weights, ignoring prices can cost 19/11 on 1001 and 21/11 on 1000. |
| 129l | None | Sample | None | Sharp worst price ratio and number of trees attaining it | Divide prices four and five by four. On all-zero scores at prices (5,5,4) always switching on a costly reply overspends. Check the five-tree lottery and the lower bound on support. |
| 129m | Model | Sample | None | Expected probe count for a minimizing label divided by expected certificate size | Couple the high leader with weak rivals. Test whether the same two policies retain the factor. Keep the completions of probability zero when checking correctness. |
| 129n | Model | Sample | None | Expected two-cover cost relative to expected certificate size | With three rivals, change one floor to move the cutoff from 1/9 to 1/3. Check both sides and equality at the cutoff. |
| 129o | None | Sample | None | Expected number of exact probes needed for a minimizing label | Give a high leader and two weak rivals three parts of mass, and each single strong hit with low leader one part. Couple all shared weak answers before fixing the seed. |

### An experiment on Apple silicon

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 130a | None | Mixed | None | Digest over denominator records in order, and actual words on the edge panel | Use the smallest normal as a multiplier. The exact product with the predecessor of one lies halfway to the previous subnormal. Nearest-even chooses the normal. |
| 130b | None | Exhaustive | None | Weight class, maximizing mask and first winner in each 16-way row | Use the cutoff 33000000 from correct rounding. In the strided layout it misses 11,629,079 masks even though every first winner agrees. |
| 130c | None | Sample | None | First winner under the two normalizations with reduction order fixed by the positions | Keep the tail b5900000 and change only its position. Check for both denominators 403ffffb and 403ffffc. Shift the offline cutoff one step in each direction. |
| 130d | None | Census | None | Number of incorrect first winners for each specified view | Group the rows by the visible fields and count minority labels before testing an attaining rule. Accidentally exposing the denominator makes the game easier. |

### What can an image reveal about a buffer?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 131a | Model | Sample | None | Final storage as a function of initial storage | Repeat a destination so the same visibility bit can refer to two different writers. Then repeat a source to hide a changed read. |
| 131b | Model | Sample | None | Number of cuts in a replacement, or Boolean tests to verify a given function | Remove a necessary negative interval and add a forbidden cut. For an unforced positive, take all allowed points outside it. |
| 131c | Model | Sample | None | Equality of the target final-memory function | Change the boundary at a row absent from the accepting path. Give the whole-image tester only a final checksum. |
| 131d | Model | Sample | None | Complete sequence of fresh and propagated rows, ignoring the first decision | At an unexposed step flip just the choice. Both recurrences will have the same state thereafter. |
| 131e | Model | Sample | None | Decisions before rows 1 through n−1 | Keep an ordered subset of possible fresh rows with one common color after each query. Allowing arbitrary two-pixel binary templates would already give four labels. |
| 131f | Model | None | None | Visible effect of one marked input and output of the two fixed templates | Try the least positive float32 mark at size three. For integer output compare a one-pixel row with a three-pixel row. |
| 131g | None | Mixed | None | All binary output rows and decoded partitions | Compare with a missed final cut and with any extra cut. Swapping digit responses must change a recovered row index. |
| 131h | History | Sample | None | Final output words for two virtual views of shared file storage | Use one mapping as the control and then split the mappings without changing the underlying file or the offset. |
| 131i | Model | Sample | None | All fresh or copy decisions on rows 1 through n−1 | Choose the initial positions in the interior. Give them all copy answers. Compare a message at the leaf with a bit that can change a query. |
| 131j | Model | Sample | None | The selected bit and all seven ternary replies | Exhaust all 64 cut masks. Require disjoint observations within each branch. In the late case take the largest reply class of the best single query. |
| 131k | None | Exhaustive | None | Recorded row labels and simulated extra replies | Group the masks without seeing their boundaries. Within each group, independently check that the hidden choices are exactly a Boolean cube and the reconstruction matches the original masks. |
| 131l | None | Sample | None | Number of profiles giving the same observed path | Use four rows with the decision at row two known. Compare a copy to a fresh row. Allow later actions to depend on replies from all segments. |
| 131m | None | Exhaustive | None | Largest child class inside each fixed prefix reply | Reverse the two binary digits on four rows. Equal final coverage can conceal a suboptimal first observation. |

### A uniform filter in its caller

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 132a | Model | Sample | None | Final image, frame and required scratch space | Place a tile across an outer slice. Leave one scalar tail line after a group of 16. |
| 132b | Model | None | None | Words copied back after one visit and the cursor where scalar processing resumes | Let the output buffer clobber an unprocessed input tail. Checking disjointness for complete groups alone is insufficient. |
| 132c | None | Sample | None | Mapped helper, visit sequence including short blocks, output and bindings | Skip the helper for a short visit. Change the ownership check, reflection or a slice offset without touching the callee. |
| 132d | History | Sample | None | Computed quotient before conversion to float32 | End with five copies of the largest finite word and introduce a large rounded difference earlier in the scan. |
| 132e | None | Sample | None | End seconds, monotonic elapsed time and exclusion history | Preserve the mixed clock sources. Check the original acceptance condition on every part, including the failure. |
| 132f | None | Sample | Measured | Complete structural similarity score or component labels and count, then elapsed time | Compare each photograph with all three stock builds separately. Count native helper visits, including short groups. Add labeling to the same disk filter and check whether the gain survives. |
| 132g | None | Sample | Measured | Elapsed time on the shared test domain, split by compiler and build | Remove the visit checks. Compare with the previous patch under both compilers. Substitute identical code and include an operation that cannot reach the helper. |
| 132h | History | Sample | None | Every output word after one in-place horizontal uniform filter | Make the first and last virtual pages refer to the same file offset. Restore distinct pages with equal initial contents. Check the fourth column after the impulse in both layouts. |
| 132i | Model | Sample | None | Complete sequence of rounded binary32 output words across all rows of a visit | Swap outer and inner residue pairs on a length divisible by five, then test a length with gcd at most three. Try dropping the uniform-pair rule in the finite signature check. |
| 132j | Model | Sample | None | Final physical word at each aliased destination cell after vertical strip scatter | Widen the vertical strip by one word past `cap(P, W, H)` and redirect only the second page onto the first. Compare with a width whose stock visit capacity sits below `cap`. |
| 132k | None | Sample | None | Output words across overlapping, repeated-page, scatter and boundary cases, plus per-visit native trace counters | Run nearest-mode in-place `(32, 1024)` across both stock visits and verify `same_base` stays set after the first cursor advance. Flip the expected in-place bit or test a non-finite input. |

### Least active reads after a BF16 conversion

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 133a | Model | Sample | None | Number of possible correction symbols per word | Use positive magnitudes 65,535 times k for k from 0 through 128. They share a hardware result and require different gradual answers. |
| 133b | Bytes | Sample | None | Active post-probe dword reads before either store | Omit a genuine zero from the mask. The output may remain correct until a change to that one input preserves the probe and changes the required answer. |
| 133c | Bytes | Mixed | None | Final memory, return and register contract | Probe every four-group pattern of success and failure with an extra tail word. Start the output three bytes before the source. |
| 133d | None | Sample | Measured | Elapsed time per checked conversion and exact output words | Include the full suffix fallback as well as probe64, the pinned ggml CPU conversion and alternative schedules. Retain inconclusive cells and losses. |
| 133e | None | Sample | Measured | Difference of baseline-to-masked time ratios in matched configurations | Move the single ambiguous lane from the first group to the last. Cluster or disperse the same 64 ambiguous words. Check each input identity before accepting its time. |

### Which bits must survive a GPU call?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 134a | Model | Sample | None | Minimum message alphabet preserving the paired host return word | Use saturated quiet tags. Require negative nonzero arguments of exponents 1, 2 and 252 to share the canonical tag. At larger budgets try a missing XOR difference. |
| 134b | Model | Sample | None | Minimum shared alphabet for a specified public byte | At positive infinity first try the ordinary tag. Then send the negative sign instead. Check whether the public label agrees with the required quiet representative. |
| 134c | Model | Sample | None | Total bits needed to recover the two host answers under parity restrictions | Identify 7f800001 with 7fc00001 in any saturated code. With two linear parts this also merges positive infinity with 7fc00000. |
| 134d | None | Census | None | Maximum number of distinct required answers for a fixed view and reply | Mix the quiet bit with a payload bit using mask 400001. Counting labels on quiet inputs alone predicts too few symbols. Also try repeated rows. |
| 134e | None | Exhaustive | None | Exact host word by function and input, four NEON words and one Metal word | Change the sign of a canonical logarithm answer on all paths. Equality, normalized sums and the decoder can all miss it. Require the direct predictions to fail on both processors. |
| 134f | None | Exhaustive | None | Raw input echoed by the device, output words and errors for three codes | Count the difference at each sine infinity. A change that treats every marker as an input NaN would misclassify both. Omit both writes at `sinf(+0)`. A zero-filled buffer would pass. Check the devices at both endpoints with the new initial values. |

### Does the C expression have the meaning used in the proof?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 135 | History | Sample | None | Definedness of the exponent calculation before interpreting its bit pattern | At 0.5 the shifted operand is −1. Compile without signed wraparound assumptions and require a shift diagnostic on the historical header even if object bytes agree. |

### Do different scalar builds agree on the raw words?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 136a | None | Exhaustive | None | Raw IEEE words returned by 100 unary entries, two disjoint outputs and the final shared output | Substitute positive zero at the negative zero input to `exp2f` on all paths. Verify that the argument check fails even though the answer is unchanged. Also replace the instrumented object with a plain build. |

### One message for a packet of input words

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 137a | Model | Sample | None | Minimum private alphabet for all allowed vectors of host words | Try negative infinity and either zero-payload quiet NaN in two positions. Each call alone has three answer vectors. The same message for both needs five with constant public bytes. |
| 137b | Model | Sample | None | The number of public-equivalent words requiring distinct host answers across positions | Hide a difference other than sign at width 31. Translate it to a collision that hides a NaN position and count every legal mask. |
| 137c | Model | Sample | None | Private storage after accounting for the positions revealed by public labels | Size the private alphabet for a fully occupied nonzero label, then force every label to be ordinary. This can make the missing positions the bottleneck. |
| 137d | Model | Sample | None | Least sufficient alphabet at each specified budget | Use five tags, one other label and one position. The endpoint maxima at zero and four conceal the interior optimum of three. Test a certificate that changes the forced count across endpoints. |
| 137e | None | Sample | None | Raw logarithm words after recovery from messages saved before device execution | Suppress the positive canonical tag. This call cannot detect the loss. Try the other device. Also substitute a constant GPU marker and inspect the finite guards. |
| 137f | None | Sample | None | Raw sine words after recovery from messages saved before device execution | Suppress the negative canonical tag. This call cannot detect the loss. Try the other device. Also substitute a constant GPU marker and inspect the finite guards. |
| 137g | Model | Sample | None | Exact storage conditional on the positions of exceptions | Choose a largest class in each block simultaneously. Give each occupied block one zero or one unit tag so that the public records coincide. |

### When must the producer commit a public field?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 138a | Model | Sample | None | Final message cost given all fields emitted by their deadlines | Combine a three-to-two stage with a two-to-three stage. Products of alphabet sizes agree. Force both continuations of two colliding first inputs. |
| 138b | Model | Sample | None | Minimum private symbols under a change only in public write deadlines | Try five tags from an eight-symbol alphabet. Truncate the final state for the all-sevens input. Joint encoding still fits in one bit, but the header schedule requires three symbols. |

### Which tests distinguish all the edits?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 139a | Model | Sample | None | Entire verdict function of the hidden configuration | Take masks {a} and {a,b}. Waiving just b and waiving nothing give identical answers, despite differing configurations. |
| 139b | Model | Sample | None | Minimum distance between verdict transcripts of inequivalent waiver sets | Compare waiving one whole essential mask with removing its private site. Collapse all replies into one bit per batch and try the same argument. |
| 139c | Model | Sample | None | Transcript of one chosen configuration against all observably different ones | For the all-pass target, a probe with mask {a,b} certifies both sites even if individual probes are essential for unrestricted identification. |
| 139d | Model | None | None | Number of queries along a realized path identifying the state | Allow a question about both factors that no individual switch can disable. It may invalidate the separate rounding of the two budgets. |

### What the erased result misses

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 140a | Model | Sample | None | Guard bit and optional cube-root word for each input | Move the final cast across the shift at 0.5, or move the leading-zero count before the return at negative zero. Demand the same total word and different guard outcomes. |
| 140b | Translation | None | None | Shift counts and mathematical products of the individual left operands | Inspect the exact operands at 6ef9be45 and 6f79be45. Dropping the upper bound on the folded distance loses the signed packing argument. |
| 140c | Certificate | Exhaustive | None | Per-entry result words, shift reach and hypothetical signed failures on the same input | Project each batch back onto each individual entry. Swap negative-only and overlapping rows, lose a paired output, or confuse two shifts on the same line. |
| 140d | Model | Census | None | Partition of policies by the entire per-call verdict function | Waive only the normalization shift at site 101. Check that every query on that path can meet at most one selected obligation of the packing bound. |
| 140e | Model | Census | None | Minimum worst-case number of questions with one merged pass bit per input | Distinguish the policies waiving no site and only 101 through j0f. Their merged replies agree everywhere. Drop a question from the list expected by the kernel. |
| 140f | None | Sample | None | Early-refusal bit per entry and raw outputs on success | Disable the negative-zero check or omit a logf call. A skipped pass can otherwise leave a perfect-looking vector. |

### Mean cost and worst-case limits for test suites

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 141a | Model | Exhaustive | None | Coordinates fixed by the result and actual path length | Maximize the exponential over identifying conjunction trees for all 4,140 partitions and eight layers. Allow a negative question or correlate the bits and recover all three below the stated mean. |
| 141b | Model | Exhaustive | None | Full merged verdict function, mean and maximum questions | Charge each of the 900 answer patterns by its number of policies. Try corrupting the schedule, weighting patterns equally, and dropping or merging questions. |
| 141c | Model | Sample | None | Branch chosen from earlier pass bits, terminal answer class and number of completed calls | Swap the first branches, return the refusal polarity, send a non-Boolean reply or silently shorten a batch. |
| 141d | Model | Exhaustive | None | All AND verdicts, coordinates determined in each fiber and mean questions | Try a triangle of pair tests. The size of every fiber is a power of two, but the four-point all-fail fiber is not a subcube. Try two different prerequisites for the same site. |
| 141e | Model | Mixed | None | Mean single-call or merged-verdict cost and the tally of sensitive flips | Split an inseparable pair or merge distinct columns. Count a sensitive but undetermined coordinate on the all-fail vector. Preserve multiplicity under projection. |
| 141f | Certificate | Mixed | None | Full verdict patterns and the length of each query path | Keep the Bessel pair false while changing its normalization bit, sometimes by changing two checks. Treat overlapping extra obligations as disjoint or silently shorten a vector. |
| 141g | Model | Exhaustive | None | Number of single-bit flips changing the result, attainable means and optimal first moves | Give the search every possible AND. The triangle still has a strict gap. Break a pair apart only after an earlier answer, and keep a case with an eligible first question and a dead end. |
| 141h | Certificate | Exhaustive | None | All three verdicts, with a fixed prior and two different sets of permitted binary questions | Ask if all three verdicts are false. That question is unavailable to the AND tree. Increase the mass at zero and compare the cost to the fixed sites again. |

### Verifying the nearest word with exact comparisons

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 142a | Model | None | None | Accept a fixed finite magnitude | At the candidate itself, skip one adjacent cut and move just beyond it without changing any response on that path. |
| 142b | Model | None | None | The sign of the residual and equality to a finite rounding cut | Try a dyadic tie at odd precision. For binary32 include the negative input, the zero result boundary and the last finite cut. |
| 142c | None | Mixed | None | The candidate word, both residual signs, tie and acceptance decision | Give the upper odd neighbor the lower tie. Truncate the input line or supply an extra token. |

### What a widened sum and square root lose

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 143a | Model | None | None | One direct result word and the staged result for any ordered pair of binary32 words | Reverse both legs, include a subnormal leg, drop one endpoint at the change of sum spacing or count the overflow cut twice. |
| 143b | None | Exhaustive | None | Complete sorted stream, direction of each error and strict upper and lower bounds on its size | Change the inclusive cut to a strict one. Skip a known miss. Search all errors again at a resolution finer than their excess over half an ulp. |
| 143c | Model | Exhaustive | None | Minimum possible number of wrong binary32 words for each retained observation | Make a true tie and two opposite answers share both words. Count each scale before pooling by the retained word. Compare with an independent suffix update. |
| 143d | None | Mixed | None | Sum, root, provisional word and final words on each scale, sign and order | Broadcast a single lane, repeat a scale or substitute the next valid disagreement for the first one. Check that each diagnostic distinguishes these from an arithmetic miss. |

### Exact tests for an unknown range-reduction table

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 144a | Model | Sample | None | The evaluations, widths and initialized reads of each selected path through the quadrant and fraction | Remove the conditional at aligned loads, omit the final lookahead write or weaken a finite-input guard. Try detecting all three using output comparison alone. |
| 144b | Model | Mixed | None | Low quotient bits and the interval of preserving constants, first failures on both sides and their multiplicities | Shift the constant far enough to hide a quotient change at one input. Clear eleven bits at exponent 230 or set all ten at exponent 234. Drop the low result bit. |
| 144c | Model | Sample | None | Worst-case number of adaptive questions to determine agreement with every product slice | Try using one query to exclude both neighbors of the last window while reserving the other query to distinguish the top bit. |
| 144d | Model | Sample | None | All trig product observations, and the worst-case number of questions to verify their equality | Change the view by 2^128 and ask only at the first and last exponents. Flip low bits 13 and 14 together after testing each in isolation. |
| 144e | Model | None | None | The accepting path length with an explicit promise on the hidden table | Keep the leading word zero and try any third trig question. Find two product increments in one half interval. In the shared problem try to see the upper neighbor one shift earlier. |

### When can a rewrite reuse a frozen operand?

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 145a | Model | None | None | One bit per invocation with a single source witness for all uses of that bit | At a fixed prestate, try to assemble a tuple outside the legal set. Test membership in that set as a Boolean observation. Check that a legal target choice exists. |
| 145b | IR | Sample | None | Exact argument attributes, one live freeze per argument, unmasked returned bit and separate masked result | Strengthen just one argument to noundef or duplicate the last read through a second freeze. Try replacing the inclusive literal by its successor. Delete a named theorem before replay. |
| 145c | IR | Sample | None | Returned comparison bit for each choice, with and without a restriction on the denominator | Make the two freezes choose different words. Check whether their recombination lies in the legal set. Test the source on every allowed choice before calling the target answer impossible. |

### Narrow formats

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 001 | Model | Exhaustive | None | Quantized byte and nearest integer multiplier | Check adjacent threshold pairs. At 513 the two binary32 quotients differ before quantization. |
| 002a | Model | Exhaustive | None | BF16 word including quieted NaN payload | Check both signs at magnitudes `00008000` and `00008001`, then a NaN with only low payload bits. |
| 002b | Model | Exhaustive | None | BF16 word before and after the subnormal lift | Check the halfway tie at `00008000`, the first mismatch at `00008001` and both signs of the largest subnormal. |
| 002c | Bytes | None | None | BF16 return word, output bytes and return state | Change the tie constant in the [scalar code](../AsIf/X86/BF16Scalar.lean) or the row tail mask and recheck the decoded text and write bounds. |
| 002d | Bytes | Sample | None | Linked row bytes, selected address and BF16 output words | Change the mapped routine or the selected address in the [dispatch replay](bf16.md#which-routine-was-timed). |
| 003 | Bytes | Exhaustive | None | BF16 output bytes and final memory of each dispatch | Perturb the captured descriptor range, then try the last active lane beside an inactive one. |
| 007a | Model | None | None | Binary16 or BF16 FMA result with signed zeros and NaN class | Replace round-to-odd by nearest-even on binary16 `6e00 3c03 0400`. The result changes from `6e05` to `6e04`. |
| 007b | History | None | None | Lowering success or refusal for `as-if-odd` | Enable software floating point alongside the hardware features and require the pass to decline. |
| 008a | Model | Census | None | BF16 FMA word with prescribed wide NaN narrowing | For factors `3fc0 3f83`, addends `0000` and `0001` share the same sign, exponent and wide result but require `3fc4` and `3fc5`. |
| 008b | Model | Census | None | Double-rounding error count and ordered finite triple count | Omit the smallest nonzero product group or the positive-zero addend. The recount must reject the incomplete total even when the error count is unchanged. |
| 008c | Model | None | None | Minimum intermediate precision for identical finite BF16 FMA words | Round `7f40 3f81 8001` through precisions 260 and 261. Only the latter preserves the direct result. |
| 008d | None | None | Measured | Paired BF16 row speed ratios by baseline and working set | Use the handwritten two-FMA baseline. The packed candidate loses every hot block in both sessions. |

### Comparisons without the operation

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 004a | Model | None | None | Ordered square-root comparison bit | Try `x = −1, y = 1`. The unguarded product test is true while the ordered root comparison is false. |
| 004b | Model | Sample | None | Comparison predicate after a rounded chain | At a zero threshold, divide by 320 and check both signs of zero and the last subnormal inputs that round to zero. |
| 004c | Model | Sample | Measured | Silence decisions, emitted samples and paired FFmpeg graph times | After 320 zeros use `3e372dbf` and 0.5 at threshold 0.01. Ordinary squaring emits an extra sample. |
| 005a | Model | None | None | Strict ordered quotient comparison bit | At `x = 1, y = 0` an unadjusted residual sign gives the wrong answer for the denominator `RN(y−x)`. |
| 005b | None | None | Measured | Paired speed ratio against vector division | Count paired blocks with an arm below the planned 0.5 ms. This affects 136 of 180 blocks. |
| 005c | None | None | Measured | Midpoint-product speed relative to binary32 division | Keep the threshold at `0.3f` and count losses across layouts. All 180 paired blocks lose. |
| 005d | None | None | Trial | Root and quotient speed ratios by host and vector width | Repeat the quotient test in binary64 on the M4 Max. The fold loses every paired block at 2,048 elements. |
| 006a | Model | None | None | Ordered survivor indices after non-maximum suppression | Compare a binary32 IoU of 3/10 against binary64 `0.3` and widened `0.3f`. The kept lists must differ. |
| 006b | None | Sample | Measured | Paired operator speed ratios for the captured NMS calls | Compare the forward candidate with the reverse scan. Forward reaches only 0.752–0.784× its speed. |
| 006c | None | Sample | Measured | Paired end-to-end detector speed ratios and losing blocks | Retain NMS in the complete Faster R-CNN graph and count losses against the installed wheel across both layouts. |
| 009a | Bytes | None | None | Rounded norm comparison bit and ambiguous-lane tag | Force halfway cases of both parities and require the fallback to settle every ambiguous lane. |
| 009b | History | None | None | Binary32 norm word and fallback mask | Use `4b100bfd 454007fe`. Unguarded widening gives `4b100bfe` instead of `4b100bfd`. |
| 009c | History | None | Measured | Hot-row speed ratio against scalar glibc by link order | Reverse link order and measure the scalar baseline separately. Its time rises from about 2 ns to 7.7–8.1 ns. |
| 010a | Model | None | None | Ordered cube-root comparison bit | Use `cbrt(27.0) > 3`. The glibc build in the study returns a cube root one step above 3. |
| 125a | Model | Sample | None | Boolean predicate for the rounded expression, including unordered inputs | Check SiLU at negative infinity. The staged calculation can produce NaN. Replacing it by one comparison against a positive threshold can give the wrong Boolean. |
| 125f | Model | Sample | None | Equality Boolean, including all NaNs, both zero signs and the two infinities | Allow just the exterior neighbors. Separate choices for the two tests can return true where every shared choice returns false. |
| 125b | Model | Sample | None | Which of two probabilities wins after rounded normalization | Try `3e7fffff` followed by `3e800000`. The difference is −2^−26. Both probabilities become 0.5, reversing the winning index. Compare with a large gap. |
| 011a | Model | None | None | Ordered comparison bit from the input rank | Drop the domain test in `log(x) < c` and try a negative input. An unordered result must remain false. |
| 011b | History | None | None | Call retention and comparison bit under contract opt-in | Use the [local definition](../tests/llvm/adversarial/shadow.ll) of `sechf` that returns 2. Its name alone must never enable the fold. |
| 011c | History | None | None | Ordered predicate for an abstract integer cut | Remove the domain guard and use an input below the domain. `lower_guard_needed` exhibits the failure. |

### Roots and reciprocals

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 018a | None | Exhaustive | None | Count of binary32 words where staged and direct inverse roots differ | Compare `3f800001`. The staged answer is `3f800000` and the direct answer is `3f7fffff`. |
| 018b | None | Exhaustive | None | Direct inverse-root word, signed special values and quiet NaN class | Change the exponent shift from 23 to 22. Remove the low nibble mask so the first nonzero phase repeats lane assignments. |
| 018c | History | Exhaustive | None | Stored midpoint square and sign of the rounded residual | Add the exact values of `3e801001` and `32801000`. The sum is 2⁻⁵⁰ below the square of the midpoint above `3f000800`. |
| 036 | Model | None | None | Nearest-even binary32 reciprocal and signed seed error limits | For denominator `3fffffff` try seeds `3efff000` and `3f000801`. Both endpoints give `3f000000`, one step low. |
| 037 | Certificate | Exhaustive | None | Staged binary32 inverse-root word and vector fallback choice | Remove the bias at input `407fffff` and seed `3f000000`. The result is one step low. |
| 038 | None | None | Measured | Paired staged throughput relative to native square root and division | Switch to a dependent chain. The fixup variant reaches only 0.655–0.656× native speed. |
| 039 | None | Mixed | Measured | Staged binary32 output words and paired speed relative to stock LLVM | Keep the force kernel in both sessions. The pass loses every paired block in each. |
| 040 | Model | Exhaustive | Measured | Staged binary32 word and paired speed by lift and operation | Separate square root alone from the staged pair. The 2.419–2.423× conversion result is for square root alone. |
| 041 | Certificate | None | None | Nearest-even binary32 reciprocal and failing endpoint seeds | At `3fc100c1` the two endpoint seeds `3f29c79f` and `3f29c7a2` both give `3f29c7a1`, one step high. |
| 042 | None | Exhaustive | Measured | Staged binary32 result words and paired T4 feedback speed ratios | Switch both upward corrections to nearest with the device’s rounded root. The T4 record shows 230 wrong words. |
| 048 | Bytes | Exhaustive | None | Direct binary32 inverse-root word in each lane and leaf return state | Set MXCSR to `5f80` and use `3f800001`. Rounding up gives `3f800000`, one word above the direct answer. |
| 054 | Bytes | Exhaustive | None | Direct binary32 inverse-root word after the rounded binary64 product | Set MXCSR to `1fc0` and use `00000001`. With DAZ enabled the 47-byte leaf returns a NaN. |
| 049 | Model | None | None | Direct inverse-root word after each seven-operation correction | Use 3/8 as the second formula’s coefficient at `x = 407ffffe`, `g = 3effffff`. It fails. |
| 050 | History | None | None | Compatibility of one affine correction with three required output words | Hold the input at `3fba2a39` and include both seeds `3f54460d` and `3f54460a`. A test with one seed per input misses a constraint. |
| 051 | Model | None | None | Minimum number of passing input probes for the short correction | Omit `000ed323`. A deterministic estimate function can change its seed only there, satisfy the bound and fail the short correction. |
| 052a | None | None | Measured | Median paired T4 force-kernel speed ratio and losing blocks | Compare the paired median with the ratio of medians, 1.218×. The candidate loses 13 of 90 blocks. |
| 052b | History | None | None | Reader acceptance of archived T4 listings and register mutations | Rename `R33` to `R7` in force arm 2 at tile 128 and unroll four. The reader must reject the overwritten loop counter. |
| 053 | Model | Exhaustive | None | Reduced-kernel inverse-root word, signed special values and NaN class | Exercise the smallest positive subnormal and check the estimate bound on the reduced operand after lifting. |
| 055 | Model | Exhaustive | None | Unscaled inverse-root word and errors of hardware seeds and refinements | Try `00000001` without the AVX2 lift. `VRSQRTPS` treats the subnormal as zero. |
| 056 | History | None | Measured | Paired AVX-512 speed relative to reduced and serial wide kernels | Compare directly with the reduced kernel. The unscaled kernel loses every hot block across both link orders. |
| 057 | Model | Exhaustive | Measured | AVX2 inverse-root word and lift speed relative to multiplication | Switch from all-subnormal to ordinary hot rows. Conversion gives 0.998–1.002× and subtraction 0.996–1.003×. |

### Elementary functions

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 025a | Translation | Exhaustive | None | Rounded binary32 results and exceptional classes for 100 unary functions | The inherited `j1f` gave `00000002` at `00000003`. Require the repaired result `00000001`. |
| 025b | None | Exhaustive | None | Result words, NaN class and candidate quiet bit for 36 unary functions | Plant a one-bit change in a finite result and require the comparator to report exactly that input. |
| 025c | None | Exhaustive | None | AVX-512 lane words relative to scalar results | Present identical signaling NaNs and require rejection. Move the same input through all 16 lanes with a subnormal neighbor to test dependence on lane placement. |
| 025d | None | Exhaustive | None | Four NEON lane results and 64-bit output digests for 100 functions per build | Delete the NEON vector-only defect while retaining the scalar digest defects. The archive reader must reject this weaker control. |
| 025f | None | Exhaustive | None | Binary32 result words and exceptional classes for the other 64 unary functions | Omit the block with a planted error. Repeat three interpolation points as check points or move a special case into the formula count without changing the total. |
| 025g | Translation | None | None | Binary32 cube root, signed zeros and canonical model NaN | At `80000000`, a result of +0 would violate the signed-zero clause even though the real values agree. |
| 025h | Translation | None | None | Nearest binary32 power of two, including subnormal results | At −150, 2^x is halfway between +0 and the smallest positive subnormal. Ties to even select +0. |
| 025i | Translation | None | None | Binary32 exponential, ELU, hyperbolic and reciprocal-root results | Compare `rsqrtf(−0)` with `rsqrtf(+0)`. The infinities must have opposite signs. |
| 025j | Translation | None | None | Binary32 trigonometric values, signed zeros and tangent pole signs | At x = 0.5 and 1.5, `tanpif` gives +∞ and −∞ respectively. |
| 025k | Translation | None | None | Binary32 base-2, natural and base-10 logarithms | Both zero encodings must return −∞, while the smallest negative subnormal must return NaN. |
| 025l | Translation | None | None | Binary32 reciprocal cube root, shifted roots, norm, Lorentz factor and softsign | At −1, `rsqrt1pf` returns +∞ whereas `sqrt1pm1f` returns −1. |
| 025m | Translation | None | None | Binary32 inverse trigonometric values, Cauchy density and arctangent ratio | At either zero `atan_over_xf` must return 1 despite the quotient’s zero denominator. |
| 025n | Translation | None | None | Binary32 hyperbolic functions, inverses, ratios and derivative | The nearest word above +1 gives NaN for `atanhf`, while +1 itself gives +∞. |
| 025o | Translation | None | None | Binary32 density, log-density, distribution and Gaussian exponential results | Use a tail where the normal density rounds to zero and check the finite log-density directly. |
| 025p | Translation | None | None | Binary32 activation, derivative, ratio and probability-transform results | At `c1ffffff`, the inherited `exprelf` returned `3d000001`. Require `3d000000`. |
| 025q | Translation | None | None | Binary32 error functions, normal probabilities, exact GELU, inverses and log tails | At `df800000`, the inherited `logndtrf` overflowed to −∞. Require the finite word `ff000000`. |
| 025r | Translation | None | None | Binary32 Bessel results for orders zero and one, including scaled I and K | At either zero, the K functions must return +∞ and the Y functions −∞. |
| 025s | Translation | None | None | Binary32 principal Lambert W, E₁ and exponentially scaled E₁ | Bracket −exp(−1) by adjacent binary32 inputs and test the transition from NaN to the principal real branch. |
| 025t | Translation | None | None | Binary32 shifted exponentials, shifted logarithms and the log ratio | The exact ties of `exp2m1f` at +25 and −25 must round to `4c000000` and `bf800000`. |
| 025u | Translation | None | None | Binary32 radian trigonometric values and normalized sinc | At −1, `sincf` must return +0. At −0 it must return 1. |
| 025v | Translation | None | None | Binary32 gamma, log absolute gamma, digamma and trigamma | At −1, gamma and digamma must give NaN, while trigamma and log absolute gamma must give +∞. |
| 025w | None | Mixed | None | Exact mismatching input, candidate and reference words, including the lane in which each occurred | Change the header and rerun the live comparison. A rejection due only to source identity cannot count as observing any wrong word. |
| 110a | Translation | None | None | Binary64 cube root and reciprocal square root, including signed zeros | `cbrt(−0)` must preserve −0 and `rsqrt(−0)` must produce −∞. |
| 110b | Translation | None | None | Singly rounded binary32 product plus addend and sign of exact zero | Test `fmaf(−0, 1, −0)` against exact cancellation of nonzero terms. The zeros must have opposite signs. |
| 110c | Translation | None | None | Exact binary32 truncated remainder and rounded two-dimensional norm | `fmodf(1, −0)` must give NaN and `fmodf(1, +∞)` must return 1. |
| 110d | Translation | None | None | Binary64 base-e and base-2 exponential results | At −1075, the exact power of two is halfway between +0 and the least binary64 subnormal. Require +0. |
| 110e | Translation | None | None | Binary32 power result including the sign for odd integral exponents | For x = 3f80049f the rounded cube is 3f800dde. Two rounded multiplies give 3f800ddd. Also test `powf(NaN, −0)`. |
| 110f | Translation | None | None | Binary32 quadrant angle including the signs on the branch cut | `atan2f(−0, −1)` must return rounded −π. Removing the sign of zero changes the result. |
| 110g | Translation | None | None | Binary64 natural and base-2 logarithms | Both zero encodings must give −∞. A negative nonzero subnormal must give NaN. |
| 110h | Translation | None | None | Binary64 sine and cosine of πx with prescribed zero signs | At −1 the sine must give −0. At −0.5 the cosine must give +0. |
| 110i | Translation | None | None | Binary64 radian sine and cosine after argument reduction | Exercise the reduction at `7fefffffffffffff` and compare both outputs against a higher-precision enclosure. |
| 110j | Translation | None | None | Definedness of the generated C operations for all 38 public functions | Remove one public function together with its definedness proof. An independent list of all 38 must still expose the omission. |
| 110k | Translation | None | None | Binary64 tangent in radians and tangent of πx with signed pole results | Check `tanpi(0.5)` for +∞ and `tanpi(1.5)` for −∞. |
| 110l | Translation | None | None | Binary64 decimal exponential, shifted exponential and logarithm results | `log1p(−1)` must return −∞. The next smaller binary64 word gives NaN. |
| 110m | Translation | None | None | Binary64 inverse trigonometric values in radians and in units of π | Test `acospi(−1)` for 1 and its next representable input below −1 for NaN. |
| 110n | Translation | None | None | Binary64 hyperbolic functions and principal inverse values | Check `atanh(−1)` for −∞ and the next input below −1 for NaN. |
| 110o | Translation | None | None | Binary64 fused result, exact signed remainder and rounded norm | Split (1+2^−52)(1−2^−52)−1 to lose −2^−104. Drop the FMA sticky bit. Check `fmod(−1, 1)` for −0 and `hypot(+∞, NaN)` for +∞. |
| 110p | Translation | None | None | Binary64 power and quadrant angle with signed-axis conventions | Compare `atan2(−0, −0)` and `atan2(+0, −0)`. Their correctly rounded angles have opposite signs. |
| 025e | History | None | None | Payne–Hanek exponent identity and conditional lookup result | Change a non-table result. The lookup lemma already assumes that this result is correct. |
| 077 | None | Exhaustive | None | Raw binary32 output words including NaN encodings across frozen builds | For `erfcinvf` both paths use the same object. Check its ledger independently before treating the comparison as corroboration. |
| 010b | None | Exhaustive | None | Cube-root output words and quiet-NaN classification | Seed the CPU reference at `3f800002` for input 1. A single correction still leaves it one word high. |
| 010c | History | None | None | Quiet bit of the Vulkan cube-root result on signaling NaNs | At `7f800001` the old RADV shader returned its input unchanged. A NaN-class comparison alone accepts it. |
| 078 | None | Exhaustive | None | Two differing scalar glibc `expf` words and the responsible contraction site | Toggle only the residual multiply-subtract in each contraction mask. The two affected inputs are `4202422f` and `c27c65d9`. |
| 079 | None | Exhaustive | None | Rounded `expf` words for six polynomial degrees and table sizes | Mix signs and exponents across lanes with the ledger’s permutation. Require zero differences from the rounded reference in each build. |
| 080 | Certificate | None | None | Lower bound on polynomial degree at each of six factor counts | For 16 factors, compare the evaluation bound against the exact gap. The rounded-down radius 2⁻⁵¹ alone is too small. |
| 081 | None | Exhaustive | Measured | Scalar-glibc word differences and paired throughput ratios for 4,096-element arrays | Against the other eight-lane table the observed ratios straddle one, with 122/360 losses. Verify rounding independently of agreement with glibc. |
| 126a | Certificate | Exhaustive | None | Direct and narrowed binary32 powers of two and scalar mismatch counts | At `bcf3a937`, narrowing selects `3f7ac6b0` instead of `3f7ac6b1`. In the [row test](../tests/oracle/exp2_row.c) the denominator stays fixed while the probability changes by one word. |
| 126b | Certificate | None | None | Direct and narrowed binary32 CDF and scaled erfc words | At `4a4ecf8b`, the binary64 midpoint `3e865921b0000000` narrows to `3432c90e` while direct rounding gives `3432c90d`. |
| 126c | Model | Exhaustive | None | Tail result words, mismatch totals and unresolved cuts | At `df800000`, squaring first gave −∞ in the [old log Φ branch](../tests/oracle/evidence/75a79f76.txt). The [correct word](../AsIf/Optimizations/ShiftedLog.lean) is finite `ff000000`. |
| 126d | Model | None | None | First failing binary32 magnitude, sine word and minimum dyadic fractional width | Changing the [JAX selector](../kernels/tpu/asif_scilin_tpu.py) from strict to inclusive would return `34c5fc46` at `33fc1538`. The [comparison](../tests/cross/jax_tiny.py) expects `34c5fc45`. |

### Ordered sums and normalization

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 063 | History | None | None | Narrowed binary32 mean of rounded squares | Move the first of `3f800000 3a5b6186 323504f4` last. The mean changes from `3eaaaab3` to `3eaaaab2`. |
| 064 | Model | None | None | Distance in representable steps between two nonnegative sums | Include subnormals and cross a binade boundary. Count +∞ as one step past the greatest finite word. |
| 066 | Model | Sample | None | Final binary32 sum or mean of squares | At width 2,304 put `3f800000 3a00ff02 323504f4` at 0, 1 and 33 and zeros elsewhere. Ignoring the guard changes `39e38e3d` to `39e38e3c`. |
| 067 | Model | None | Measured | Function value after narrowing the mean to binary32 | A span of exactly 2²⁹ binary64 steps can narrow to three words. Matching the two outer function values then misses the middle one. |
| 065 | None | None | Measured | Paired time ratio for 400 replayed RMSNorm calls | Force every row to fail the guard. All 180 paired blocks lose to the eight-row tiles. |
| 068 | None | None | Measured | Stock or tiled loop time divided by LLVM pass time | Force every guard to fail. The ratio falls to 0.923–0.924× against stock and 0.173–0.174× against the exact tiles. |
| 069 | Model | None | None | Absolute value difference between two signed reductions | Add 1 before copies of 2⁻⁵³ in binary64. Absorption attains the one-tree relative bound. Sharpness for two sums remains open. |
| 070 | Model | Sample | None | Serial binary32 result and guard decision | A zero endpoint can hide the sign of the answer. The guard must reject it and replay the serial loop. |
| 071 | History | None | None | Rounded radius and narrowed endpoint words | With coefficient 31 × 2⁻⁵² the radius rounds down by 2¹²⁶. Both ends narrow to infinity while the reference narrows to `7f400000`. |
| 072 | None | Sample | None | Per-row guard decisions and result words on two CPUs | Four rows exchange acceptance in opposite directions under contraction. The total hit count stays fixed. |
| 073 | History | None | None | Binary32 word after the last narrowing operation | For 1 + 2⁻²⁴ + 2⁻⁵⁵, rounding each binary64 addition gives `3f800000` after narrowing. Keeping the increment to the cast gives `3f800001`. |
| 074 | None | Sample | None | Returned binary32 sum and both dot-product words | Two least binary32 subnormals times 1/2 give zero with rounded products and one subnormal unit with widened products. |
| 075 | History | None | None | Binary32 cross-entropy loss including signed zero | Move the target last with 70 equal distractors, then with 81. The pre-log sum crosses the narrowing midpoint in opposite directions. |
| 076 | Model | None | None | Narrowed word for every position of the inserted 1 | Set the cap to 3 × 2⁻⁵³. The step limit is attained at 2²⁷ terms and fails with one more. |
| 062 | History | None | None | Binary32 RMSNorm scale and two observed lane words | Seven ones and nine zeros give exact mean 7/16. No nonnegative binary32 denominator rounds its reciprocal to the Metal scale `3fc1848f`. |
| 016a | Model | None | None | RMSNorm row words and carried LayerNorm accumulators | Changing the mean between LayerNorm variance chunks violates the fixed-mean premise even if the block boundaries are legal. |
| 016b | History | None | None | Output word in column zero of a sparse RMSNorm row | With width 576 put 11/128, 18/128 or 41/128 in column zero. The three cases isolate square root, reciprocal and fused mean on RADV. |
| 016c | Model | Sample | None | Binary32 one-pass and centered variance words | The two-pass centered variance of `[4096, 4097]` is 0.25. Subtracting rounded moments returns zero. |

### Integer dots and byte lookups

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 017a | Model | None | None | Integer sum of 32 decoded products | Use 32 copies of −8 × −128. The Q4×Q8 sum reaches 32,768, one above signed 16-bit range. |
| 017b | History | None | None | Final binary32 words of the JAX CPU Q4 recurrence | At row 0 block 2, separate roundings give `408cc0ef` against `408cc0ee` fused. A binary64 product cast back still leaves 794 of 1,024 final words changed. |
| 047a | Model | None | None | Ordered binary32 Q4×Q8 accumulator word | Allow a weight scale of −2. With activation 2¹¹², dot 32,768 and accumulator 2¹²⁷ the separate result is −∞ and the fused result is −2¹²⁷. |
| 047b | None | None | Measured | Packed baseline time divided by guarded column time | On decode 50 of 180 blocks lose. Fusing alone loses 113 blocks and leaves ratios at 0.992–0.998×. |
| 082 | History | None | None | Binary32 NVFP4 expert dot before the tensor scale | Accumulate 341,376, 2⁻¹⁰ and −341,376. Regrouping the cancellation changes `00000000` to `3a800000`. |
| 083 | Model | Sample | Trial | Safety of splitting one binary32 group FMA | At scale significand 2,047, Q8 codes `[127,2]` give maximum odd sum 405 but attainable odd part 765. Testing only odd sums accepts an unsafe split. |
| 084 | Model | None | None | Binary32 dot after power-of-two compensation | The least nonzero scale 2⁻³⁴ becomes subnormal at shift 93 and rounds to zero at 116. A single unit product exposes the latter failure. |
| 085 | Bytes | Sample | None | Read addresses and the two broadcast words | With finite seed `0x1.02p121f` the row still returns `7d810000` but MXCSR changes from `1f81` to `1f80`. |
| 086 | None | None | Measured | Gate/up matrix time ratios by packing, reuse and compiler | Including packing for the first call loses all 180 blocks at 0.711–0.819×. Grouping versus raw Clang gives 0.975–0.980× hot but 1.115–1.118× streamed. |
| 087 | Model | Sample | None | Byte output at each destination of one permute | Inputs 0 and 128 select the same permute index. If the masked shuffle returns different bytes, no single table can work. The compiler tests check all 256 controls per lane. |
| 088 | None | None | Measured | Stock Clang time divided by synthesized permute time | Both arms sped up. The first ten blocks give 1.045–1.062× and the last ten 1.020–1.040×. Four of 180 primary blocks lose. |
| 089 | None | None | Excluded | Accepted paired time ratio for the two-hint loop | Apply the predeclared CPU checks to the two original sessions and the reversed order. All three fail, leaving no accepted estimate. |

### Machine-code models

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 024a | Bytes | None | None | Active-lane results and stores of the decoded CPU leaves | At VLEN 128 and request 5, lengths 3 and 4 can both be legal. Check which leaf theorems permit the shorter length. |
| 024b | None | Emulation | None | Stored lane words, integer dots, active masks and RVV norm lengths | Blame `rmsnorm_scale` for a mutation in `rmsnorm_sq` in the same assembly file. The driver report must be rejected. |
| 024c | History | None | None | Residual NaN bits and active vector lengths across instruction sets | For `7f7fffff × 40000000`, the residual is `ffc00000` on x86 and `7fc00000` on Arm and emulated RVV. |
| 024d | Bytes | None | None | The literal code of a named symbol and the original execution predicate with all binders | Swap the AXPBY and top-two merge proofs while preserving their bytes, or decode one program and silently evaluate another. |
| 024e | None | Emulation | None | Which lanes the guard reports and the arrays after one strip or several blocks | Return one after writing all masks. With request two the prefixes still agree. Alternatively overwrite a wrong extra store in the next strip. |
| 024f | Model | None | None | All answers of one hidden deterministic e32,m1 function | Change a single unqueried legal response. At capacity 16 change request 30 from 16 to 15 and leave the response to 17 intact. |
| 024g | Model | Emulation | None | The ordered queries and replies on both paths through each trace | Relabel two CPUs or change a reply outside the short path. The trace comparison must still catch the change. |
| 092 | History | None | None | Root-leaf result words under changed MXCSR rounding and denormal settings | With MXCSR `5f80` and input `3f800001`, both leaves gave `3f800000` in place of `3f7fffff`. |
| 093 | History | None | None | Exactness of binary32 TwoSum and TwoProd residuals | At `20000001 × 20000001` the product rounds to `00800002` and the exact residual 2⁻¹⁷² is too small for binary32. |

### Reproducible inference

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 012a | None | Sample | None | Greedy ID from the final 49,152 logits | Request only the last row of the seed-29 prefix. Asking for all rows gives the same winner in this case but a different digest. |
| 012b | Bytes | Sample | Measured | Requested logit words and paired prefill and decode time ratios | Run single-token decode with four or eight workers. The ratio against forced rows falls to 0.916–0.933×, with 180 losses in each panel. |
| 013 | Certificate | Sample | None | Next greedy ID, winning score word and serialized KV cache | Change mask 2 to mask 3. The winners change from 28 to 77 and 1764 to 23. Swapping one final coordinate in either direction moves each decision. |
| 014a | None | Sample | None | First and second greedy IDs after cache transfer | On “A train”, feed back 314 after each prefill. The choices are 216 and 4138. Of 16,510 unequal FP16 elements, 551 flip the winner both ways when swapped alone. |
| 014b | Model | Sample | Measured | All prompt and generated score rows, final cache and request time | Reject a draft mid-batch and continue from the last kept row. Consult the discarded last row instead and the next choice can change. |
| 015a | Model | None | None | Final encoded value of the online and two-pass folds | Use a zero tile at the final scale. The normality premise fails even if later nonzero tiles make the final result normal. |
| 015b | History | None | None | Two binary32 attention outputs at exponent gap one | Give every key value `00800001` and use weights 1/2 and 1. Global evaluation returns `00800001` while the tiled evaluation gives `00800002`. |
| 019a | None | Sample | None | Token IDs, all 24 score rows and both padded caches | Compare serial and 41-token prefill on the T4. Check 1,179,648 scores and both caches. The four legacy hashes omit 23 score rows. |
| 019b | History | None | None | Trace comparison verdict for skipped or changed rows | Leave the last score row intact and replace an earlier one. The old comparison can pass although the full output differs. |
| 019c | History | None | None | Per-request transformer output in a batch | Replace one layer with a constant function. Batch independence under `List.map` survives even if every output of that layer is wrong. |
| 019d | History | None | None | Time for the same 24-token Q4_0 continuation | Inspect the [column timings](../benchmarks/evidence/columns-main.tar.gz). Both paths belong to this project and neither arm is llama.cpp. |
| 020a | Model | None | None | Number of entries kept by the Top-P cutoff | After `3ec00000` change the next probability from `3f066667` to `3f066666`. At threshold `3f666667` the count rises from two to three. |
| 020b | History | None | None | All four Philox output words for a fixed key | Assign the same request and step pair twice under one key. The two full states coincide even if the calls came from different workers. |
| 021a | None | Sample | None | Paged decision scores, chosen tokens and live child K/V words | Fork inside a seven-position page and append in a different request order. The checker must catch a changed sign of zero in live K or a one-bit V change. |
| 021b | History | None | None | Physical row selected for the second live token | Use two tokens and one per page with an identity table. The vectorized walk reads row zero twice and the one-head test returns zero instead of one. |
| 021c | History | None | None | Occupied page count and elapsed time for equal work | Keep the parent of a 32-position prefix with page size seven. Counting only shared full pages misses its partial page. |
| 026 | History | None | None | Next greedy ID after resuming from a changed rotary key | Teacher-force the searched ID 155 after 98,304 identical prefix logits. The next choice changes from 248 to 250. The ordinary input 260 shows no such change. |
| 027 | None | Sample | None | Third greedy ID under BF16 and exact final dot products | After 2619 and 525 on `sequence`, explicit attention and SDPA give BF16 winners 220 and 1124. The exact dot winners are 220 and 7436. |
| 028 | History | None | None | Vocabulary score words and IDs across batch and split schedules | On the L4, `sequence` gives third ID 220 alone, 1124 in either batch order and 7436 after splitting off the final prompt token. |
| 029 | History | None | None | Qwen3-8B score words after seven-token prompt chunks | The L4 changes 136,734 final words on `sequence` and 52,721 on `repeat` despite identical first choices. Neither `code` nor `held` shows the effect. |
| 030 | History | None | None | Third greedy ID after exchanging CPU and L4 prefix state | Both native paths choose 2619, 525, 220. An L4 decoder with the CPU prefix chooses 7436 third. The reverse exchange keeps 220. |
| 031 | Model | Sample | None | Lowest maximizing row index and exact BF16 dot score | For weights `[0.5,0]` and `[0.5,1]` with activation `[1,0]`, row 1 is the seed. Strict score-only pruning or updating misses row 0 at the tie. |
| 032 | Model | None | None | Worst-case number of raw BF16 weight probes for an exact maximizer | Set any single fraction bit in a challenger weight past the first in the construction. The winner changes without changing any rounded partial sum or the strict BF16 lead. |
| 033 | Model | Mixed | None | Token counts and paired disagreements over the 24-bit draw grid | Exchange the two ranks. Each token still receives half the grid but all 2²⁴ paired decisions differ. |
| 034 | None | Exhaustive | None | Four-token mismatch rate and total variation of the string laws | Sum all 64 seed partitions for request 0. The two schedules disagree on 1,530,561,286 of 2³² seeds. Fresh shared draws instead give 35.636553% disagreement. |
| 035 | History | None | None | Top-P membership and seed-7 token after a common logit shift | Add 2⁻²⁰ to both logits `411c1fe5 41000008`. Probability 0 moves from `3f666666` to `3f666665` and seed 7 now selects token 1 instead of 0. |
| 043 | None | Sample | None | Binary32 score words for one query and sixteen queries | Select candidate trees using only the first 256 rows of the first query, then compare all 2,582,912 words across the two shapes. |
| 044 | Model | None | None | Minimum number of tests of a proposed binary reduction tree | On five labels two wrong trees can pass by switching between tests. Even adding +0 to −0 can break pruning for an arbitrary numerical observer. |
| 045 | None | Sample | None | Synthetic SGEMM scores and unique winning row | Put `(1, 2^-24, -1)` in row 0 and 2⁻²⁵ in row 1. Row 0 wins for one query and row 1 for all sixteen repeats. |
| 058 | History | Sample | None | Final prefill logit words and top ID by output width | Request all rows instead of the last. On Metal 172,448 prefill words change while the winner stays 14. Both subsequent steps agree. |
| 059 | None | Sample | None | Greedy ID after exchanging prefill state groups | Feed `/` and `7` after swapping K, V and recurrent groups independently. In all eight combinations per backend, 198 versus 68014 follows the V donor. |
| 060 | History | None | None | Greedy ID and changed logits after toggling the older V cell | Hold the new K, V and recurrent payloads fixed. Toggling the old cell keeps each winner. No CPU logits change but 196,751–199,094 Metal logits do. |
| 061 | History | Sample | None | Logits and outgoing serialized state with observation cuts | Cut at `ffn_moe_probs_biased` or `ffn_moe_argsort` without copying. Metal changes the result. Omitting both cuts restores the endpoint and state bytes. |

### Training and scientific kernels

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 022a | Model | Sample | None | Ordered expert IDs selected by Top-K | With K = 1, scan `[NaN,1]` forward and backward using the C comparator. Both comparisons against NaN fail, so the first item wins in each order. |
| 022b | Model | Sample | None | Fixed-point gradient sums and binary32 disagreement count | Reverse eight workers on the fixture. The binary32 sums differ at 619 of 1,024 positions. Forward, reverse and balanced fixed-point sums match direct integer accumulation. |
| 023a | None | Sample | None | 52,352 binary32 words across the fixed training and solver fixtures | Zero the first dK word before hashing. The historical checker passed even as its digest changed. The revised comparison checks both the digest and individual words. |
| 023b | History | None | None | Single-lane squared-error values in the composition theorems | Inspect `spectral_psd_mse_three_isa_equiv`. The conclusion compares only RVV and x86 lane values and assumes a finite intermediate power. |
| 023c | History | None | None | Number of stored probabilities and attention-score gradients | At T = 64 both P and dS occupy 4,096 floats each despite the causal mask. Doubling T quadruples those dense storage requirements. |

### Compiler and test infrastructure

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 090 | History | Sample | None | Comparison bit after lowering, including loaded subnormals | Start at 0x0009. Compare to the source meaning and to stock separately. Agreement with an already wrong lowering cannot establish correctness. |
| 091 | History | Sample | None | Successful code generation with compatible function attributes | Give the same CPU two incompatible width limits. Check both rejection and the width on an accepted rewrite. |
| 094 | History | Sample | None | Whether each fixture entered the intended transform | Replace the pass with a no-op. Require a changed IR pattern independently of comparing arithmetic results. |
| 097 | IR | None | None | The set of target behaviors allowed by each source IR query | At binary32 0.3 separate three scalar and two choice unknowns. Reject an unsolved query relabeled as proved or an obligation contradicting its verdict. |
| 095 | History | Sample | None | Completion of the right job by the right worker | Drop an inner comparison while keeping thread creation, joining and completion marks intact. Compare actual counts as in CLM-099. |
| 096 | None | Sample | None | Result and reason for each clean and altered test | Use a syntactically valid mutant and make a different prerequisite fail. Check which fault the runner credits. |

### Libraries and compiler applications

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 098 | Model | Sample | Measured | Final floating-point sum word, then query time on the same data | Drop the absolute value. In binary16, adding −1 twice to −2048 gives −2048 instead of −2050. Check before and after each integer chunk. |
| 099 | Model | Mixed | Measured | Remainder word under the stated NaN rule, then whole-query time | In binary16 use 10 and 1229/4096. Subtracting a rounded product gives 416/4096 instead of 403/4096. Omit a lane and check the comparison count. |
| 100 | Model | Sample | Measured | Per-row accumulation, top-ten result and elapsed query time | Change contraction or swap the two operands of a product involving two NaNs. Compare both stock compilers and the faster alternative. |
| 101 | None | Exhaustive | Measured | Per-lane result under the archived scalar comparison and time per input | Omit a lane or duplicate its input. Demand an incomplete-sweep diagnostic even when the assigned chunks are unchanged. Separate the reference proof from the vector code and compare like accuracy contracts. |
| 102 | Model | Sample | Measured | State words modulo the chosen width and recovered rows, then recovery time | Make input and output overlap by one element. Check the fallback and compare the 0.966–1.008× range against the hand checksum. |
| 103 | Model | Sample | Measured | Ordered row results and tested logit words, then whole-program time | Force equal and unequal dynamic loop counts. Inspect transformation engagement and compare logits separately from the timing harness digest. |
| 104 | Model | Sample | Measured | Moment sums, result type and bits, then time per call or entire program | Cross a carry limit with cancellation and subnormals. Include mixed types and lists that fall back after a long prefix. |
| 105 | Model | Sample | Measured | Each prefix word, exceptions and partial output, then call time | Read out after OverflowError. Reverse or stride 32 and 40 columns and restore the default allocator. Keep the losses. |
| 106 | Model | Sample | Measured | Row permutation and stable ties, then sort time at a fixed shape | Repeat a comparator operand or wrap signed scatter padding at 2^20 × 4,096. Check row zero and repeated subtraction. Passing sort tests cannot clear those patch failures. |
| 107 | Model | Sample | Measured | Update words for retained pairs, then complete correlation matrix and call time | Move valid observations to the last rows and permute the sparse columns. Check fused arithmetic and retain both rebuilt and wheel comparisons. |
| 108 | Model | Sample | Measured | Condensed distance entries, including missingness, then time in R | Place the only valid component on a tile boundary. Verify rescaling and the output triangle. Check the benefit after clustering. |
| 109 | Model | Sample | Measured | Output order under specified tie, direction and null rules, then GPU time | Put both NaNs and nulls in one column. Test both directions at the key-width limit. Compare to keys constructed by the caller. |
| 111 | None | Sample | Measured | Parsed timestamps, failures and warnings, then time per column | Place a valid value every 64 strings and use tabs in the rest. The wheel comparison fell to 0.904×. Change locale and test ambiguous prefixes. |
| 112 | Model | Sample | Measured | Start and end indices, then grouped values, errors and time | Construct ends [0, −1, 2] by wrapping an int64 delta. Independent executions can read different memory. Compare a time window to a fixed-size window. |
| 113 | Model | Sample | Measured | Per-row release-compatible ranks and gains, then warning behavior and time | Negate the minimum signed score. Compare the metric definition to the release behavior. Test overflow, all ties and the dispatch threshold. |
| 114 | Model | Sample | Measured | All logit words of the same request within a build, plus separate prompt and decode times | Try IQ4_NL, disable flash attention or use a sliding window. These gaps have records. Failures for latent attention, mean embeddings and multi-call images lack retained runs. |
| 115 | Model | Sample | Measured | Output word of every line and time for the complete filter | Run the same shifted output on one mapping and on two [mappings of the same bytes](../benchmarks/line_codes.py). Compile one path with contraction and keep the long-filter counterexample. Compare the unchanged control too. |
| 116 | None | Sample | Measured | Output bytes of the selected filter, then one-thread application time | Force the new path because the existing SciPy suite missed it. Try a broadcast stride, repeated output addresses and the first fallback size. |
| 117 | Model | Mixed | Measured | Output and generator state across calls, including errors and process behavior | Compare state after a rejected range. Fork after a threaded call and change the denormal mode. Keep this version separate from CLM-117b. |
| 117b | Model | Mixed | Measured | Draw bits and generator state between calls, then model construction time | Change both normal inputs together. Check flags, range rejection, malformed state, subnormals and the child after fork. Test the matched module as well as the wheel. |
| 118 | Model | Sample | Measured | Selected candidate under ties, then all GGUF file bytes and conversion time | Test a tie at the margin and shared neighbor lists. Check call-site rounding and plain stock separately. Neither follows from the model. |
| 119 | None | Sample | Measured | Boolean output at each pixel and time per whole image | Keep the structuring element fixed across libraries. Vary mask aliasing, stride and axis count. Separate repairs to the documented behavior from packing. |
| 121 | None | Sample | Measured | Formatted texts, missing values and grouping keys, then call time | Change locale, directive width, time zone and the date at the end of 2037. Compare to formatting distinct days by hand. |
| 122 | Model | Sample | Measured | Per-output scan order and sampled interpolation values, then time per call | Use overlapping views and an extreme stride. A changed NaN can reach a later finite result. Check both prefilter settings and denominators. |
| 123 | Model | Sample | Measured | First winning scale, then whole output file and elapsed conversion time | Challenge strict ties and range checks. Compare both link orders, the unchanged Q3_K path and both matrix choices with stock. |
| 125c | Model | Sample | Trial | Stable index permutation and sorted byte sequence | Omit repair when keys 1 and 0 share their leading bits. `without_repair_differs` leaves the two positions reversed relative to full-key order. |
| 125d | Model | Sample | Trial | Four Boolean column counts and binary64 component sums | Accumulate 32 all-one words before reducing the byte lanes. Carries leave a sum of 7 instead of 2,048. |
| 125e | Model | Sample | Trial | Per-row leaf sum and signed block count | At 2^31 − 127 rows with capacity 128, explicit wrapping gives −16,777,216 blocks instead of +16,777,216. The modeled loop skips the entire share. |

### Machine contracts and accelerator programs

| ID | Proof | Execution | Timing | Observable | Challenge |
| --- | --- | --- | --- | --- | --- |
| 120a | None | Mixed | None | Binary32 sweep digests and mismatching PTX result blocks on a Tesla T4 | The missing carry survived 2²⁶ random inputs each for `exp`, `log` and `sin`. Hard lists exposed it only in `exp` and `log`. |
| 120b | Bytes | Sample | None | Returned words for 38 functions or the permitted abort state for 30 | For a 64-bit `size_t`, a request for 2⁵⁴ limbs takes the precision guard to `abort` even before an allocation failure. |
| 120c | IR | None | None | StableHLO result words and the validity flag on bounded computations | Force the precision budget to run out. A false flag leaves the result unconstrained and cannot be counted as a correct answer. |
| 120d | IR | None | None | PTX result words at return, local-memory stops and permitted traps | Examine the register-selected parameter read in `asif_m64_ln_term`. Agreement on one T4 cannot settle the behavior left undefined by PTX. |
| 120e | None | Exhaustive | None | Per-function digests and paired sine and cosine outputs of the linked CPU images | Change one table bit in a copy of each library. Every archived part needs a differing digest for that control. |
| 120f | Bytes | Sample | None | Binary64 output words of individual and grouped filter lines | On the vectorized, contracting Mac build of SciPy, a grouped line and its scalar counterpart can differ in the last bits. |
| 120g | Bytes | Mixed | None | Nearest integer and two Boolean results for all scales of a quantized row | The `nearest_int` formula gives −4,194,304 for +4,194,304, one above the proved range. This counterexample concerns the formula. |
| 120h | None | Mixed | None | Compared TPU outputs, mismatches and inputs left open by false flags | An estimate for `erff` cannot stand in for a full sweep. The archive must contain 23 completed unary sweeps. |
| 120i | Bytes | Sample | None | Filtered line words and the number of complete lines processed in groups of 16 | For 15 lines the function must return zero without reading either buffer. For 17 it must process exactly 16. |
| 120j | Bytes | Exhaustive | None | Low 32 bits by NaN class, both `sincosf` stores for disjoint destinations and only cosine on overlap. Hardware checks use normalized digests and a separate store comparison (CLM-120e). | Alias the destinations. Distinguish the x86 raw-word sweep in CLM-136a from digest agreement on both architectures. |
| 120k | Bytes | Sample | None | Ordered Q4 tile output words for one or eight tokens | At eight tokens, reduce the output stride from 16 to 15 words. The disjoint-row condition no longer follows. |
| 120l | Bytes | Sample | None | Five binary64 correlation sums and the count of valid pairs per lane | Make a lane mean infinite and then supply a missing partner. A zero-factor update can differ from skipping the row. |
| 120m | Bytes | Sample | None | Ordered square mean and scaled binary32 row elements | Exercise an empty row in place. The mean must be +0 and the function must write no output elements. |

## Pages outside the register

These pages describe the method, summarize more specific work, give record
formats or prepare draft reports. Follow the underlying claims before using
their results.

| Pages | Why they are separate |
| --- | --- |
| [Method](methodology.md), [research](research.md) | Shared definitions, prior work and a guide to reviewing the studies. |
| [Apple silicon](apple-silicon.md), [accelerators](accelerators.md) | Platform notes. Hardware evidence is specific to the builds and records in individual studies. |
| [Ordered reduction](upstream/ordered-reduction.md), [filtering lines](upstream/ndimage-lines.md), [IQ3 files](upstream/gguf-iq.md) | Draft discussions for CLM-066, CLM-068, CLM-115, CLM-118 and CLM-120i. No upstream acceptance or release is implied. |
| [Greedy decoding](greedy-data.md), [multicore](team-data.md) | Measurement appendices. The reports define the baselines. |
| [BF16 freeze](upstream/llvm-bf16-freeze.md), [negated FMA](upstream/llvm-aarch64-fnmadd.md), [PTX parameters](upstream/llvm-nvptx-selp-param.md) | Compiler reproducers. Repeat with the named flags and check prior reports before claiming novelty. |
| [Proof editing](lean-beam.md), [optimization portfolio](optimization-portfolio.md) | Workflow and synthesis. Follow the underlying claims for evidence. |
