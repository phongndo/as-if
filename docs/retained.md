# The cache can change the next greedy decision

Give [SmolLM2-135M-Instruct](llama.md) the raw text `A train`. Processing
the two IDs `49 4445` together or separately gives the same first token,
`314` (` is`). Feed that token to a fresh single-token reader. With one
saved cache the next token is a space (`216`); with the other it is
` moving` (`4138`).

| Prompt evaluation | First four generated IDs | Continuation |
| --- | --- | --- |
| One token at a time | 314 216 33 32 | ` is 10` |
| Stock batch | 314 4138 418 253 | ` is moving at a` |
| Forced rows + vector attention | 314 216 33 32 | ` is 10` |
| [Fixed-pitch mode U](matrix.md) | 314 216 33 32 | ` is 10` |

These are ordinary greedy outputs with a budget of four. The optimized
adaptive verifier also matched the first row of this table; it had no
guesses for this short history. The prompt was selected by searching for
a divergence after an initial agreement. It was the 126th distinct string
tried in a list of two-word combinations. This is a counterexample, with
no estimate of the rate on other inputs.

## Separating past and current arithmetic

The [experiment](../benchmarks/retained.c) uses two contexts sharing
read-only model weights. The writer processes the prompt, copies out the
last score vector and serializes sequence zero. The reader clears its
memory, restores that sequence, serializes it again and must recover every
byte. It gets explicit positions and exactly the same suffix IDs from the
test. **No prompt scores pass to the reader.** We also continue in the
writer and compare every suffix score word and final sequence byte. The
reader is reused after a clear, so its history differs from the writer's.

In the example above all 49,152 prompt scores differ in their binary32
representations. The decision still agrees. The saved sequences differ in
17,488 of 46,856 bytes, or 16,510 of 23,040 FP16 elements. After consuming
` is`, all 49,152 scores differ again. The first and third rows below
are the ordinary single-token continuations. The other rows are
interventions in the saved state.

| Cache before ` is` | Key at byte 5476 | Space score | ` moving` score | Winner |
| --- | --- | ---: | ---: | ---: |
| Sequential | `c4db` | 21.167594910 | 21.144329071 | 216 |
| Sequential with one bit changed | `c4da` | 21.161733627 | 21.178792953 | 4138 |
| Stock | `c4da` | 21.174745560 | 21.175388336 | 4138 |
| Stock with one bit changed | `c4db` | 21.198457718 | 21.186012268 | 216 |

## One bit in one key

This is layer **6**, position **1**, key component **172**, all zero
based. Its two observed values are −4.85546875 and −4.8515625. Each
modified state has exactly one bit changed relative to its own base.
After both changes the unmodified controls run again. We check the whole
input snapshot, all output scores, the retained positions after the call,
and the new position. All newly appended keys and values through layer 6
match their respective controls. Each subsequent layer has differences in
both arrays. For the two changes, 7,866 and 8,153 of the 11,520 newly
appended FP16 elements differ. The respective score rows differ at 49,152
and 49,151 indices.

These mixed states are synthetic. A single bit suffices to flip the
decision in either background; there are many such bits. It does not
follow that the natural executions differ at only one key, that any one
change is necessary, or that a mixed state is reachable by another prompt.

For **each unequal** FP16 element, substitute its value from the other
execution, clear, restore and read the same ID. Start from the original
snapshot every time. The native test requires finite scores and scans
all 49,152 entries with first-index tie breaking. The winner was always
one of the two above. None of their paired scores tied.

| Substitution | Eligible offsets | Flips from sequential | Flips from stock | Flips in both directions |
| --- | ---: | ---: | ---: | ---: |
| Any unequal element | 16,510 | 2,011 | 3,357 | 551 |
| Exactly one bit differs | 3,743 | 374 | 645 | 90 |
| Only bit 0 differs | 1,687 | 144 | 242 | 35 |

The rows are nested. There were 970 key and 1,041 value flips from
sequential, 1,608 key and 1,749 value flips from stock. Byte 5476 is the
first offset in the last column of the last row.

## Crossed continuations

Following [Li's separation of retained state and current
execution](https://arxiv.org/html/2610.03228v2#S3), vary the way the
prefix and the way the suffix are computed independently. `S` is one
token at a time. `0` uses the ordinary batch path for the whole segment.
`2` uses the original row arithmetic with vector attention. `U` uses
fixed-pitch tiles with the same ordering. Every position in the suffix
returns scores. Both parts are teacher-forced here.

The table shows the final choice. The first character identifies the
writer. Changing either `S` independently to `2` or `U` matches the
corresponding entry **byte for byte** for both sets of scores and both
snapshots. The four `S/0` controls also run in a separate executable
without matrix or attention hooks.

| Input | Cut | SS | S0 | 0S | 00 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seed 29, 41 tokens | 1 | 2049 | 3711 | 2049 | 3711 |
| | 32 | 2049 | 3711 | 3711 | 3711 |
| | 39 | 2049 | 3711 | 3711 | 3711 |
| | 40 | 2049 | 2049 | 3711 | 3711 |
| Seed 11, 43 tokens | 1 | 5972 | 5972 | 5972 | 5972 |
| | 32 | 5972 | 4445 | 4445 | 4445 |
| | 41 | 5972 | 4445 | 4445 | 4445 |
| | 42 | 5972 | 5972 | 4445 | 4445 |
| First seven of seed 11 | 5 | 416 | 416 | 963 | 416 |

For the last one-token suffix of seed 29, both prefixes choose 9741.
Feeding **4445** to both readers changes 49,151 words. For seed 11 both
prefixes choose 1796. Feeding **11087** changes all 49,152. At cut one
the saved state is identical; on seed 29 just changing the current
computation changes the choice.

In a separate scan, `0U` changed the last choice relative to `SS` at
30 of 40 and 22 of 42 nonempty splits. The only additional changed
choice within a suffix occurred after the seventh token at cut five
on seed 11. Replayed alone, the sequence is `20732 18960 1699 260
8690 | 28 392`. All four paths choose `28` before the suffix and `284`
after `28`. Changing the writer alone or the reader alone can switch
the final choice in the last row of the table. This illustrates why
agreement on the diagonal can miss a problem after a handoff.

For `A train` we also crossed `1` (forced row dots, ordinary attention)
and `3` (ordinary matrix dispatch, vector attention) with all four
policies. In all 36 hooked runs and four unhooked controls, the
**writer's matrix policy** determined the entire observation. A two-token
prompt is below the attention tiling threshold. Writers `0` and `3`
matched stock; `S`, `1`, `2` and `U` matched sequential.

## A rejected guess can change a later token

Start with the raw byte **`c`** (ID 83), without a chat template or
added tokens. Generate three IDs. The first choice is a comma (28).
Offer a second comma as a guess in the same call. The scores after the
first comma select a space (216), so remove the second comma and keep
only `c,`. The first three paths next consume that same space in an
ordinary single-token call:

| Computation of the first comma | Generated IDs | New text |
| --- | --- | --- |
| Alone | 28 216 34 | `, 2` |
| Stock batch with one rejected comma | 28 216 33 | `, 1` |
| Mode U with one rejected comma | 28 216 34 | `, 2` |
| Stock with a rejected comma, then a second batch with a rejected space | 28 216 34 | `, 2` |

The fourth row has **two** failed guesses. It recovers the sequential
text while changing scores and the final cache. Testing just this
schedule and comparing only the text would miss the difference.
These are selected witnesses for one model and build.

The [diagnostic test](../benchmarks/rejected.py) checks that every
retained entry equals the corresponding entry **before** removal.
Restoring those entries in a cleared context and consuming the space
gives the same scores as continuing in the original context. The space
ID and the serialized cache suffice to reproduce the different digit.
The stock batch already computed the retained comma differently.
There is no evidence here of a stale rejected cell being read.

We varied the proposal width (known token included) from 1 to 128,
filling the guesses with commas. At widths 2, 63 and 64 we separately
repeated with IDs 0, 4445 and 49151. All guesses failed at the first
opportunity. The width-one control has no guess. The following four
observations cover all 137 cases. For each row we compared every score
word after the comma, space and digit, plus the corresponding three
snapshots. The differences count FP16 elements in the trimmed two-token
snapshot relative to the first row. Scores are after the space.

| Matrix and attention arithmetic | Changed elements | `1` (33) | `2` (34) | Winner |
| --- | ---: | ---: | ---: | ---: |
| Sequential order | 0 | 25.333499908 | 25.337133408 | 34 |
| Batch matrix only | 7,872 | 25.377527237 | 25.377489090 | 33 |
| Tiled attention only | 8,921 | 25.424255371 | 25.420562744 | 33 |
| Both switches | 8,910 | 25.416545868 | 25.411384583 | 33 |

Each divergent path changed all 49,152 score words after the space.
With just the matrix switch the two leaders are 20 binary32 steps apart.
At widths 2–63, `0` and `3` changed the matrix arithmetic, while `1`
matched `2` and `U`. At 64–128, `1` changed attention alone, `3`
changed the matrix alone and `0` changed both. `2` and `U` matched
sequential even on the discarded rows. The unhooked `S` and `0`
controls ran 274 calls; five hooked policies ran 685 calls covering
43,215 proposal rows. The optimized and sanitized sweeps agreed.

Widths above three probe rollback directly, with a guaranteed mismatch
after one committed ID. The [ordinary generation loop](../benchmarks/greedy.c)
caps a proposal by the remaining budget. A separate `-DPLAIN
-DREJECTION_CONTROL` executable runs that loop with an explicit first
proposal, no hooks, no intermediate snapshots and no second context.
All six proposals (four single guesses and two pairs) returned `, 1`,
with the same committed scores and final cache as the two-context test.
Width one reproduced `, 2`. The extra build only changes which requests
the driver accepts. The three ordinary optimized binaries retained
their earlier hashes.

## What Lean proves

* [Retained](../AsIf/Semantics/Retained.lean) proves that restoring the
  ordered caches into a reader with the same layer functions restores
  the writer's state. `forced` composes an arbitrary forced suffix with
  the prefix. `decision` allows different earlier score rows that choose
  the same first ID, different proposal functions and histories, provided
  the caches and layer functions agree. All newly committed rows and
  the final network agree. `hidden` gives a small exact counterexample
  when different writers can hide different keys behind identical scores.
  `through_layer` proves that replacing a past cell in layer `j` cannot
  affect the newly projected entries up through `j`: the query in `j`
  is the first operation in that layer that can see the changed past.
* [Sequence](../AsIf/Semantics/Sequence.lean) encodes and parses one
  untransposed little-endian sequence. It covers arbitrary 16-bit
  patterns, one fixed row width, contiguous positions from zero, and
  sequence ID zero. `roundtrip`, `injective` and `exact` cover both
  directions, including rejection of trailing bytes. Dimensions are
  supplied to the parser. `transfer` proves equality with token-by-token
  evaluation after a byte-level handoff and `decision` gives the
  corresponding sufficient condition for greedy verification.
* [Cell](../AsIf/Semantics/Cell.lean) proves that changing an arbitrary
  key or value at a chosen layer, position and lane changes only its
  two-byte field in the encoding. `Slot.readback` decodes the result.
  `Slot.key` specializes the exact one-bit change above in both directions.
* [Crop](../AsIf/Semantics/Crop.lean) proves a byte operation on a
  validated full record: rebuild the position header and take a prefix
  of each key and value array. `crop_decode` recovers exactly the
  retained entries. `crop_verify` equates that operation to serializing
  the model's post-verification state, including full acceptance and
  immediate stop.
* [Rejected](../AsIf/Semantics/Rejected.lean) composes verification,
  rollback, the byte codec and continuation with a new proposer.
  `accepted` restores the whole live network. `resume` preserves the
  serial observation for proposals within budget. `rejected` permits
  an arbitrary suffix when the known ID is nonterminal and the very
  next guess fails. These theorems require the same deterministic
  position functions in each evaluation. The stock example shows the
  practical importance of that requirement.

Here `n` live positions take `752 + 23052 n` bytes. There are 32 fixed
header/configuration bytes and `n` 12-byte position records. The
[pinned serializer](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/src/llama-kv-cache.cpp#L2578-L2639)
writes 30 key arrays followed by 30 value arrays. Each has 12 bytes of
metadata and `n` rows of 192 FP16 words. Thus the field above starts
at `56 + 6×780 + 12 + 384 + 2×172 = 5476`.

The [Lean executable test](../tests/isa/Retained.lean) parses and
re-encodes 12 actual snapshots, rejects 20 malformed records, checks
the logical coordinates, distances and retained entries, then checks
six first maxima over 294,912 finite binary32 scores. This tests the
connection to the native serializer and selector. The model weights,
compiled runtime, all layer arithmetic, masked execution and the actual
values of the scores remain empirical. The byte record excludes logits,
free KV cells and allocator state.

The [rejection checker](../tests/isa/Rejected.lean) independently reads
eight native walks at widths 2 and 64, decodes 40 snapshots and checks
32 crops, including the transition across rollback. It checks 1,572,864
finite scores, reconstructs the accepted block using `Policy.accept`
and scans for the first maximum using the binary32 rank. It never needs
to select from the rejected suffix.

## Reproduction

Use the [pinned build and weights](llama.md), one worker on the 9950X,
default MXCSR controls, one sequence, 256 cells and batch/microbatch
capacity 128. Clang 23.1.5 uses `-O3 -march=native -fno-fast-math
-ffp-contract=off -fno-lto`. ASan/UBSan uses `-O2`, covering the C
driver and matrix implementation; the assembly and shared libraries
remain outside the sanitizer. None of these tests measure performance.

```sh
make check replay
make llama-build smol-fetch
make retained-check retained-sanitize TILES_CPU=9
make retained-swaps TILES_CPU=11
python3 -B benchmarks/retained.py --stream benchmarks/evidence/retained.xz
make rejected rejected-sanitize rejected-isa TILES_CPU=5
make rejected-sweep TILES_CPU=11
python3 -B benchmarks/rejected.py --sweep --sanitize --cpu 7 --controller 4
```

The short run alone is `python3 -B benchmarks/retained.py --short`
after the native builds. `retained-check` also compares a full 128+128
context, checks the mapped dot and tile code and runs both split scans.
The two hooked drivers each rejected 13 malformed requests or CPU
controls and the unhooked driver rejected 15, including unsupported
matrix policies. The three builds produced identical substitution
streams. To run the unhooked check separately:

```sh
taskset -c 13 build/retained-plain .local/refs/smol-bf16.gguf 13 --swap > build/plain.bin
python3 -B benchmarks/retained.py --stream build/plain.bin
```

The [offline replay](../benchmarks/retained.py) needs no model. It
recomputes the ordered set of differing elements from the two snapshots
in [the archive](../benchmarks/evidence/retained.xz), checks every source,
destination, offset, direction and winning comparison, and recounts the
flips. It has the two competing scores per substitution and the full-row
winner reported by the native scan. Only the six short records return
the complete rows in the intervention test.

SHA-256 of the uncompressed streams:

| Observation | Digest |
| --- | --- |
| Six one-bit controls | `c47603bb5a3df3fec6863fcc9f24ed32636aa4b421ffa0e9acd5db3a4d2de6f1` |
| Both original states and 33,020 substitutions | `def9a70cfca9e4d395b69e68545393ab7ae04914b366014b01221a7d1730e754` |
| Eight longer crosses, 16 paths each | `1bbdf0346c013b02114154710de6b6db28ea85a0fe172cdc40f59d374b300ea7` |
| Seven-token cross | `0407c7f63a2522aa228ed62ca34848909715aba65c5a6717ab264e6cc8d2af67` |
| Eight walks sent to Lean | `6ae6e7b67c062140895b46f5a3e29731abf59c29060591e18dcf680d63bc48d7` |
| [Full rejection sweep](../benchmarks/rejected.py) aggregate, including proposal hashes | `f0c6619e8c5db1efdd7a701411e550d55e17511f344693815b61edd7dc270e27` |
| `c`, ordinary sequential observation | `80a712bdf9757b439b05f6afe82bd0f33d6e47ad11367768266c5c2d445c81ad` |
| `c`, one stock rejection, uninterrupted | `65a2d30734d270851a41f2b98f6dee435bbd8072e410e7a87ef8b99ae4081458` |
| `c`, two stock rejections | `7251666432c593bb7ca57532da6c7d4288059ce15b763d4c82794caa94844b15` |
