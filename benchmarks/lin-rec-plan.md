# Linear recurrences: plan

**Third version**, fixed on 2026-12-22. The [first](#what-changed-after-the-first-sessions) ended in a
blocking loss of the pass, which was then changed. The [second](#what-changed-after-the-third-sessions) ended in one of a
loop that the pass leaves alone. The exploratory screens that guided all three, and that set the two thresholds of the cost rule, are not
evidence.

**Question.** [`LinRec`](../llvm/LinRec.cpp) rewrites loops in which the next state is
a constant matrix times the last one plus the input, with no source change. How much
faster does unmodified SQLite recover a database from its write-ahead log, and where
does the rewrite lose?

## Builds

Clang and LLVM 23.1.5, GCC 16.2.0. SQLite at `-O2`, its usual level, kernels at `-O3`.

| Arm | Build |
|---|---|
| `stock` | Clang |
| `gcc` | GCC |
| `pass` | Clang with the pass, the candidate |
| `hand` | [Intrinsics](lin_rec_hand.c), AVX2 or AVX-512. In SQLite they replace `walChecksumBytes`, for the native byte order |

The handwritten checksum is the fastest that we know. Two public ones, for AVX2 in
[nish](https://github.com/amritk/nish) (MIT) and in
[xqlite](https://github.com/ironpark/xqlite) (BSD-3), take two products for each vector
of input. Ours folds each chunk into the next two, which takes one. In the exploratory
screens it beat nish at every length. We did not time xqlite. All of `hand` is our own
code. None of it has a test for overlap. It is written for long rows, so it is compared
at 256 and 1,024 elements.

## Recovery

SQLite 3.53.0, the unmodified [amalgamation](sqlite_wal/SHA256SUMS). After a crash the
first connection reads the whole log and checks every frame. One sample opens such a
database, which has no shared index, and reads its page count. The log is in the page
cache. Every build must also find the same rows, and the same shorter set in a log with
one flipped bit.

| Page size | Rows | Bytes in a row |
|---:|---:|---:|
| 4,096 | 16,000 | 3,500 |
| 1,024 | 40,000 | 800 |
| 16,384 | 4,000 | 14,000 |

**Primary comparison:** 4,096-byte pages, x86-64-v3, `pass` against `stock` and against
`gcc`. **Second primary:** the same two at `znver5`.

**Against `hand`** we expect no gain: in the exploratory screen its time was 0.98 to 1.04 of
the time of `pass`. Recovery also copies and checks page headers, so it hides most of a
difference of about 1.5 times in the checksum alone. No claim says that a compiler makes the
handwritten checksum needless.

At SSE2 the cost rule declines the checksum. Those cells are a control.

Transactions are not timed. In two screens the gain was 1% to 5%, with no disk flush in
the time, which this protocol cannot resolve.

## Kernels

[Loops](../tests/kernels/lin_rec_cases.c): running sums of 8 to 64 bits, a sum that
stores before it adds, a stored polynomial and a stored generator, Adler sums as one
loop and unrolled by 16, Fletcher-4, the checksum of SQLite, and two hashes. Rows of 4
to 4,096 elements against `stock` at SSE2, AVX2 and `znver5`, 1,024 elements against
`gcc`, and seven loops against `hand`.

Seven more loops are here because a block could cost more than the iterations it
replaces: decimal digits, products of 64-bit words, eight coupled states of 32 and of
64 bits, and stored sequences with a product in each step. The pass prices each
block with LLVM's cost model and takes it below 7/8 of the price of its iterations. The
shortest block runs at most three times and must cost half or less. Cells that it
declines should time equal, and check the harness.

These cells should lose or gain nothing:

- rows below one block, which pay for the tests and gain nothing
- rows just above one block, and 33, 65 and 100 elements, which leave a rest
- the cells against `hand`, except running sums of 32 and 64 bits
- 32 MiB rows, limited by memory

## Protocol

The [common rules](README.md): one pinned CPU, 30 randomized blocks, three seeds with
fresh copies of each library, two link orders, every output byte compared, and the host
limits. Suites `kernels` and `wal` each run in **two sessions**, on CPU 11 and then on
CPU 14, at the same revision.

A session runs in [parts](parts.py), 18 for the kernels and 6 for the recovery. A part holds the
three seeds of about 100 comparisons in one link order and takes about half a minute. All
limits hold for each part by itself. A part is repeated only if the driver rejects it for its host,
and the archive lists each such rejection.

## Decisions

- A primary gain counts if the 95% interval of all 24 cells (two baselines, three seeds,
  two link orders, two sessions) lies above 1.15. Each target is judged alone.
- A comparison is a loss if the median of any cell is below 0.95. Every loss is listed
  in the study, whether it blocks or not.
- **A loss against `stock` or `gcc` blocks graduation if the row has at least 32 elements and
  at least one longest block of the pass on that target, and if at least two of the six layouts
  of one session show it.** A layout is one link order with one seed, so one fresh copy of the
  library. If only one layout shows it, the study lists it as an accident. A **control** does not block:
  a loop whose functions in `stock` and `pass` have [the same instructions](same_code.py), because the
  pass declined it. The driver compares them and records the list, and the study lists their losses. After a blocking loss
  the changed pass needs a new plan and new sessions. A longest block has these elements:

  | Loops | SSE2 | AVX2 | `znver5` |
  |---|---:|---:|---:|
  | sums of bytes or of 32-bit words | 32 | 64 | 128 |
  | sums of 64-bit words | 16 | 32 | 64 |
  | stored sequences of 8, 16, 32, 64 bits | 16, 8, 4, 2 | 32, 16, 8, 4 | 64, 32, 16, 8 |

  **This rule was chosen after seeing exploratory timings.** Two earlier drafts were stricter:
  one blocked every loss at 32 or more elements, the other every loss in a row with one whole
  first block, which for a stored sequence can be 2 elements. The exploratory timing of the
  final pass broke the second in 46 of 804 cells, all below 64 elements, and would have broken
  neither this rule nor any primary comparison. Such rows pay for the tests on entry, at most
  1.8 ns in that timing. No rule at compile time can avoid this when the length is unknown.
- **Expected losses**, all listed in the study: rows below 64 elements against `stock`, down to
  0.53 in the exploratory timing, and any kernel against `hand`. A loss of another kind is
  named as unexpected.
- One machine. The thresholds of the cost rule were chosen on it. Nothing here covers
  another CPU.

## What changed after the first sessions

The first version of this plan (`bc64fa70`) was run with the pass of `64a7631f`. Both sessions of
the recovery were accepted. So was the session of the kernels on CPU 11, after five rejections for
foreign load. It had blocking losses. The kernels on CPU 14 were then stopped, after two
rejections. The [reader](lin_rec_evidence.py) replays the accepted session of the kernels.

| Loss against `stock` | Layouts that show it | What follows |
|---|---|---|
| 32-bit running sums on SSE2, rows of 32 and 33 elements, down to 0.93 | 3 and 2 of 6 | The pass now declines stored running sums if a block has only four words. These cells are controls now, as are 64-bit sums on AVX2, which had gained up to 1.4 times in long rows |
| 64-bit running sums on AVX2, rows of 32 to 64 elements, down to 0.45 | 1 of 6 | The rule for blocking now asks for two layouts |

**The second change makes the rule weaker, and it was made after seeing the data.** In that one
layout each row of up to 64 elements took about 5.8 ns longer, and longer rows lost less. The other
five were normal. We looked for it again, with rows of 32 elements, all 20 loops and three targets:

- 120 fresh processes with one library each: not found.
- 200 fresh processes that load the six copies as the driver does, 72,000 cells for each arm: found
  **once**, with the same loop, target, link order and seed, again 5.8 ns for each row and only for the
  pass. Two more cells lost over 5 ns in one arm alone: 64-bit hashes on `znver5` for `stock` (9.0 ns)
  and byte sums on `znver5` for the pass (6.6 ns). Foreign load slowed 114 cells in both arms.

So it depends on where a library is loaded, is rare, and can hit either arm. We do not know the cause.
These probes are exploratory. A session has 360 combinations of loop, target and layout, so one such
accident could block any pass. The weaker rule still blocks the loss on SSE2.

**Parts** are new too. Other programs on this host now void about one session a minute, and a
whole session of the kernels takes nine. Four tries under this second version were rejected for
that reason before any was accepted. No limit changed.

The recovery is timed again, so that all four sessions have one revision. The changed pass gives the
same SQLite objects, byte for byte.

## What changed after the second sessions

Four sessions under the second version (`0e335e8e`) were accepted. **Both of the kernels are void:
they timed the first pass again.** Its objects had been compiled anew, but the library had not been
linked anew. The manifests show it. The hashes of the libraries are those of the first plan's session,
`79a1216a` and `199c2604`, beside the new hashes of the objects. We looked because the same two cells
of 32-bit sums on SSE2 blocked again, 3 to 7% slower on both CPUs, although the new pass leaves that loop
as it is. Linked anew, it has the same instructions in both builds.

- The drivers now have [make](fresh.py) bring every library up to date before each part, and the reader
  requires libraries other than those of the first plan.
- No rule, comparison or limit changed. The pass is the same.
- All four sessions run again at one revision. The two void sessions repeat the losses of the first
  pass and say nothing about this one. The two of the recovery were valid, with 1.35 to 1.48 times `stock` and
  `gcc` for pages of 4,096 bytes. The study gives their range beside the final one.

## What changed after the third sessions

The four sessions with the right libraries (`9dd316f1`) were accepted too. The primary comparisons held, 1.33 to
1.42 times. The kernels blocked in three cells of 32-bit sums on SSE2: rows of 100, 128 and 256 elements ran at 0.78, 0.81 and
0.90 of `stock`, on both CPUs and with all three seeds, in the second link order only. In the first link order the ratio is 1.00.

**But the pass declines this loop, and both functions have the same instructions.** They only lie at different addresses. The
slow one takes about 5 ns longer for each row, which would fit one branch predicted wrongly. We did not count them. So this is
what placement can do on this CPU, not a loss of the pass. The plan had such cells to check the harness, and no word on what follows if they lose.

- The third version, this one, says that a control does not block, and defines a control by its machine code. This rule was
  made after seeing the data. A function that refers to a constant in memory never counts as a control.
- The same effect can hit or favour any other loop here. A gain or loss of up to a quarter in one link order alone says little.
- No other rule changed, and the pass is the same. (The head of this page still said "second version" at the revision of the sessions.) All four sessions run again. The [reader](lin_rec_evidence.py) replays the
  session on CPU 11 that blocked.
