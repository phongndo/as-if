# Linear recurrences: plan

Fixed on 2026-12-22, before any official session. The exploratory screens that guided it,
and that set the two thresholds of the cost rule, are not evidence.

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
CPU 14, at the same revision. A session is repeated only if the driver rejects it, and
each rejection is listed.

## Decisions

- A primary gain counts if the 95% interval of all 24 cells (two baselines, three seeds,
  two link orders, two sessions) lies above 1.15. Each target is judged alone.
- A comparison is a loss if the median of any cell is below 0.95. Every loss is listed
  in the study, whether it blocks or not.
- **A loss against `stock` or `gcc` blocks graduation if the row has at least 32 elements and
  at least one longest block of the pass on that target.** The changed pass then needs a new
  plan and new sessions. A longest block has these elements:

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
