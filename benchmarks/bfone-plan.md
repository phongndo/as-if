# BF16 FMA with one binary32 FMA

**Primary:** on warm rows of 4,096 ordinary triples, compare the
previous exact compiler lowering `odd` with `zen_clean`, the paired
lowering followed by InstCombine. Use median paired time for `odd`
divided by `zen_clean`, separately for each link order and seed.
Expect a smaller improvement than against unmodified LLVM. The earlier
handwritten `pair` beat `odd`; include it as a direct comparison.
Expect vectorization to matter on the AVX2 target, with a possible loss
on short arrays. The conditional midpoint path could win on inputs with
few hits but regress on hard-to-predict blocks. Report all regressions.

## Build and validation

On the Ryzen 9 9950X run

```sh
make check replay bfone-replay odd-native odd-isa odd-shapes bfloat-pack
make bench-bfone
```

Use the Nix-pinned compiler, LLVM 23.1.5. The [arithmetic and IR
checks](../docs/bfone.md#llvm-lowering) and [make rules](../experiments/odd/bfone.mk)
define the pipelines. All builds execute on this one machine. Plain
IEEE nearest-even, gradual underflow, masked exceptions; observe both
zero signs and all result bits on these finite inputs. No status flag
or errno comparison. The native tests also include nonfinite inputs.

* `odd` is `opt_bfloat_fma` from [the earlier study](odd-plan.md):
  two directed binary32 FMAs, odd endpoint selection and gradual
  narrowing. `bfone` applies the one-FMA substitution to that study's
  native optimized loop after naming instructions. This pair controls
  for front-end differences in the primary comparison.
* `v3_` and `zen_` denote `-march=x86-64-v3` and `-march=znver5`.
  From identical SROA IR **within each target**, `opt` applies
  `as-if-bfone` before O3, `late` afterward. `stock` omits the pass.
  `v3_force` forces vector width 16 during O3. `v3_vec` substitutes
  `as-if-bfone` on that vectorized IR. `words` applies `as-if-bfpack`
  to `v3_force` or `zen_stock`; `clean` adds one InstCombine pass.
  V3 `words` has 48 helper calls in the vector loop. Retain it to
  measure the cost of this code generation.
* `two` is a separate binary64 product, TwoSum and round-to-odd
  implementation. `pack` and `test` are the unconditional and
  midpoint-screened handwritten one-FMA implementations. `zen_dual`
  uses the same pairing and two directed FMAs. The original AVX-512
  `pair`, `integer` and `screen` are exact controls. Use the earlier
  `single` and stock/forced approximations only in `legal`, where
  the oracle and all actual results must agree. These controls can
  give wrong answers on other inputs.

Compile the driver and the earlier generator and clock with the native
flags `-std=c11 -O3 -fno-fast-math -ffp-contract=off -fno-lto
-march=native -fno-math-errno -fPIC`. Link the identical objects in
forward and reverse order with `-shared -Wl,-z,now,-z,defs`. Compare
the ELF `.text` bytes to each live mapping, including the conversion
helper. Check the addresses of all 25 row functions and four harness
functions in each layout; require each public symbol to move and keep
its length. Record hashes and sizes. Repeat checks after the session.
The ELF, loader, compiler and timer are outside the arithmetic proofs.

## Inputs

Use seeds 11, 29 and 47 and separate arrays for `a`, `b`, `c` and
output. All aligned to 64 bytes except `size` (offset two). Generate
expected bytes with the [576-bit integer oracle](../tests/llvm/odd_oracle.h).
`--check` also reproduces all 24 overlapping input/output hash pairs
from the first study and checks the digest of all 39 datasets.
`bfone_inputs` records wide halfway results, gradual double-rounding
errors, nonzero gradual magnitudes lost by flushing, numbers of
16- and 32-element groups with any midpoint and overflow results.
These groups start at zero and include the last partial group; the
AVX2 overlapping suffix can inspect a different last group.

| Suite | Elements | Inputs | Pairs per size, layout and seed |
|---|---:|---|---:|
| `hot` | 4,096 | [Earlier ordinary inputs](odd-plan.md#workloads), signed magnitudes near one | 16 |
| `v3` | 4,096 | Same, AVX2 comparisons | 11 |
| `legal` | 4,096 | Same, including the approximate controls | 8 |
| `mixed` | 4,096 | Earlier mixture with about one witness per 128 elements | 10 |
| `tiny` | 4,096 | Earlier exponent-zero factors and addends | 10 |
| `spread` | 4,096 | Pseudorandom signed words, rejecting exponent 255 | 10 |
| `ties` | 4,096 | Every lane halfway; about 3/4 with a hidden addend | 10 |
| `none` | 4,096 | Ordinary distribution, reject wide midpoint results | 10 |
| `branch` | 65,536 | As for `none`, then replace about 1/32 with a witness | 10 |
| `size` | 3, 17, 33, 257, 65,539 | Ordinary, unaligned vector starts and tails | 7 |
| `stream` | 16,777,216 | Ordinary, 128 MiB total row traffic | 4 |

For `ties` multiply signed 1.5 by signed `1+j/128` for odd `j` in
1..31. The product is an odd multiple of `1/256` between magnitudes
one and two. Add zero or signed `2^-80`. The `branch` witness is
`3fc0 3f83 1780`. Repeating a fixed array can train the branch predictor;
`branch` increases the working set too. No production frequencies are
implied. See [generator](bfone.c) and [all comparison pairs](bfone.py).

## Execution

Run once per suite on a clean parent, on a quiet host:

```sh
python3 -B benchmarks/bfone.py --cpu 11 --suite SUITE --out NEW_DIR
```

Time complete row calls through the same indirect C loop using
`CLOCK_MONOTONIC_RAW`, including tails. Check MXCSR outside the timed
region. Apply the [paired protocol, activity and scheduler exclusions](README.md).
Verify each arm byte for byte before timing and SHA-256 after each
batch. Calibrate both to at least 500 µs, warm up, then use 30 paired
blocks, randomizing arm order within each configuration. Reject a whole
session on failed checks. Save 804 comparisons, 24,120 blocks, time
per element, paired median speedups and percentile intervals over 10,000
resamples per comparison. Compile-time study is [separate](passes-plan.md#bf16-fma-follow-up).

Pretrial SHA-256 of sorted JSON maps on `z`:

```text
8bd829135e7797771add2f7c3e6d88eed1283b2b981748a4d95485b2d5d2714f  suites and pairs
84b22d0e54efb855d80181d76a058bf6091d10e20f6681e6c2b9cf1116525dc8  data and counts
56029e5a198b1e82df5d09dc6de2fcf2e0789dd667b566c4d16b25084b70bd77  linked text and symbols
045fa6f3e72afd8120cd07dafde15cc74a72c9dd9917e98a574e8b9ec1873635  build artifacts
```
