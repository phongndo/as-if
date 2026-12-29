# Do the oracle, diagnostic build and mapped image return the same words?

[Mathematical oracle](math-audit.md) · [Source translation](math-core-lean.md) · [Image proof](machine-code.md#checking-an-image-and-challenging-a-proof) · [Capture](../tests/oracle/evidence/scalar-words.json.gz)

A caller can tell `+0` from `−0` or inspect a quiet NaN's payload.
A mathematical oracle can deliberately ignore some of these distinctions.
Even two correct roundings can differ on the unspecified bits. The
question here is whether three **specific builds** agree on all of them.

On a Ryzen 9 9950X, the [full comparison](../tests/oracle/scalar_words.c)
checked each binary32 input against the following three paths.

| Path | How it is identified | Independent question |
|---|---|---|
| [Scalar candidate](../tests/oracle/candidate.c) | The object has the identity in the [comparison ledger](../tests/oracle/evidence/revisions/builds.json). | Is this the object that inherited the historical reference comparisons? |
| [Instrumented C](../tests/oracle/checked_core.c) | Separate translation unit with Clang's undefined behavior, local bounds and float-to-integer overflow diagnostics. Signed wraparound assumptions disabled. | Does this build complete the same inputs without a diagnostic and preserve raw results? |
| [x86-64 image](../AsIf/X86/Image32.lean) | Check file bytes, function addresses and loaded instruction and constant sections. | Does the image used by the machine proof agree on bits the theorem leaves open? |

The [record](../tests/oracle/evidence/scalar-words.json.gz) names revision
`334fabf33b49`, Clang 23.1.5 and the exact flags for each build. All
100 unary outputs and both results of `sincosf` agreed on all $2^{32}$
inputs. This gives $102\cdot2^{32}=438{,}086{,}664{,}192$ comparisons
of output triples. The worker checks nearest-even rounding, gradual
underflow and the x86 control bits on entry and exit. The statement
excludes floating-point flags, errno, traps and behavior under other
modes. The ordinary and diagnostic builds can call the system `sqrtf`.
The linked image has no such import.

## Which observation did the test protect?

The [historical transfer](math-audit.md#do-the-results-transfer-to-one-candidate-build)
established which candidate object represents the interval ledgers.
The [image sweep](../tests/isa/image32.c) compares normalized digests
for the unary entries. Neither comparison by itself checks raw
candidate-to-image equality. Here the driver compares **integer words
during execution**. It also rejects signaling results, even identical
ones. On input NaNs a separate prediction requires the quieted input
including sign and payload or the fixed canonical word, according to the
[function inventory](../tests/oracle/apple_direct.py).

For `sincosf` the candidate reference is its two separate calls.
The other paths call the paired entry. With disjoint destinations the
test compares both results, with witnesses before, between and after
them. It also uses exactly coincident destinations for all $2^{32}$
inputs and checks the final cosine word and the adjacent witnesses.
This says nothing about intermediate stores, writes beyond the witnesses
or other overlaps. See the separate [memory contract](machine-code.md)
for the image theorem.

### A correct answer to the wrong question

In the initial sample, substituting `+0` for the `−0` argument of
`exp2f` on all paths went undetected. The words agree, the enumeration
counters still advance and the sum does not change. The
[revised driver](../tests/oracle/scalar_words.c) checks the argument
bits against the enumerated word separately. The `argument` control
now requires the message `wrong floating-point argument`.

The outer 16 bits assign a slot to one worker. Within each slot the
low bits visit a full reverse cycle starting at the slot number modulo
16. A check inverts the cycle at each comparison and checks the final
length. The [sample](../tests/oracle/scalar_sample.py) takes the first
word of each slot, including both zeros, both infinities, quiet and
signaling NaNs, and the [cube-root witness](math-core-cr.md#the-cube-root-shift).
This validates the enumeration and argument held by the driver. It
does not independently trace every call instruction at run time.

### Was the checked code instrumented?

A separate [diagnostic test](../tests/oracle/sanitize_controls.c) must
reject five defects, including the old signed shift at `0.5f`. That
test alone could pass even if the comparison linked an ordinary object.
The [build check](../tests/oracle/scalar_sample.py) reproduces the
measured object and driver hashes. For the live comparison and the
[shift census](shift-guards.md), `nix develop` would put the checkout's
`outputs/out/lib` in the executable's `RUNPATH`. The [link check](../tests/oracle/sample_link.py)
pairs each archived executable hash with the full-file hash obtained by
repeating that link without the unused search directory. The archive
readers still require the original hashes.

The build check counts 347 direct calls to ten kinds of aborting
sanitizer handler in the instrumented object and matches the location
and target of each after linking.
An uninstrumented replacement, a missing call, a displaced call and a
wrong target must fail. These counts describe the emitted instructions.
There is no requirement that a correct call ever execute a handler.

The [source check](../tests/oracle/scalar_words.py) also examines
74 polynomial call sites in Clang's syntax tree, before the array bounds
are lost through pointer conversion. It checks the declared shapes,
the count or degree supplied to each family, and the minimum number
of pairs used by the Dawson loop. This check covers only those call
sites. Other arrays, the interpretation of C by the compiler, the
choice of diagnostics and uninstrumented operations remain separate
obligations. No diagnostic on an exhaustive input run is still short
of a proof of C definedness.

## What can be replayed?

```sh
python3 -BO tests/oracle/scalar_record.py
python3 -BO benchmarks/unit.py --suite scalar_record
make oracle-scalar-sample
```

The [reader](../tests/oracle/scalar_record.py) rebuilds the predictions
from 6,400 [historical interval rows](../tests/oracle/evidence/revisions/results.gz)
and the [quiet-result domains](../tests/oracle/apple_domain.py). It
checks all 6,528 retained sums, the quiet counts, completion, ordered
controls, build settings, binary identities, source digests, image
layout and acquisition times. A sum and a quiet count can survive a
permutation inside an interval. Replaying this archive cannot repeat
the direct comparisons. [Damage tests](../tests/oracle/test_scalar_record.py)
edit the parsed fields to exercise those checks independently of the
outer archive digest.

The sample runs 65,536 inputs per entry and the planted faults on Linux
x86-64. [Acquisition instructions](running.md#compare-scalar-builds)
describe a fresh exhaustive run. Neither this measurement nor the
[older AArch64 record](../tests/isa/image32_record.py) establishes the
same raw comparison on Arm.
