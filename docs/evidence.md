# Image quantization: prior evidence and proof boundaries

This page covers the earlier divisor-257 workload. The current compiler
and tensor-kernel project starts with [the BF16 case](bf16.md).

## Current checkout

1. [`equal_of_sharedEdges`](../AsIf/Semantics/Thresholds.lean) proves agreement
   on an ordered interval if two monotone byte maps cross each threshold at
   the same adjacent inputs. It assumes those crossings exist.
2. [`unique_nearest_on_grid`](../AsIf/Optimizations/Quantize257.lean) proves
   an integer minimum: `257 * 0xff00ff = 2^32 − 1`. A grid of candidate
   multipliers has spacing `2^-32` here. Relating actual rounding and
   encodings to that grid is a separate obligation.
3. The [C functions](../experiments/quantize257/channel.c) guard NaNs and
   nonpositive inputs, cap positive overflow and otherwise truncate the
   binary32 biased sum. Compile without reassociation, reciprocal permission
   or contraction. Test with round-to-nearest ties-to-even, gradual underflow,
   masked exceptions and unobserved status flags.
4. [`channel.check`](../llvm/channel.check) describes what the pinned compiler
   emits for these functions. Clang may infer `nnan` on the guarded multiply.
   Preserve the distinction between compiler inference and the flags a
   proposed transformation is allowed to add.

## Optional lead reference on z

The earlier Nous study is available read-only in
`~/nous/projects/llvm-float-rewrites/optimization/` at Nous revision
`476d0a2c2a440ce7554a151349dcc43711b64eb7`. An older archive under
`~/nous/.local/llvm-fp-research.zip` uses `projects/001` and has SHA-256
`c85af8a8471f201dfe060f359f21778a13bce82724087fc00997560512105a94`.
If the directory changes, use `git -C ~/nous show REV:PATH` with the
revision above. Keep the originals intact. No build path may refer to Nous.

| Question | Where to look in the earlier study |
| --- | --- |
| What was the idea? | `QUANTIZATION.md`, `SLICES.md`, `REPLAY.md` |
| How were rounding boundaries verified? | `proofs/QScale.lean`, `QCert.lean`, `QVerify.lean`, `QOutcome.lean` |
| Which broader conditions were sufficient? | `proofs/QFast.lean`, `QRecognize.lean`, `QPolicy.lean` |
| What assumptions connect the rule to LLVM? | `proofs/QSlice.lean`, `QScope.lean`, `QTight.lean`, `research/late.py`, `bench/late/bind.cpp` |
| What did the prototype do? | `experiments/quantize/fast.patch`, `bench/quantize/`, `bench/late/`, `results/late/` |

The old report recorded 505 sites in 46 files, mostly inlined copies of
one source pattern. It reported 1.153–1.170× RGB8 encoding speed on one
Ryzen 9 9950X under aligned layouts. These are prior observations and a
replication target. Keep fresh measurements separate.

## Source pins from the pilot

- [ImageMagick source helper](https://github.com/ImageMagick/ImageMagick/blob/c2a497ac3de9dbf57002bd20d9445d252146ee80/MagickCore/quantum.h#L114-L129)
- [LLVM language reference](https://github.com/llvm/llvm-project/blob/5abb942d083bc06949b45ab6617ef0e59883d0d4/llvm/docs/LangRef.md) at the earlier development revision. Recheck against the LLVM version under test.
- [ir-lean](https://github.com/phongndo/ir-lean/tree/8c8aa2d355bbc31ea7c818a3b22b08f2df5cc7b1) and [FloatLib](https://github.com/lean-dojo/FloatLib/tree/1f57cff33a33aceea760e09002b1166733c25356)

Pin and attribute dependencies. Check licenses and preserve notices before
porting source. Derive a minimal standalone proof or port only the needed
dependencies. Keep private traces, archive contents and external checkouts
out of the repository. Document any trusted parser, extraction, compiler,
target model or verification tool between a theorem and a benchmark claim.
