# RMS silence detection

## Reference workload

[FFmpeg at `bd505dec`](https://github.com/FFmpeg/FFmpeg/tree/bd505dec27ddadfdee2ee870c7eec1660a6806ae)
defaults to RMS in `silenceremove`, with a 20 ms window. Trimming itself
is off until the user selects start or stop periods. With trimming on:

* [`config_output`](https://github.com/FFmpeg/FFmpeg/blob/bd505dec27ddadfdee2ee870c7eec1660a6806ae/libavfilter/af_silenceremove.c#L223)
  selects one detector for the graph. Thresholds can change at run time.
* [`compute_rms`](https://github.com/FFmpeg/FFmpeg/blob/bd505dec27ddadfdee2ee870c7eec1660a6806ae/libavfilter/silenceremove_template.c#L225)
  adds the entering square, subtracts the departing square and clamps the
  rolling sum to zero. It returns `sqrt(r / window_size)`. The denominator
  grows from 1 to the configured length. Start uses `>` and stop uses `≤`,
  with `any` or `all` channel aggregation. Each sample that gets as far
  as the channel loop makes an indirect detector call per channel.

## Removing both rounded operations

Let `x` be the already rounded, clamped sum and `d` the result of converting
the current window length to the working precision. Both the division
and the square root round to nearest with ties to even. For a nonnegative
threshold `y`, first compute the closed upper bound
`i = RD(y · nextUp(y))` for the quotient, with explicit endpoints for the
largest finite value and infinity. [The root proof](root.md) justifies
this first step. Then pull `i` back through division:

```
RN(x / d) ≤ i  iff  2x < d · (i + nextUp(i))
                  or 2x = d · (i + nextUp(i)) and i is even.
```

Here the right side is exact arithmetic. At the last finite `i`, use the
next power of two as the virtual successor. At `i = +∞` accept everything.
Taking the greatest admissible input code `k` leaves just `x ≤ k` for
stop or `x > k` for start. This preserves the original two roundings.
For example, in binary32 with `y = 0x3c23d70a` (0.01 rounded) and
`d = 320`, `RN(RN(y·y)·d)` is `0x3d03126e`. The original accepts
`x = 0x3d03126f` on the stop side. With the same window and a zero
threshold, the first 160 positive subnormal inputs round to zero on division.

* [`Preimage.run_iff`](../AsIf/Optimizations/Preimage.lean) handles
  arbitrary finite chains of square roots and positive rational scaling,
  rounded after each operation. `search_eq` justifies searching with the
  original computation as the oracle. `certificate_iff` reduces checking
  an independent result to at most two neighbors.
* [`Dyadic.encode_iff`](../AsIf/Float/Dyadic.lean) and `fast_eq` give an
  alternative using integers. Express a bound in subnormal units as
  `z · 2^a / 2^b`. The leading bit of `z` determines the binade and the
  number of bits to discard. Subtract one code if the bound is strict
  and no nonzero bit was discarded. Clamp to the largest finite code last.
* [`RMS.correct`](../AsIf/Optimizations/RMS.lean) proves the resulting
  two-product method for both comparisons. For a significand `M` on a
  grid of spacing `s`, the adjacent value is `(M+1)·s` even across a
  binade boundary. The two integer products are therefore `M_y·(M_y+1)`
  and `M_d·(2M_i+1)`. They fit in 49 bits for binary32 and 107 for
  binary64. The proof also bounds shifts and the unclamped temporary.

The contract covers all magnitudes from zero through positive infinity,
with `0 < d < +∞`, under gradual underflow. Either signed zero represents
zero. Only the Boolean is observed; flags, traps, NaN payloads and errno
are excluded. The numerical theorem starts at the rolling sum. The C
implementation, input conversion, window management and scheduling
need their own evidence.

## Numerical tests

`make rms-isa rms-all` builds the [integer C version](../experiments/rms/cut.h)
and [hardware checks](../tests/isa/rms.c) using `clang -O3 -fno-fast-math
-ffp-contract=off -fno-lto -fno-math-errno`. The tests require the usual
masked, nearest-even, gradual-underflow MXCSR. The emitted code on the
Ryzen 9 9950X has `divss`, `divsd`, `sqrtss` and `sqrtsd`.

* 8,192 observations matched [Lean](../tests/isa/RMS.lean) for the root,
  division and composite cuts, the rounded quotient and the rounded
  square root. SHA-256 of `./build/rms-isa` stdout:
  `1023b48f9f210c530c8919cba73742b3c22d9935be82e3b0c8580b9dfe46b84b`.
* 4,194,304 generated cases per width passed boundary checks for each
  cut, also under Clang's undefined-behavior sanitizer (`-O2
  -fsanitize=undefined -fno-sanitize-recover=all`).
  The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
  which [hides it from UBSan](compiler-audit.md).
* For each of the 2,139,095,041 nonnegative binary32 thresholds through
  infinity, check a divisor of 320 and a second divisor drawn from a
  permutation of the positive finite codes. The lower endpoint must pass
  and, when it exists, its successor must fail. The sweep passed; it
  covers every threshold and every positive finite divisor individually,
  leaving most threshold/divisor pairs untested.

## Build

On Linux x86-64 in the pinned shell:

```sh
make ffmpeg-build speech-fetch
llvm-objdump -d --disassemble-symbols=compute_rms_flt,compute_rms_dbl \
  build/ffmpeg/libavfilter/af_silenceremove.o
```

The [build](../benchmarks/ffmpeg.mk) needs no system FFmpeg. It uses two
jobs, Clang 23.1.5, NASM 3.02, the CPU's native instruction set, no LTO,
and `-ffp-contract=off`. Configure also appends `-fno-math-errno
-fno-signed-zeros`; see `build/ffmpeg/ffbuild/config.mak`. The original
functions contain scalar multiply/add/multiply/subtract/max, an
integer conversion, a divide and a square root, in both widths.
Configure reports LGPL 2.1 or later. The
[fetcher](../tools/reference.py) checks the tarball digest and Git blob
IDs for the license, configure and both filter sources. Keep the extracted
source, license and generated objects local.

`make -j2 ffmpeg-variants` uses the pinned source and configure flags.
[The generator](../experiments/rms/ffmpeg.py) recompiles a control and
requires byte-for-byte agreement with the original `af_silenceremove.o`.
For RMS with full active windows it creates the following frame paths:

| Variant | Detector | Channels |
| --- | --- | --- |
| `direct` | inline the original divide and root | dynamic |
| `cut` | compare the clamped sum with a new cutoff per frame | dynamic |
| `channels` | same arithmetic as `direct` | specialize mono and stereo |
| `combined` | same arithmetic as `cut` | specialize mono and stereo |
| `trace` | count fallback calls, fast start/stop samples per channel and fast frames | as `combined` |

The variants retain the original fallback for the entire frame while a
live window fills, for other detectors and for out-of-range thresholds.
Computing the bounds from the current options each frame accommodates
runtime commands. The cutoff variants leave the rolling update intact.
The generator checks the specialized loops for indirect calls, divides
and square roots. It retains the generated C, compiler commands, objects
and disassembly in `build/ffmpeg/variants/`. The code-size cost is
substantial: `.text` is 16,315 bytes for the original, 43,803 for
`direct`, 44,155 for `cut`, 57,579 for `channels` and 57,627 for
`combined`, plus 162 cold bytes each.

## Graph tests

Run `make -j2 ffmpeg-check` after the build and speech download. The
[driver](../benchmarks/ffmpeg.c) uses `abuffer → silenceremove → abuffersink`.
It registers no new global filters. The original-only graph links against
the unmodified static libraries. Two additional link layouts include the
same filter and all four variants plus the instrumentation. All outputs
must match the original-only graph, including channel count,
rate, sample format, time base, every frame's PTS, duration and length,
and every returned PCM byte.

The [suite](../benchmarks/ffmpeg.py) passed on 83 controls, covering
1, 2 and 6 channels, run-time commands, full and filling windows, other
detectors, trims at either end and within audio, timestamp modes, zeros,
tiny values, infinities and NaNs. Tracing counted 449,690 fallback RMS
evaluations, 6,016 specialized start and 1,683,098 specialized stop
evaluations across these controls. Nine speech cases also passed. For
the three unmodified mono inputs with stop trimming at 0.01, the trace
counted 236,416, 266,896 and 221,537 specialized comparisons, respectively,
and 1,024 original comparisons on each first frame.

The normal-input counterexample above also changes actual graph output.
Feed 320 zero samples followed by binary32 `0x3e372dbf` and `0.5`, with
`start_periods=1:start_threshold=0.01`. The first nonzero sample squares
to `0x3d03126f`. Stock and all four variants emit just `0.5`. A separately
linked negative control with ordinary squaring emits both samples.

## Time per graph

The combined specialization more than doubled throughput on three
mono clips. Most of the mono gain came from eliminating the per-sample
indirect call and specializing the channel loop. The `channels` versus
`combined` comparison holds both changes fixed. In this session the
arithmetic alone gained 3–4% on binary32 mono and 23–26% on synthetic
binary32 stereo. Both mono formats need a [second session](retime.md)
before relying on the small arithmetic gains.

These [planned measurements](../benchmarks/rms-plan.md) used revision
`7e8bcbff6d511a3b3872ec98dbdbb2da2292bf7c`, one core of a Ryzen 9 9950X and the clips
below. They include graph creation and destruction, 1,024-sample input
frames, copies, filtering, output collection and EOF. Decoding, CLI
startup, file I/O, checks and traces are excluded. Time columns are
median ms per clip. Ratios are paired medians. Each range spans the
three clips and both link orders.

| Workload | Stock ms | Combined ms | Stock / combined |
|---|---:|---:|---:|
| [Mono, binary32, stop](../benchmarks/evidence/rms-mono.tar.gz) | 1.627–2.088 | 0.744–0.892 | 2.187–2.347× |
| [Mono, binary64, start and stop](../benchmarks/evidence/rms-double.tar.gz) | 1.721–2.073 | 0.792–0.930 | 2.172–2.233× |
| [Stereo, binary32, start and stop](../benchmarks/evidence/rms-stereo.tar.gz) | 2.022–2.509 | 0.814–0.948 | 2.491–2.667× |

| Workload | Stock / direct | Direct / channels | Direct / cut | Channels / combined |
|---|---:|---:|---:|---:|
| Mono | 1.517–1.620 | 1.387–1.410 | 1.087–1.117 | 1.034–1.038 |
| Double | 1.326–1.379 | 1.573–1.650 | 1.224–1.275 | 1.013–1.016 |
| Stereo | 1.276–1.330 | 1.572–1.604 | 1.265–1.278 | 1.233–1.256 |

For mono, clip 11, stock over combined was 2.199× [2.195, 2.203] in
the first layout and 2.344× [2.341, 2.345] in the second. The original
code was sensitive to placement. Each [archive](../benchmarks/README.md#first-cpu-study)
has all 30 comparisons with 30 pairs each, interval endpoints, compiler
commands and output digests. All recorded calls matched the original-only
graph. Stereo duplicates each
mono recording with a 16-sample delay and wraparound on the second channel.

## Speech credits

These excerpts from [LibriSpeech SLR12](https://www.openslr.org/12/) are
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Ogg files
and attribution records come from [librosa's audio collection](https://librosa.org/data/audio/).
The [registry at `052e15f5`](https://github.com/librosa/librosa/blob/052e15f59e858bc32effb31323284a73314eb0c3/librosa/util/example_data/registry.txt)
supplies the six SHA-256 digests. `oggdec` 1.4.3 decodes `.hq.ogg` to
mono 16 kHz signed little-endian 16-bit PCM. Hashes exclude the WAV header.

| ID | Author, work, reader | Samples | PCM SHA-256 |
| --- | --- | ---: | --- |
| `5703-47212-0000` | Marion Bryce, *The Ashiel Mystery*, Garth Comira | 237440 | `3f847e0d7bb4db12ae7596f7cd1c4c9c9634be1db11a0138231de0575c02e06b` |
| `3436-172162-0000` | Thomas Bulfinch, *The Age of Chivalry*, Anders Lankford | 267920 | `498958535a777e6901b4bac1f73958360659f023d60bad7bf6428865f26f2d08` |
| `198-209-0000` | Jane Austen, *Sense and Sensibility*, Heather Barnett | 222561 | `0598a5af8f115d4378b0328c3f11ebf546351735c086c0062ed029a337dfec0f` |
