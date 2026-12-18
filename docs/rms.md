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
functions on z contain scalar multiply/add/multiply/subtract/max, an
integer conversion, a divide and a square root, in both widths.
Configure reports LGPL 2.1 or later. The
[fetcher](../tools/reference.py) checks the tarball digest and Git blob
IDs for the license, configure and both filter sources. Keep the extracted
source, license and generated objects local.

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
