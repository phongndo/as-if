# FFmpeg RMS graph trials on z

Freeze before timing. Use the [reference source and audio](../docs/rms.md)
with `make ffmpeg-build speech-fetch` and `make -j2 ffmpeg-check`.
First require `make check replay rms-all`. Keep the filter compiler flags
from the reference build (including `-fno-signed-zeros`), Clang 23.1.5,
one physical core and no filter graph worker pool. Never time `trace` or
the deliberately incorrect `naive` build. Use the same timer, worker
function, allocations, and static FFmpeg libraries for both sides.

## Questions and controls

The primary endpoint is elapsed time of the **entire mono graph**, stock
over `combined`. Attribute arithmetic separately using `channels` over
`combined` and `direct` over `cut`. Measure stock over `direct` for the
effect of RMS inlining with dynamic channels and `direct` over `channels`
for specializing the channel count. The original functions are retained
for fallback. Include the cost of computing both cutoffs on every
specialized frame. Measure and report the text-size tradeoff. Expect
that specialization can matter even when divide and square root overlap
with the other loop work. Retain all five comparisons for each workload.

## Inputs and timing

* Use 16 kHz PCM, 1,024 samples per input frame with a partial last
  frame. Map seeds 11, 29 and 47 to the three clips in the order in the
  [credits](../docs/rms.md#speech-credits). Convert signed samples exactly
  by dividing by 32,768. The seeds also set the randomized block order.
* Primary `mono`: binary32, `stop_periods=-1:stop_duration=0.1:stop_threshold=0.01`.
  Keep defaults for detection (RMS), window (20 ms) and stop mode (all).
  Secondary `double` (binary64 mono) and `stereo` (binary32 with a second
  channel delayed by 16 samples and wrapped) add `start_periods=1:
  start_duration=0.02:start_threshold=0.01`. Stereo is synthetic.
* Start with the samples resident in memory. Time graph creation, frame
  allocation and input copies, filter processing, collecting all output
  samples, PTS, durations and frame lengths, draining EOF, and destruction.
  Exclude loading libraries, decoding the recording, conversion of PCM to
  float, instrumentation, correctness checks and hashing. This measures the
  in-process filter graph. It excludes CLI startup and media codec costs.
* Run `python3 -B benchmarks/ffmpeg.py --cpu 11 --suite SUITE --out DIR`
  independently for each suite. Require equality with the original-only
  executable code before timing, plus all output bytes on every timed call.
  Reverse object link order for the second layout. Report ms per clip and
  paired median speedup with a 95% percentile interval from 10,000 block
  resamples. Keep results separate by layout and clip. Use 30 pairs per
  comparison after calibration and warmup, no trimming. Reject entire
  sessions on output or timer failure, dispatch error, CPU migration or
  competing load per [the host checks](README.md#host-activity).
