# Ordered CPU RMSNorm comparison

This plan follows an exploratory sweep on synthetic rows. That sweep
varied the number of accumulators, vector width, transpose shape and
endpoint evaluation. It favored a 32-lane reduction with packed endpoint
division. Several row-parallel controls beat it on short rows. The
[driver](mean.py) fixes the comparison schedule before confirmatory timing.

## Observable result

For a nonempty row square each binary32 input at that precision. Add the
rounded squares to +0 left-to-right in binary64. Divide by the row length
in binary64 and narrow to binary32. Add binary32 `0x358637bd`, take the
square root, divide 1 by it, then multiply each original element by that
scale. Round every step to nearest, ties to even with gradual underflow.
All timed inputs and outputs are finite. Demand every output bit, including
zero signs. Flags, traps and errno are outside this contract.

The [guard](../kernels/square_mean.h) accepts a striped sum only if both
ends of its certified range give the same narrowed mean. Include the full
cost of rereading and replaying the ordered sum on rejection. Exclude
a guardless control from timing because the midpoint rows falsify it.

## Operators and data

Call the actual `ggml_compute_forward_rms_norm` in the installed
`libggml-cpu-zen4.so` from llama.cpp build 12977, commit `1579b02`. Pin
the binary, its base library, private compute parameters and tensor header.
Also compare the following Clang controls with the candidate. Each call
receives the same descriptor ABI, a single worker, contiguous disjoint
input and output arrays and no learned affine factor.

- `serial` fuses the copy and scale into one output pass and keeps the
  dependency chain in each row.
- `tile8` transposes 8 by 8 blocks in registers and accumulates eight
  ordered rows per vector. `tile16` uses 16 by 16 transposes. Both process
  16 rows together when available. Smaller groups use an eight-row block
  when supported, paired independent chains and a serial remainder.
- `guarded` processes one row at a time. It vectorizes within a row,
  including on calls with only one row.

Primary endpoint is the paired time ratio of ggml to guarded on `d0`.
Also compare against both applicable types of optimized control. Repeat
the ggml and tile8 comparisons on `d1`. Each capture contains 400 calls
in observed order from a single Inkling 2 Mini CPU decode on the M5 Pro.
There are 256 single-row and 96 two-row calls of width 2304, and 48
eight-row calls of width 128. Preserve all repeated inputs. Replay the
arithmetic on Zen 5 in fresh disjoint storage even where the original
graph had aliases. No inference, graph scheduling, learned scaling or
token generation time is inferred.

Additional cases in `schedule` isolate a 2304-element row, batches of
128 rows of widths 32, 128 and 2304, a 131-row width-2309 tail starting
four bytes past alignment, a forced-replay batch of 16 rows and a stream
of five separate 512 by 4096 tensors occupying 40 MiB per array. The
stream rotates 64 pseudorandom rows. Synthetic ordinary inputs have
random signs, exponents 115 through 128 and random mantissas. The
replay batch uses the width-2304 midpoint witness with randomized signs.
Only include the baseline comparisons listed in `schedule`.

## Controls and analysis

Run on a quiet 9950X core 14, sibling 30. Pause sweeps and builds.
Use Clang 23.1.5 and the [build recipe](mean.mk) with `-O3 -march=znver5
-fno-fast-math -ffp-contract=off -fno-lto -fno-math-errno`. Use separate
objects and both link orders. Verify the linked repetition loop, the
function addresses, the MXCSR controls, and the descriptor order by an
independent callback for 1, 2 and 7 repetitions. Recompute every expected
row with the [integer reference](../tests/kernels/square_mean_ref.py),
compare against the two pinned physical captures, and preflight all arms
on every workload. Check input immutability and count guard hits outside
the timer. The stress rows must all reject and the other selected rows
must all accept. Recheck bytewise after poisoning the output for every
call to the timer. Inputs, descriptors and storage are prepared before
timing. Time all repeated operator invocations, including all row reads,
epilogues and output writes.

Use the [session protocol](README.md) with seeds 11, 29 and 47. The
capture bytes stay fixed across seeds. Calibrate to at least 0.5 ms for
the faster arm, warm up both at that repetition count and collect 30
randomly ordered paired blocks per configuration. Normalize elapsed time
by input elements. Also report time per 400-call capture. Use the median
paired ratio and 95% interval from 10,000 independent block resamples
within each configuration. Do not pool seeds, link orders or different
workloads. Record regressions, raw pairs, element counts, text sizes,
source, library and input hashes. Reject entire sessions on harness or
activity failures, retain the reason and repeat the same design. No
sample trimming or selective restarts.
