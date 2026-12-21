# Independent review of the inherited results

The reference tree is `75a79f767b7779d53a85dfc01bfbd352a951f669`, the
unchanged parent of the initially empty working change in the default jj
workspace. No other jj workspaces were present. The historical claims in
[the register](claim-register.md) refer to this tree. Each finding below
distinguishes observations on that tree from later changes.

Local tests use host z, AMD Ryzen 9 9950X, microcode 0xb404035, x86-64 Linux,
the pinned shell (Clang and LLVM 23.1.5, Lean 4.37.0), default round to
nearest, gradual underflow unless stated. The checkout already had build
products, third-party inputs and ignored logs. An incremental test here
does not demonstrate that a new clone will build or recover those inputs.

## CLM-011. A name does not establish function semantics

**Refuted** for arbitrary ordinary LLVM IR. The [minimal module](../tests/llvm/adversarial/shadow.ll)
defines an internal pure, terminating, nonthrowing function named `sechf`
returning 2. Its comparison with 1 is true. On the baseline, run the
following with the fixture copied into place.

```sh
make -B plugin
for pipeline in 'default<O3>' 'function(as-if-century),default<O3>'; do
    opt -load-pass-plugin=build/AsIf.so -passes="$pipeline" -verify-each \
        -S tests/llvm/adversarial/shadow.ll -o - | grep 'ret i32'
done
```

The first pipeline returns 1 and the second returns 0. A separate rebuild
with the flags from llvm/targets.mk matched the inherited plugin SHA-256
`dffad4fbe233a9667bf1571550d25788609a1107ec4ec846c330a1d621bf24f4`.
`CenturyPass::classify` accepts the name and memory attribute, then uses
the range of mathematical sech. No rounding, NaN or interposition is
needed. The IR verifier accepts both results. This is a failure of the
rewrite precondition, independent of the numerical quality of the kernel.

## CLM-015. The reduction starts at tile summaries

**Refuted** as a sufficient condition on the C leaf computation. The
[gap-one witness and two scaling defects](attention-boundary.md)
distinguish the Lean result from the claimed implementation bridge.

## CLM-025. The inherited tests were insufficient

**Refuted** for the full-domain claim. The original incremental
`direnv exec . make check` on z exited successfully, including the native
LLVM sweeps. These check selected predicates relative to implementations.
They did not detect the [incorrect numerical words](math-audit.md) or
the [name collision](#clm-011-a-name-does-not-establish-function-semantics).
[Corrected tail results](math-tails.md) cover the seven listed ranges.

The [compiler audit](compiler-audit.md) also reproduces loss of
nontermination and a comparison that changes with a real libm binding.

A [second full-domain failure](exp2-rounding.md) shows how a shared
binary64 reference hid errors in exp2. It changes a causal attention
result even with reproducible arithmetic across CPUs.

## CLM-024. Finite operands and vector length

**Overstated** for physical lanes. [Dot2 and vector length probes](cross-audit.md)
distinguish agreement on normal inputs, overflow, NaN propagation and
implementation-specific choices of active lanes. The observed discrepancies
are consistent with the narrower statements about the Lean models.

## Can a failed launch report a perfect sweep?

**Refuted** for the inherited scalar driver's coverage implication.
The [fault injection fixture](../tests/oracle/fail_threads.c) makes
every thread launch return EAGAIN. It initializes the synthetic handles,
makes joins return ESRCH and disables the clock. No worker executes.
On z, testing the headers and `tests/kernels/math_core_cr.c` from
`75a79f76` with Clang 23.1.5 gave exit status zero after 96 failed
launches. Each of the six functions was reported with zero errors over
4,294,967,296 inputs. The same failure occurred at `cda79d04`.
The counters start at zero and both pthread return values were ignored.
This invalidates the inference from the exit status to coverage.
There is no evidence that any particular historical run lost a worker.

Replay on Linux with the fixture from this checkout and the other files
from the indicated revision. Setting `TEST_FAILED_JOIN=1` switches to
synthetic successful creation followed by failed join.

```sh
env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O2 -fno-fast-math -ffp-contract=off \
  -march=native -pthread tests/oracle/fail_threads.c tests/kernels/math_core_cr.c \
  -Wl,--wrap=pthread_create,--wrap=pthread_join,--wrap=clock_gettime -lm -o build/fail-threads
build/fail-threads --all
TEST_FAILED_JOIN=1 build/fail-threads --all
```

The same unchecked pattern occurs in LLVM native harnesses, the
vector sweeps and the Metal host checkers. The NEON sweep has an
additional counting issue. With 12 partitions it strides by four
starting at multiples of floor(2³²/12), or 357,913,941. Each of the
first 11 partitions reads three words also checked by its successor.
The last partition has length 357,913,945 and wraps three words past
the end back to zero. This covers every input but counts 36 twice.
This observation concerns the loop in `math_core_neon.c`, independent
of any historical zero-error claim.

The [checked helpers](../tests/sweep_threads.h) terminate the driver
on launch failure, join failure or worker cancellation. The NEON
driver partitions 2³⁰ vector indices by consecutive integer endpoints,
then multiplies both endpoints by four. `make oracle-thread-errors`
on Linux x86-64 injects each failure into the scalar driver and checks
for the expected diagnostic, nonzero status and absence of a completed
sweep line. Both cases passed on z. This exercises the shared error
handling, not the numerical comparisons in the workers.

### Successful status with no work

At `393c50f5` I linked [a synthetic thread backend](../tests/llvm/adversarial/skip_workers.c)
to each of the 31 `tests/llvm/*_native.c` drivers using `sweep_start`.
The backend returns success twice, writes a valid-looking thread ID
and a null join value, and never calls the entry point. This deliberately
violates POSIX. A conforming runtime can still deliver an early exit
from the thread via `pthread_exit(NULL)`. Both look like success to
a driver that only checks return codes and cancellation.

On z (Ryzen 9 9950X, Clang and opt 23.1.5) all 31 processes exited
zero after 16 synthetic launches, 16 joins and zero worker invocations
per process. I used each driver's `make -n NAME-native` compile and
transform commands, adding the fixture and both linker wraps only
to the final link. For `rsqrt` I repeated the experiment with the
driver at `75a79f76` and the same recent plugin. Both printed
`0/25769803776 diffs`. The denominator is a literal. Each partition
contributes its initial zero mismatch count. The separate 14
binary64 edge comparisons do execute.

This refutes the claim that passing those drivers independently
certifies coverage. It gives no estimate of missing work in
historical executions or the accuracy of any transform. No timings
from the fault experiment are usable.

The shared helper now starts a small wrapper. After a normal callback
return of `NULL` the wrapper writes a completion bit and returns the
address of its own slot. The joining thread checks both. With the same
fault, all 31 rebuilt drivers on z exited 1 at the first join, without
a total. [Real-thread controls](../tests/oracle/thread_control.c)
also exercise mismatched slots, reuse, an early exit with a forged
slot pointer, an error result and the cancellation sentinel. They
passed on Linux with Clang 23 and on arm64 macOS with Apple Clang 21.
The four updated Apple host sources passed syntax checks there.
No Metal kernels ran in this test.

`make oracle-thread-errors` exercises the scalar driver, the
[real-thread cases](../tests/oracle/threads.py) and a link of the
reciprocal-root driver to the empty backend on baseline x86-64.
The last link uses untransformed predicates so it needs no plugin.
Thread return alone still says nothing about traversal within each
worker or the mathematical accuracy of a reference.

## CLM-012–021. Incomplete runtime pool

**Refuted** for unconditional progress of a threaded model dispatch.
The [pool regression](../tests/kernels/llm_pool.c) injects EAGAIN on
worker creation without changing any system limit. Build on z with
`env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O3 -ffp-contract=off -fno-fast-math -march=native -pthread tests/kernels/llm_pool.c -lm -o build/test-llm-pool`.
The pool source at `c8fab186` was unchanged from the inherited
revision. The first injected failure returned an eight-participant
pool, with seven launch attempts, six successes and zero joins.
An additional dispatch timed out after one second. The reason follows
from the synchronization protocol. Each worker contributes once per
generation. The caller waits for seven completions before advancing
the generation, and only six workers can increment the counter.
This finding does not invalidate an output from a successfully
completed dispatch. A separate null-allocation path in the old constructor
dereferenced an unchecked per-worker argument pointer.

The constructor now reserves worker arguments in the pool, stops and
joins the initialized prefix on a failed launch, and returns null.
Dispatch on null is the existing serial path. All four experiments
requesting eight participants now fail explicitly if the pool is
unavailable. Shutdown reports a join error and does not release
potentially live storage in that case. The API still requires a single
owner and synchronous non-reentrant jobs.

`make llm-pool` passed on the Ryzen 9950X. So did a Clang build with
`-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`
and an M5 Pro build using `-std=c11 -O3 -mcpu=native -ffp-contract=off
-fno-fast-math -pthread -Wall -Wextra -Werror`. The test fails each
launch position of an eight-participant pool separately. It counts
successful joins, then verifies serial fallback and range and stride
coverage with 1 through 16 participants. It does not establish
absence of data races or check a model's numerical contract.

[Training and scientific kernel audit](training-audit.md) examines CLM-023.

## Inkling trace controls

At `86b42752` the code for inspecting our own experiments allowed
three false passes. The reader checked permutations and sorted scores,
yet ignored the eight consumed expert IDs and the declared observation
mask. Replacing the first-ranked ID with the ninth, or dropping all
route records, gave the same parsed result. Comparing snapshots
also hid swaps among tied experts below the first eight and counted
a zero sign change as zero changed lanes.

The synthetic intervention controls checked the location and direction
of an adjacent binary16 edit. A pair at a later location could pass
while a differing earlier V cell still held its starting word. Such
a pair cannot lie on the specified path. Finally, `splice` consumed a
one-shot iterator in validation and then copied no data. The recorded
mix generator passes a list. The [portable controls](../tests/inference/inkling/test_observation.py)
exercise all three issues. These were weaknesses in the tools we
added during review. None establishes a discrepancy in a model run.
