# Can eliminating a false dependency fix the slow dot?

Preregistered after the [direct comparison](nv-q8-direct-plan.md) and
after instruction inspection and LLVM scheduling simulation. The stock
Clang 23 single-row implementation lost every pair against ggml.
This follow-up uses exactly the same inputs. It tests a mechanism on
that implementation and host. It supplies no held-out prompts.

Clang used the previous sum as the otherwise undefined merge source
in both VPINSRW instructions. Their live lanes do not depend on the
old sum. For the hot gate/up projection, does using a preexisting loop
invariant zero for both merges reduce elapsed time? Only an improvement
whose bootstrap lower endpoint exceeds one for every seed and both
layouts qualifies. A separate pair versus ggml measures competitiveness.
Report slower results and the spread across layouts too.

Build the Clang row object with the same flags, stopping just after
EVEX compression. Run an identity pass or [PinMerge](../llvm/PinMerge.cpp).
Resume with the same LLC pipeline and verifier. Require identical .text
to the first direct study in the identity case. Only the two VEX source
fields may differ in the two unlinked objects. Check every other object
byte, the selected Lean input bytes, and the linked instruction streams
including the loop and indirect call site. Give both wrappers the same
alignment modulo 64. Link a reverse-order control. Both call the same
ggml wrapper with the same ABI. Keep compilation, verification, startup
and disassembly outside the timings.

Follow the [original protocol](nv-q8-plan.md) for the six captures,
CPU 14 on z, masks, flags, host exclusions and statistics. Each call
gets raw GGUF weights and Q8_0 activation bytes, returns all raw
binary32 rows in the x86 order, and observes no FP flags. Check the
integer oracle, synthetic edge cases, both link layouts, output poison,
raw versus packed substitutions, rotated streaming controls and
immutability. Each comparison has 30 randomized paired blocks after
calibration to 0.5 ms and warmup. Record the actual block durations.
Run both comparisons on both widths with one hot matrix and 64 copies.
Only the hot gate/up identity-versus-merge comparison is primary.
Apply the paired median and 10,000-draw percentile interval, and
inspect lag and order effects. Do not extrapolate to other compiler
versions, dependency patterns, hosts or model throughput.
