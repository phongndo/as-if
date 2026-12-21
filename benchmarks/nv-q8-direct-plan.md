# Does the gain require changing the matrix format?

Follow-up to the [packed comparison](nv-q8-plan.md), planned before
timing these variants. Use the same host, core, raw GGUF matrix and
encoded activations, six designated inputs, output words, software,
flags and exclusions. Only the x86 eight-lane result qualifies here.
Keep 30 randomized paired blocks per seed for both link layouts. Retain
the archive, source pin, checks and disassembly observations.

## Primary comparison

Compare the installed ggml row loop with a four-row AVX-512 VNNI
and VBMI kernel reading the original 36-byte superblocks directly.
Use the gate/up width and one matrix. Charge the candidate for
activation preparation on every call. Allow no weight preparation or
scratch allocation outside timing beyond the caller's fixed buffers.
A win requires all six bootstrap lower endpoints above one. Compute
and check every output bit against the same independent references.

## Practical controls

- Run both widths with the hot matrix and with 64 separate copies.
- Test a single-row function that can be called through the ggml
  dot ABI. No persistent activation workspace is available to it.
  Prepare the activation factors in the dot itself. Use the same
  row invocation count as the installed library.
- Compare the four-row kernel with the first study's eight-lane
  VNNI tile on reused weights. The tile starts with packed data and
  still prepares activations. This measures the benefit of an offline
  representation change after paying the setup cost.
- Keep the GGUF inputs identical across all arms. Compare all widths
  and report regressions and interval overlaps. Only the preselected
  primary comparison qualifies for a confirmatory conclusion. These
  are raw dot latencies on one core. Neither the rest of the model
  nor a loader or application speedup is covered.

All CPU implementations must pass the mixed, saturated, cancellation
and tree tests. Test both direct paths with the last record adjacent
to a guard page. Verify preservation of a nonparticipating output
guard, input immutability and legal matrix and activation misalignment.
The reference library is a local third-party binary. Check the actual
function dispatch and instruction stream. No machine settings change.
