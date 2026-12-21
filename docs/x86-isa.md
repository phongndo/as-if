# Unified x86-64 Numerical ISA Model in Lean

`AsIf/X86/ISA/` provides a reusable, single-state formal model of the x86-64
numerical instruction set in Lean 4, designed to verify real assembled ELF
machine code across scalar, AVX2, and AVX-512 numerical kernels without
writing bespoke mini-decoders per kernel.

## Architecture

| Module | Contents |
|---|---|
| [State.lean](../AsIf/X86/ISA/State.lean) | 16 GPRs, 32 512-bit ZMMs (`ZVal` with `toQWord`/`ofQWord` roundtrip theorems), 8 64-bit opmasks (`k0..k7`), `RFLAGS` (`CF, ZF, SF, OF, PF`), `MXCSR`, byte-addressed memory (`readLE`/`writeLE`, `readD`/`writeD`, `readQ`/`writeQ`, `writeU16` + disjointness/frame lemmas), `Permissions`, `VZEROUPPER`. |
| [FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) | Exact IEEE-754-2019 binary32 & binary64 arithmetic across all 4 rounding modes (`rn`, `rd`, `ru`, `rz`) backed by ISA-independent [AsIf/Float/IEEE754.lean](../AsIf/Float/IEEE754.lean): `add`, `sub`, `mul`, `div`, `sqrt`, `fmadd`, `fmsub`, `fnmadd`, `fnmsub`, `min`, `max`, `f32ToF64`, `f64ToF32` (with EVEX `{er}`), `rndscale`, `cvt*2dq`/`cvtdq2*`, `getexp`, `scalef`, and all 32 `VCMP` predicates with x86-64 NaN propagation and indefinite rules. |
| [Syntax.lean](../AsIf/X86/ISA/Syntax.lean) | Unified AST covering Legacy/REX GPR & loop/control-flow ops (`store64`, `shlImm64`, `or64`, `inc64`, `test32`, multi-byte NOPs), VEX/EVEX AVX-512 FP32/FP64/INT32/INT64 arithmetic, EVEX embedded rounding (`{rn-sae, rd-sae, ru-sae, rz-sae}`), `VRNDSCALEPS/PD`, `VCVTPS2PD`, `VCVTPD2PS`, `VCVT*2DQ`, `VCVTDQ2*`, `VGETEXP`, `VSCALEF`, `VPERMPS/PD`, `VPMULLD`, 256/512-bit moves, broadcasts, merging/zeroing writemasks, and opmask ALU/transfers. |
| [Decode.lean](../AsIf/X86/ISA/Decode.lean) | Byte-level decoder for Legacy, REX (including `movabsq`), 2-byte VEX (`0xC5`), 3-byte VEX (`0xC4`), and 4-byte EVEX (`0x62` with `R/X/B/R'/V'`, `aaa`, `z`, `b` broadcast / `{er}` rounding-control decode, compressed `disp8*N`, ModR/M + SIB). |
| [Semantics.lean](../AsIf/X86/ISA/Semantics.lean) | Address evaluation, lane-masked vector evaluation, deterministic `step` / `eval`, permission safety (`Safe`), `Run` / `Run.unique`, and bit-level opmask helpers (`buildMask16_bit`, `buildMask8_bit`). |

## Zen 5 Hardware Differential Validation

[The retained capture](../tests/isa/zen5.vectors) came from a Ryzen 9
9950X on z using the harness and assembly at `13bf30fa`, unchanged from
`75a79f76`. A local rebuild with Clang 23.1.5 and the flags in
[kernels/targets.mk](../kernels/targets.mk) reproduced every byte after
the harness changed to subtract integer text addresses and check I/O.
These are **206 observations across 134 distinct code sequences**.
Four labels split into two pairs sharing one routine per pair. Most
other repeats use two masks, including on unmasked instructions.

* `make x86-isa-record` hashes the capture and compares every recorded
  sequence with its linked ELF symbol through the associated end label.
  It replays all observations on the model without executing AVX-512.
  The [reader](../tests/isa/x86_capture.py) also submits malformed,
  partial and corrupted streams and requires specific failures.
* `make x86-isa` runs the [assembled code](../tests/isa/x86_isa.S)
  through the [native harness](../tests/isa/x86_isa.c) again. Both
  paths check all ordered input fields including actual code, mask and
  widths against the fixed inventory. [Lean](../tests/isa/X86ISA.lean)
  requires the first return to end the block and compares **9,364
  output bytes** against execution of the decoded instructions before
  return. The stored output is never used to predict the result.

Cases include FP32 and FP64 basic arithmetic, selected FMA variants,
embedded rounding, conversions, comparisons, min/max, permutations,
masked operations, shifts of the floating exponent, integer arithmetic
and opmask logic. The exact inventory is in the capture. Earlier
descriptions included integer SIMD shifts, integer bitwise operations,
`kandn`, `knot` and GPR broadcasts absent from these instruction
sequences. The inputs include infinities, subnormals, signed zeros,
quiet and signaling NaNs. There is no exhaustive instruction, operand,
fault, flag, address or scheduling coverage.

### Subtraction and the NaN sign

The inherited report describes an early implementation that negated
the second operand before propagating NaNs in subtraction. The capture
allows this case to be checked directly. In lane 12 of `vsubps`,
`ff800000 − 7fc00009` produced `7fc00009` on the 9950X.
[FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) agrees. Injecting the
old wrong output `ffc00009` must produce a model mismatch.

## End-to-End ELF Machine-Code Proofs Built on `AsIf.X86.ISA`

Four assembled AVX-512 functions are proved directly from their ELF `.text`
bytes and pinned across Lean, `.o`, linked binary, and live mapped memory via
`make hypot-text`:

| Symbol | File | Bytes | Lean Proof | Scope |
|---|---|---:|---|---|
| `as_if_hypotf_lt_block16` | `kernels/x86_64/hypot_lt.S` | 121 | `HypotBlock.block16_correct` | 16-lane FP32 2-FMA comparison block |
| `as_if_hypotf_lt_row` | `kernels/x86_64/hypot_lt.S` | 456 | `HypotLoop.row32_correct` | Full 2×-unrolled AVX-512 loop over arbitrary `n_blocks < 2⁴⁸` + compact ambiguity log |
| `as_if_hypot_lt_block8` | `kernels/x86_64/hypot_lt.S` | 126 | `HypotBlock.block8_correct` | 8-lane FP64 2-FMA comparison block |
| `as_if_hypotf_cr_block8` | `kernels/x86_64/hypot_cr.S` | 154 | `HypotCRBlock.cr_block8_correct` | 8-lane widened binary64 correctly-rounded `hypotf` block (zero double rounding) |

See [docs/hypot.md](hypot.md).
