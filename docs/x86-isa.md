# Unified x86-64 Numerical ISA Model in Lean

`AsIf/X86/ISA/` provides a reusable, single-state formal model of the x86-64
numerical instruction set in Lean 4, designed to verify real assembled ELF
machine code across scalar, AVX2, and AVX-512 numerical kernels without
writing bespoke mini-decoders per kernel.

## Architecture

| Module | Contents |
|---|---|
| [State.lean](../AsIf/X86/ISA/State.lean) | 16 GPRs, 32 512-bit ZMMs (`ZVal` with `toQWord`/`ofQWord` roundtrip theorems), 8 64-bit opmasks (`k0..k7`), `RFLAGS` (`CF, ZF, SF, OF, PF`), `MXCSR`, byte-addressed memory (`readLE`/`writeLE`, `readD`/`writeD`, `readQ`/`writeQ`, `writeU16` + disjointness/frame lemmas), `Permissions`, `VZEROUPPER`. |
| [FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) | Exact IEEE-754 binary32 & binary64 arithmetic (`add`, `sub`, `mul`, `div`, `sqrt`, `fmadd`, `fmsub`, `fnmadd`, `fnmsub`, `min`, `max`, and all 32 `VCMP` predicates) grounded in `AsIf.Float` with x86-64 NaN propagation and indefinite rules. |
| [Syntax.lean](../AsIf/X86/ISA/Syntax.lean) | Unified AST covering Legacy/REX GPR & control-flow ops, VEX/EVEX AVX-512 FP32/FP64/INT32/INT64 arithmetic, broadcasts, merging/zeroing writemasks, and opmask ALU/transfers. |
| [Decode.lean](../AsIf/X86/ISA/Decode.lean) | Byte-level decoder for Legacy, REX (including `movabsq`), 2-byte VEX (`0xC5`), 3-byte VEX (`0xC4`), and 4-byte EVEX (`0x62` with `R/X/B/R'/V'`, `aaa`, `z`, `b` broadcast, compressed `disp8*N`, ModR/M + SIB). |
| [Semantics.lean](../AsIf/X86/ISA/Semantics.lean) | Address evaluation, lane-masked vector evaluation, deterministic `step` / `eval`, permission safety (`Safe`), `Run` / `Run.unique`, and bit-level opmask helpers (`buildMask16_bit`, `buildMask8_bit`). |

## Zen 5 Hardware Differential Validation

`make x86-isa` builds [tests/isa/x86_isa.S](../tests/isa/x86_isa.S) and
[tests/isa/x86_isa.c](../tests/isa/x86_isa.c), executes **140 assembled AVX-512
micro-kernels** on physical Zen 5 hardware, and pipes the actual mapped code
bytes and register outputs into [tests/isa/X86ISA.lean](../tests/isa/X86ISA.lean),
which decodes every kernel with `AsIf.X86.ISA.decodeAt` and checks every output
byte against `AsIf.X86.ISA.step`.

Coverage across the 140 kernels (**5,364 output bytes, 140/140 bit-exact**):
- FP32 & FP64 arithmetic (`vadd`, `vsub`, `vmul`, `vdiv`, `vsqrt`), all 4 FMA
  forms (`213`/`231` `fmadd`, `fmsub`, `fnmadd`, `fnmsub`), `vmin`/`vmax`.
- 28 `vcmpps`/`vcmppd` predicates, merging & zeroing writemasks, scalar/GPR
  broadcasts, INT32/INT64 SIMD (`vpadd`, `vpsub`, `vpand`, `vpor`, `vpxor`,
  `vpsll`, `vpsrl`), and opmask ALU (`kand`, `kor`, `kxor`, `kandn`, `knot`,
  `kmov`).
- Adversarial lanes: `±0`, smallest/largest subnormals, `±Inf`, `qNaN`, `sNaN`,
  signed NaN payloads, and exact Pythagorean halfway ties.

### Bug Caught by Hardware Validation

Initial hardware testing immediately flagged a mismatch in `vsubps` on lane 12
(`-Inf - +qNaN(0x7fc00009)`): Zen 5 hardware returned `0x7fc00009` while the
initial Lean model returned `0xffc00009` because `fsub` had delegated to
`fadd a (fneg b)`, flipping the NaN operand's sign bit. Fixing `fsub` and `fma`
in [FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) to run `nan2`/`nan3` on the
un-negated inputs brought all 140 kernels to 100% bit-exact agreement.

## First End-to-End Machine-Code Proof Built on `AsIf.X86.ISA`

[AsIf/X86/HypotBlock.lean](../AsIf/X86/HypotBlock.lean) verifies two assembled
AVX-512 functions (`as_if_hypotf_lt_block16`, 121 bytes; `as_if_hypot_lt_block8`,
126 bytes) directly from their ELF `.text` bytes through `decodeAt`, `Safe`,
`Run`, and `Core.Returns`. See [docs/hypot.md](hypot.md).
