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

`make x86-isa` builds [tests/isa/x86_isa.S](../tests/isa/x86_isa.S) and
[tests/isa/x86_isa.c](../tests/isa/x86_isa.c), executes **206 assembled AVX-512
micro-kernels** on physical Zen 5 hardware, and pipes the actual mapped code
bytes and register outputs into [tests/isa/X86ISA.lean](../tests/isa/X86ISA.lean),
which decodes every kernel with `AsIf.X86.ISA.decodeAt` and checks every output
byte against `AsIf.X86.ISA.step`.

Coverage across the 206 kernels (**9,364 output bytes, 206/206 bit-exact**):
- FP32 & FP64 arithmetic (`vadd`, `vsub`, `vmul`, `vdiv`, `vsqrt`), all 4 FMA
  forms (`213`/`231` `fmadd`, `fmsub`, `fnmadd`, `fnmsub`), `vmin`/`vmax`,
  `vcvtps2pd`, `vcvtpd2ps`, and 256-bit `vmovups`.
- EVEX embedded rounding (`{rn-sae}`, `{rd-sae}`, `{ru-sae}`, `{rz-sae}`) across
  FP32 and FP64 `vadd`, `vsub`, `vmul`, `vdiv`, `vsqrt`, `vfmadd213`, and
  narrowing `vcvtpd2ps`.
- IEEE-754 rounding & conversion extensions: `vrndscaleps`/`vrndscalepd` (all 4
  modes), `vcvtps2dq`/`vcvttps2dq`, `vcvtpd2dq`/`vcvttpd2dq`,
  `vcvtdq2ps`/`vcvtdq2pd`, `vgetexpps`/`vgetexppd` (`logB`),
  `vscalefps`/`vscalefpd` (`scaleB`), `vpermps`/`vpermpd`, and `vpmulld`.
- 28 `vcmpps`/`vcmppd` predicates, merging & zeroing writemasks, scalar/GPR
  broadcasts, INT32/INT64 SIMD (`vpadd`, `vpsub`, `vpand`, `vpor`, `vpxor`,
  `vpsll`, `vpsrl`), and opmask ALU (`kand`, `kor`, `kxor`, `kandn`, `knot`,
  `kmov`).
- Adversarial lanes: `±0`, smallest/largest subnormals, `±Inf`, `qNaN`, `sNaN`,
  signed NaN payloads, out-of-range int32 conversions (`0x80000000` sentinel),
  extreme `scaleB` shifts, and exact Pythagorean halfway ties.

### Bug Caught by Hardware Validation

Initial hardware testing immediately flagged a mismatch in `vsubps` on lane 12
(`-Inf - +qNaN(0x7fc00009)`): Zen 5 hardware returned `0x7fc00009` while the
initial Lean model returned `0xffc00009` because `fsub` had delegated to
`fadd a (fneg b)`, flipping the NaN operand's sign bit. Fixing `fsub` and `fma`
in [FloatOps.lean](../AsIf/X86/ISA/FloatOps.lean) to run `nan2`/`nan3` on the
un-negated inputs brought all 144 kernels to 100% bit-exact agreement.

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
