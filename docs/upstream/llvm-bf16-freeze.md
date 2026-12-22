# Draft LLVM issue: `freeze bfloat` changes defined bits

**Not sent.** Filing it needs the maintainer's approval. The text between the rules
is the proposed issue. `make bf16-freeze` runs the
[reproducer](../../tests/llvm/upstream/bf16_freeze.ll) on the pinned LLVM 23.1.5 and
[checks](../../tests/llvm/upstream/bf16_freeze.py) every number below.

Reports found on 2026-12-21, none of them about `freeze`:

* [Issue 254799](https://github.com/llvm/llvm-project/issues/254799) and
  [pull request 221052](https://github.com/llvm/llvm-project/pull/221052), both open,
  concern `fptrunc float to bfloat` through `vcvtneps2bf16`. With that change the
  subnormals below would survive, through a library call. The signaling NaNs and the
  failures to compile would remain.

---

**[SelectionDAG] `freeze bfloat` is legalized through `float` and changes defined bits**

`freeze` must return a defined operand unchanged. When `bfloat` is soft-promoted, it
does not. This copy changes 380 of the 65,536 possible words:

```llvm
define void @copy(ptr %p, ptr %q) {
  %x = load bfloat, ptr %p, align 2
  %y = freeze bfloat %x
  store bfloat %y, ptr %q, align 2
  ret void
}
```

`llc -mtriple=x86_64-linux-gnu -mattr=+avx512bf16,+avx512vl`:

```asm
movzwl  (%rdi), %eax
shll    $16, %eax
vmovd   %eax, %xmm0
vcvtneps2bf16  %xmm0, %xmm0     # flushes subnormals, quiets signaling NaNs
vpextrw $0, %xmm0, (%rsi)
```

All 254 subnormal words become zero and all 126 signaling NaNs become quiet. `-O0`
gives the same result, and `+avxneconvert` the same instruction. Without the
`freeze` the copy is a 16-bit load and store.

The change is visible without looking at NaN bits. Here the result is false for all
127 positive subnormals:

```llvm
define i1 @cmp(ptr %p) {
  %x = load bfloat, ptr %p, align 2
  %y = freeze bfloat %x
  %r = fcmp ogt bfloat %y, 0.0
  ret i1 %r
}
```

An integer `freeze` can also be affected, because the bitcast is moved past it:

```llvm
define i16 @bits(ptr %p) {
  %x = load <1 x bfloat>, ptr %p, align 2
  %i = bitcast <1 x bfloat> %x to <1 x i16>
  %f = freeze <1 x i16> %i
  %r = extractelement <1 x i16> %f, i32 0
  ret i16 %r
}
```

Without AVX512-BF16 or AVX-NE-CONVERT the round trip calls `__truncsfbf2`, which
keeps subnormals but still quiets the 126 signaling NaNs.

On powerpc64le, s390x, mips64, sparcv9 and wasm32 `@copy` does not compile
(`Cannot select: i32 = fp_to_bf16`), while the same copy without `freeze` does.

**Cause.** `DAGTypeLegalizer::SoftPromoteHalfResult` lists `ISD::FREEZE` with the
unary FP operations, so `SoftPromoteHalfRes_UnaryOp` builds
`fp_to_bf16 (freeze (bf16_to_fp x))`. `freeze` is not an FP operation, and the soft
promoted operand is already an `i16` that can be frozen directly, as
`SoftenFloatRes_FREEZE` does:

```cpp
case ISD::FREEZE:
  R = DAG.getFreeze(GetSoftPromotedHalf(N->getOperand(0)));
  break;
```

The same path handles `half`. On riscv64 without Zfh, for example, the copy calls
`__extendhfsf2` and `__truncsfhf2`.

LLVM 23.1.5. The case is unchanged on main at the time of writing.

---

## What is and is not checked

* The counts come from running the compiled functions on all 65,536 words on a
  Ryzen 9 9950X, at `-O0` and `-O2`. This CPU lacks AVX-NE-CONVERT, so that variant
  is checked in the assembly only.
* Three functions without the defect run in the same program and change nothing.
* The suggested patch has not been built or tested. LLVM main was read, not run.
* The riscv64 remark about `half` comes from reading the assembly.

The passes in this repository [decline the affected
inputs](../compiler-audit.md#bf16-loads-that-llvm-flushes).
