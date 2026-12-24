"""Plant known defects and require the named check to fail.

Run from the repository root in the pinned shell after the listed targets
pass on the unmodified tree. Each defect gets a private copy of the tracked
files plus build products. The original checkout is never edited. Before
planting anything, every distinct target must succeed in such a copy. A defect
that the C compiler rejects never reached the check, so it does not count.

python3 -B tests/mutations.py [--list] [NAME ...]
"""

import argparse
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

# A static assertion is a check. Any other complaint of the compiler is not. Lean reports
# a false statement in the same format, and that is a check too, but bad syntax is not.
REJECTED = re.compile(
    r"^(?!\S+\.lean:)\S+:\d+:\d+: (?:fatal )?error: (?!static assertion)"
    r"|^(?:error: )?\S+\.lean:\d+:\d+: (?:error(?:\([^)]*\))?: )?"
    r"(?:unexpected|expected|[Uu]nknown|[Ii]nvalid)",
    re.MULTILINE,
)


class Defect(NamedTuple):
    name: str
    target: str
    path: str
    old: str
    new: str


DEFECTS = [
    Defect(
        "claim-scope",
        "claim-review",
        "docs/claim-coverage.md",
        "118 | Model | Sample",
        "118 | Bytes | Sample",
    ),
    # Assembly, its proved bytes and its execution
    Defect("bf16-tie", "x86-text", "kernels/x86_64/bf16.S", "$0x7fff,", "$0x8000,"),
    Defect("bf16-tie-run", "cpu", "kernels/x86_64/bf16.S", "$0x7fff,", "$0x8000,"),
    Defect(
        "row-nan-run", "packed", "kernels/x86_64/row.S", "$0x7f800000,", "$0x7f800001,"
    ),
    Defect(
        "row-nan", "row-text", "kernels/x86_64/row.S", "$0x7f800000,", "$0x7f800001,"
    ),
    # Compiler passes
    Defect(
        "root-cut", "root-proof", "llvm/AsIf.cpp", "Prev.next(/*nextDown=*/true);", ""
    ),
    Defect(
        "divide-cut", "divide-proof", "llvm/Divide.h", "C.next(/*nextDown=*/true);", ""
    ),
    Defect("bfone-far", "bfone-proof", "llvm/BFOne.h", "0x08000000", "0x07800000"),
    Defect(
        "byte-table",
        "byte-lookup-llvm",
        "llvm/ByteLookup.cpp",
        "J & 128 ? 0 :",
        "J & 64 ? 0 :",
    ),
    Defect(
        "mean-no-radius",
        "ordered-llvm",
        "llvm/OrderedMean.cpp",
        "Radius = B.CreateSub(N, B.getInt64(1))",
        "Radius = B.getInt64(0)",
    ),
    Defect(
        "mean-half-radius",
        "ordered-llvm",
        "llvm/OrderedMean.cpp",
        "Radius = B.CreateSub(N, B.getInt64(1))",
        "Radius = B.CreateLShr(N, 1)",
    ),
    Defect(
        "reduce-late",
        "exact-reduce",
        "llvm/ExactReduce.cpp",
        "Sum, B.getInt64(uint64_t(1) << digits",
        "Sum, B.getInt64(uint64_t(2) << digits",
    ),
    Defect(
        "reduce-early",
        "exact-reduce",
        "llvm/ExactReduce.cpp",
        "B.CreateAdd(S, B.getInt64(Limit))",
        "B.CreateAdd(S, B.getInt64(0))",
    ),
    Defect(
        "reduce-start",
        "exact-reduce",
        "llvm/ExactReduce.cpp",
        "B.CreateAnd(Enter, B.CreateAnd(Same, Small))",
        "B.CreateAnd(Enter, B.CreateOr(Same, Small))",
    ),
    Defect(
        "reduce-format",
        "exact-reduce",
        "llvm/ExactReduce.cpp",
        "if (mag(E.Lo, E.Hi) > power(digits(T)))",
        "if (mag(E.Lo, E.Hi) > power(digits(T) + 1))",
    ),
    Defect(
        "reduce-lanes",
        "exact-reduce",
        "llvm/ExactReduce.cpp",
        "bool Narrow = Wide(P.Chunk) * R.Reach < power(31);",
        "bool Narrow = Wide(P.Chunk) * R.Reach < power(63);",
    ),
    Defect(
        "reduce-wrap",
        "exact-reduce",
        "llvm/ExactReduce.cpp",
        "Chunk = floorPower((power(63) - 1 - power(Digits)) / R.Reach, Z.PostChunk);",
        "Chunk = Z.PostChunk;",
    ),
    Defect(
        "linrec-order",
        "lin-rec",
        "llvm/LinRec.cpp",
        "StoreFirst ? B.CreateAdd(D, B.getInt64(Size)) : D;",
        "D;",
    ),
    Defect(
        "linrec-wrap",
        "lin-rec",
        "llvm/LinRec.cpp",
        "B.CreateAnd(Behind, B.CreateICmpUGE(D, S))",
        "B.CreateAnd(Behind, Behind)",
    ),
    Defect(
        "linrec-weight",
        "lin-rec",
        "llvm/LinRec.cpp",
        "Weights[R][T * U + J] = G[R][J];",
        "Weights[R][(VF - 1 - T) * U + J] = G[R][J];",
    ),
    Defect(
        "linrec-late",
        "lin-rec",
        "llvm/LinRec.cpp",
        "Out = V.CreateShuffleVector(Old, Out, Mask);",
        "Out = V.CreateShuffleVector(Out, Out, Mask);",
    ),
    Defect(
        "linrec-poison",
        "lin-rec",
        "llvm/LinRec.cpp",
        "E = V.CreateFreeze(E);",
        "E = Wide;",
    ),
    Defect(
        "linrec-forget",
        "lin-rec",
        "llvm/LinRec.cpp",
        "P.A[0][0].isZero() || ",
        "",
    ),
    Defect(
        "linrec-resume",
        "lin-rec",
        "llvm/LinRec.cpp",
        "Value *End = Depth ? B.CreateAnd(O.Trip, B.getInt64(-uint64_t(VF))) : Iters;",
        "Value *End = Iters;",
    ),
    Defect(
        "linrec-narrow",
        "lin-rec",
        "llvm/LinRec.cpp",
        "Bound.getActiveBits() <= 32)",
        "Bound.getActiveBits() <= 64)",
    ),
    Defect(
        "rownest-swap",
        "row-nest",
        "llvm/RowNest.cpp",
        "V[K], V[K + Side / 2], Mask",
        "V[K + Side / 2], V[K], Mask",
    ),
    Defect(
        "rownest-overlap",
        "row-nest",
        "llvm/RowNest.cpp",
        "Go = B.CreateAnd(Go, B.CreateOr(B.CreateICmpULE(W.second, D.first),",
        "Go = B.CreateAnd(Go, B.CreateOr(B.getTrue(),",
    ),
    Defect(
        "rownest-one-row",
        "row-nest",
        "llvm/RowNest.cpp",
        "if (Step->isZero())",
        "if (Step->isZero() || Count == RowsM1)",
    ),
    Defect(
        "rownest-square",
        "row-nest",
        "llvm/RowNest.cpp",
        "if (Step->isZero())",
        "if (Step->isZero() || (Count == ColumnsM1 && A.At.Inner->isZero()))",
    ),
    Defect(
        "rownest-element",
        "row-nest",
        "llvm/RowNest.cpp",
        "*Up = B.getInt64(A.Size)",
        "*Up = Zero",
    ),
    Defect(
        "rownest-index",
        "row-nest",
        "llvm/RowNest.cpp",
        "Go = B.CreateAnd(Go, stays(B, T));",
        "stays(B, T);",
    ),
    Defect(
        "rownest-last-tile",
        "row-nest",
        "llvm/RowNest.cpp",
        "Base = H.CreateBinaryIntrinsic(Intrinsic::umin, Row, H.CreateSub(Rows, H.getInt64(R)));",
        "Base = Row;",
    ),
    Defect(
        "rownest-lane",
        "row-nest",
        "llvm/RowNest.cpp",
        "Value *Lane = B.CreateSub(Each, Base);",
        "Value *Lane = B.CreateAnd(Each, 3);",
    ),
    Defect(
        "rownest-rest",
        "row-nest",
        "llvm/RowNest.cpp",
        "L.CreateCondBr(L.CreateICmpEQ(Whole, Columns), Close, Tail);",
        "L.CreateCondBr(L.getTrue(), Close, Tail);",
    ),
    Defect(
        "rownest-falling",
        "row-nest",
        "llvm/RowNest.cpp",
        "std::reverse(V.begin(), V.end());",
        ";",
    ),
    Defect(
        "rownest-guard",
        "row-nest",
        "llvm/RowNest.cpp",
        "Side ? Condition : B.CreateNot(Condition)",
        "Side ? B.CreateNot(Condition) : Condition",
    ),
    Defect(
        "rownest-carry",
        "row-nest",
        "llvm/RowNest.cpp",
        "Carry->addIncoming(Copy->getIncomingValueForBlock(RowLatch), Next);",
        "Carry->addIncoming(Phi.getIncomingValueForBlock(Pre), Next);",
    ),
    Defect(
        "rownest-place",
        "row-nest",
        "llvm/RowNest.cpp",
        "To->Start == A.At.Start && To->Outer == A.At.Outer && Step &&",
        "Step &&",
    ),
    Defect(
        "rownest-far-rows",
        "row-nest",
        "llvm/RowNest.cpp",
        "Step->getAPInt().abs().ult(1ull << 48) &&",
        "",
    ),
    Defect(
        "rownest-pragma",
        "row-nest",
        "llvm/RowNest.cpp",
        "hasVectorizeTransformation(&L) != TM_Unspecified",
        "(hasVectorizeTransformation(&L) & TM_Disable)",
    ),
    Defect(
        "rownest-freeze",
        "row-nest",
        "llvm/RowNest.cpp",
        "if (!isGuaranteedNotToBeUndefOrPoison(V))",
        "if (!V)",
    ),
    Defect(
        "rownest-x32",
        "row-nest",
        "llvm/RowNest.cpp",
        "DL.getPointerSizeInBits(0) != 64 ||\n      DL.getIndexSizeInBits(0) != 64 ||",
        "DL.isBigEndian() ||",
    ),
    Defect(
        "moments-columns",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        " && !sums.squares[2*z + 1]) {",
        ") {",
    ),
    Defect(
        "moments-subnormal",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "                k--;\n",
        "",
    ),
    Defect(
        "moments-hidden",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "            if (k != 0) {\n",
        "            if (1) {\n",
    ),
    Defect(
        "moments-sign",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "&sums->sum[negative][b]",
        "&sums->sum[0][b]",
    ),
    Defect(
        "moments-cross",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "2 * HIGH(p01) + 2 * LOW(p02)",
        "2 * HIGH(p01) + LOW(p02)",
    ),
    Defect(
        "moments-digit",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "(HIGH(m) << s) + HIGH(low)",
        "(HIGH(m) << s)",
    ),
    Defect(
        "moments-top",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "            c[5] += HIGH(p22);\n",
        "",
    ),
    Defect(
        "moments-carry",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "        carry(sums->squares, SQUARE_COLUMNS);\n",
        "",
    ),
    Defect(
        "moments-scale",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "while (z < 33 && ",
        "while (z < 60 && ",
    ),
    Defect(
        "moments-infinite",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "if (k == 0x7ff) {",
        "if (0) {",
    ),
    Defect(
        "moments-int-subclass",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "PyLong_CheckExact(items[i])",
        "PyLong_Check(items[i])",
    ),
    Defect(
        "moments-float-subclass",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "PyFloat_CheckExact(items[i])",
        "PyFloat_Check(items[i])",
    ),
    Defect(
        "moments-type",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "            sums->floats = 1;\n",
        "",
    ),
    Defect(
        "moments-long",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "            if (overflow) {",
        "            if (0) {",
    ),
    Defect(
        "moments-empty",
        "exact-moments",
        "benchmarks/cpython/exact_sums.h",
        "if (!ok || n == 0) {",
        "if (!ok) {",
    ),
    Defect(
        "moments-patch",
        "exact-moments",
        "benchmarks/cpython/statistics.patch",
        "+            c[5] += HIGH(p22);\n",
        "",
    ),
    Defect(
        "frem-limit",
        "frem",
        "llvm/FRem.cpp",
        "? P + 1 : W != T",
        "? P + 2 : W != T",
    ),
    Defect(
        "frem-split",
        "frem",
        "llvm/FRem.cpp",
        "P - Bits(T) : P / 2;",
        "P - Bits(T) : P / 2 + 1;",
    ),
    Defect(
        "frem-short",
        "frem",
        "llvm/FRem.cpp",
        "P - Bits(T) : P / 2;",
        "P - Bits(T) + 1 : P / 2;",
    ),
    Defect(
        "frem-correct",
        "frem",
        "llvm/FRem.cpp",
        "B.CreateSelect(B.CreateFCmpOLT(R, fp(0)), B.CreateFAdd(R, C), R)",
        "B.CreateSelect(B.CreateFCmpOLT(R, fp(-1e300)), B.CreateFAdd(R, C), R)",
    ),
    Defect(
        "frem-infinite",
        "frem",
        "llvm/FRem.cpp",
        "B.CreateFCmpOLT(C, ConstantFP::getInfinity(W))",
        "B.CreateFCmpOLE(C, ConstantFP::getInfinity(W))",
    ),
    Defect(
        "frem-first",
        "frem",
        "llvm/FRem.cpp",
        "*Good = B.CreateAnd(First, Last);",
        "*Good = Last;",
    ),
    Defect(
        "frem-early",
        "frem",
        "llvm/FRem.cpp",
        "B.CreateNot(B.CreateFCmpOLT(A, C))",
        "B.CreateNot(B.CreateFCmpOLE(A, C))",
    ),
    Defect(
        "frem-mask",
        "frem",
        "llvm/FRem.cpp",
        "Y = B.CreateSelect(Mask, Y, ConstantFP::get(T, 1));",
        "(void)Mask;",
    ),
    Defect(
        "frem-alias",
        "frem",
        "llvm/FRem.cpp",
        "(!Call || ownsErrno(L, TLI, AA))",
        "(!Call || ownsErrno(L, TLI, AA) || Work.size() < 99)",
    ),
    Defect(
        "frem-flush",
        "frem",
        "llvm/FRem.cpp",
        "!= DenormalMode::getIEEE()",
        "== DenormalMode::getInvalid()",
    ),
    Defect(
        "frem-freeze",
        "frem",
        "llvm/FRem.cpp",
        "B.CreateFreeze(CI->getArgOperand(1))",
        "CI->getArgOperand(1)",
    ),
    Defect(
        "frem-chain",
        "frem",
        "llvm/FRem.cpp",
        "!feedsItself(&I, L)",
        "(!feedsItself(&I, L) || Work.size() < 99)",
    ),
    # Guards and reduction order in C
    Defect(
        "sum-half-radius",
        "signed-portable",
        "kernels/ordered_sum.h",
        "0x1p-76;",
        "0x1p-77;",
    ),
    Defect(
        "sum-zero",
        "signed-portable",
        "kernels/ordered_sum.h",
        "lo != hi || lo == 0",
        "lo != hi",
    ),
    Defect(
        "dot-tree",
        "nvfp4-vnni",
        "kernels/x86_64/nv_q8.h",
        "a = _mm512_add_ps(sum[0], sum[1]);\n            b = _mm512_add_ps(sum[2], sum[3]);",
        "a = _mm512_add_ps(sum[0], sum[2]);\n            b = _mm512_add_ps(sum[1], sum[3]);",
    ),
    # Numerical data. The vector core shares its hard-input table with the
    # scalar core, so only a comparison with MPFR can catch a wrong entry.
    Defect(
        "hard-word",
        "oracle-scalar-regression",
        "kernels/x86_64/math_core_cr.h",
        "0x3b429d37u, 0x3f804385u",
        "0x3b429d37u, 0x3f804386u",
    ),
    # Wrong on 4 of 2^32 inputs, so the sampled test passes. The record check
    # rejects any change until the exhaustive sweep, which finds them, is rerun.
    Defect(
        "vector-coefficient",
        "oracle-coverage",
        "kernels/x86_64/math_core_avx512.h",
        "0x3d690c3du",
        "0x3d6d0c3du",
    ),
    # Lowering faults found by fuzzing, and a directed rounding step
    Defect(
        "bf16-freeze",
        "llvm-lowering",
        "llvm/AsIf.cpp",
        "X == Head || asif::bf16Freeze(X)",
        "X == Head",
    ),
    Defect(
        "bf16-one-lane",
        "llvm-lowering",
        "llvm/Odd.h",
        " ||\n      oneLaneBF16Freeze(C))",
        ")",
    ),
    Defect(
        "zmm-width",
        "llvm-lowering",
        "llvm/Lowering.h",
        "Attr(F, 512)",
        "Attr(F, 256)",
    ),
    Defect(
        "inverse-rounding",
        "up-inverse-ir",
        "llvm/UpInverse.h",
        "{R, D, R, B.getInt32(10)}",
        "{R, D, R, B.getInt32(8)}",
    ),
    # Math functions on the second reference and on other processors
    Defect(
        "hard-sigmoid",
        "oracle-second",
        "kernels/x86_64/math_core_cr.h",
        "{ 0xbf1964d0u, 0x3eb584b1u }",
        "{ 0xbf1964d0u, 0x3eb584b2u }",
    ),
    Defect(
        "second-accepts",
        "oracle-second",
        "tests/oracle/second.cpp",
        "same[i] = (lo == got[i]) & (hi == got[i]);",
        "same[i] = (lo == hi) | (hi == got[i]);",
    ),
    Defect(
        "neon-coefficient",
        "oracle-coverage",
        "kernels/aarch64/math_core_neon.h",
        "0x3d690c3du",
        "0x3d6d0c3du",
    ),
    Defect(
        "metal-coefficient",
        "oracle-coverage",
        "kernels/metal/asif_math_core_cr.metal",
        "0x3d690c3du",
        "0x3d6d0c3du",
    ),
    # The Lean proofs hold for the C functions only while the two agree
    Defect(
        "cbrt-lean-c",
        "oracle-lean-source",
        "kernels/x86_64/math_core_cr.h",
        "float res   = (y3_hi - X) + y3_lo;",
        "float res   = (y3_hi - X) - y3_lo;",
    ),
    Defect(
        "core-lean-table",
        "oracle-lean-source",
        "AsIf/MathCore/Source.lean",
        "def ASIF_HARD_EXP2 : List (List W) := [[0x33b8aa3b#32, 0x3f800001#32]",
        "def ASIF_HARD_EXP2 : List (List W) := [[0x33b8aa3b#32, 0x3f800000#32]",
    ),
    # A proof about the generated definition must fail when one word of it is wrong.
    Defect(
        "exp2-lean-proof",
        "proof",
        "AsIf/MathCore/Source.lean",
        "def ASIF_HARD_EXP2 : List (List W) := [[0x33b8aa3b#32, 0x3f800001#32]",
        "def ASIF_HARD_EXP2 : List (List W) := [[0x33b8aa3b#32, 0x3f800000#32]",
    ),
    Defect(
        "core-lean-round",
        "oracle-lean-core",
        "AsIf/MathCore/C.lean",
        "if d < 2*r ∨ (2*r = d ∧ q % 2 = 1) then q+1 else q",
        "if d < 2*r then q+1 else q",
    ),
    Defect(
        "core-lean-compare",
        "oracle-lean-core",
        "AsIf/MathCore/C.lean",
        "def flt (a b : W) : Bool := Ordered.ordLt F a.toNat b.toNat",
        "def flt (a b : W) : Bool := Ordered.ordLe F a.toNat b.toNat",
    ),
    # The same for the functions of two arguments and of a binary64 argument
    Defect(
        "cbrt64-lean-c",
        "oracle-lean-source64",
        "kernels/math64/cbrt.h",
        "fma(t, -0x1.9eb31f3076e9ap-1, 0x1.8ab91ba763fe7p+0)",
        "fma(t, -0x1.9eb31f3076e9bp-1, 0x1.8ab91ba763fe7p+0)",
    ),
    Defect(
        "core64-lean-ties",
        "oracle-lean-core64",
        "AsIf/Math64/C.lean",
        "def drint (a : W64) : W64 := dintegral (nearestInt · (2^1074)) a",
        "def drint (a : W64) : W64 := dintegral (fun n => (2*n + 2^1074) / 2^1075) a",
    ),
    Defect(
        "core64-lean-cast",
        "oracle-lean-core64",
        "AsIf/Math64/C.lean",
        "BitVec.ofInt 32 ((Float64.val a).tdiv (2^1074))",
        "BitVec.ofInt 32 (Float64.val a / 2^1074)",
    ),
    # The theorems that C defines each operation hold only for the conditions of the present code.
    Defect(
        "defined64-lean-c",
        "oracle-lean-defined64",
        "kernels/math64/cbrt.h",
        "if (u - 1 >= 0x7fefffffffffffff) return x + x;",
        "if (u > 0x7ff0000000000000) return x + x;",
    ),
    Defect(
        "defined64-lean-range",
        "oracle-lean-defined64",
        "AsIf/Math64/DefinedC.lean",
        "decide (whole a < 2^31)",
        "decide (whole a ≤ 2^31)",
    ),
    # Lean may not run other code for a definition than the one that the theorems are about.
    Defect(
        "other-code-x86",
        "proof-sources",
        "AsIf/X86/Micro.lean",
        "def popcount (e : Exp) : List Micro :=",
        "def other (_ : Exp) : List Micro := []\n"
        "@[implemented_by other]\ndef popcount (e : Exp) : List Micro :=",
    ),
    Defect(
        "other-code-end",
        "proof-sources",
        "AsIf/X86/Micro.lean",
        "\nend AsIf.X86.Micro",
        "\nattribute [implemented_by zx] sx\nend AsIf.X86.Micro",
    ),
    Defect(
        "other-code-aarch64",
        "proof-sources",
        "AsIf/AArch64/Micro.lean",
        "\nend AsIf.AArch64.Micro",
        "\nrun_cmd Lean.setImplementedBy `f `g\nend AsIf.AArch64.Micro",
    ),
    Defect(
        "other-code-lift",
        "proof-sources",
        "AsIf/Machine/Lift.lean",
        "\nend AsIf.Machine.Sym",
        "\nattribute [implemented_by g] f\nend AsIf.Machine.Sym",
    ),
    Defect(
        "other-code-loop",
        "proof-sources",
        "AsIf/Machine/Loop.lean",
        "\nend AsIf.Machine.Sym",
        '\nattribute [extern "g"] f\nend AsIf.Machine.Sym',
    ),
    Defect(
        "other-code-test",
        "proof-sources",
        "tests/isa/X86Micro.lean",
        "\nopen AsIf.Machine AsIf.X86.Micro",
        "\nattribute [implemented_by g] f\nopen AsIf.Machine AsIf.X86.Micro",
    ),
    # No word in this source says it, so only the audit of the compiled modules can see it.
    Defect(
        "other-code-macro",
        "proof",
        "AsIf/X86/Math32/Softsignf.lean",
        "\nend AsIf.X86.Machine32",
        """
def one' : Nat := 1
def two' : Nat := 2
open Lean Elab Command in
elab "swap " f:ident g:ident : command => do
  let attr := mkIdent (.mkSimple ("implemented" ++ "_by"))
  elabCommand (← `(attribute [$attr:ident $g:ident] $f))
swap one' two'

end AsIf.X86.Machine32""",
    ),
    # Inference code that passed its own target when it was wrong
    Defect(
        "page-copy",
        "llm-paged-attn",
        "kernels/x86_64/llm_paged_attn.h",
        "P->V_blocks + (size_t)old_phys * P->block_floats,",
        "P->V_blocks,",
    ),
    Defect(
        "sample-cap",
        "llm-sampling",
        "kernels/x86_64/llm_sampling.h",
        "P.top_k > 256u",
        "P.top_k > 4096u",
    ),
    Defect(
        "sample-top-p",
        "llm-sampling",
        "kernels/x86_64/llm_sampling.h",
        "if (cum >= P.top_p) break;",
        "if (cum > P.top_p) break;",
    ),
    Defect(
        "sample-tie",
        "llm-sampling",
        "kernels/x86_64/llm_sampling.h",
        "a.prob == b.prob && a.idx < b.idx",
        "a.prob == b.prob && a.idx > b.idx",
    ),
    Defect(
        "sample-min-p",
        "llm-sampling",
        "kernels/x86_64/llm_sampling.h",
        "if (topk[i].prob >= min_cut)",
        "if (topk[i].prob > min_cut)",
    ),
    Defect(
        "order-query",
        "reduction-order",
        "tests/inference/qwen/order.c",
        "const Term *x = queries[j ? j-1 : 0];",
        "const Term *x = queries[0];",
    ),
    # Error margins, hidden while the test compared a kernel with its own fallback
    Defect(
        "hypot-margin",
        "hypot",
        "kernels/x86_64/hypot.h",
        "ldexpf(1.0f, 2 * re - 20)",
        "ldexpf(1.0f, 2 * re - 23)",
    ),
    Defect(
        "hypot3-margin",
        "hypot",
        "kernels/x86_64/hypot.h",
        "float eps3 = 4.0f * plan.eps;",
        "float eps3 = 0.125f * plan.eps;",
    ),
    Defect(
        "hypot3-tie",
        "hypot",
        "kernels/x86_64/hypot.h",
        "strict_tie = ((rb & 1u) == 0u);",
        "strict_tie = true;",
    ),
    # The header promises exact scores up to 4096 columns and must refuse more.
    Defect(
        "head-width",
        "head-test",
        "kernels/head.h",
        "HEAD_MAX_COLS = 4096",
        "HEAD_MAX_COLS = 16384",
    ),
    # A NaN score may not pass as sorted.
    Defect(
        "nms-order",
        "nms-guards",
        "experiments/nms/order.h",
        "_CMP_GE_OQ",
        "_CMP_NLT_UQ",
    ),
    # Constants of the staged and lifted roots, and the answer for a zero input
    Defect(
        "staged-bias",
        "staged-root",
        "kernels/x86_64/up_inverse.h",
        "0x1.4p-48f",
        "0x1p-48f",
    ),
    Defect(
        "lift-exponent",
        "lift-root",
        "kernels/x86_64/lift_root.h",
        "75 << 23",
        "74 << 23",
    ),
    Defect(
        "late-zero",
        "up-inverse-native",
        "llvm/UpInverse.h",
        "0x00800611",
        "0x00800511",
    ),
    # The reproducer of an LLVM defect must notice when the defect is gone.
    Defect(
        "freeze-dropped",
        "bf16-freeze",
        "tests/llvm/upstream/bf16_freeze.ll",
        "%y = freeze bfloat %x\n  store bfloat %y",
        "%y = select i1 true, bfloat %x, bfloat %x\n  store bfloat %y",
    ),
    # An archived measurement. An empty pattern flips one bit mid-file.
    Defect(
        "evidence-bit", "evidence-bf16", "benchmarks/evidence/bfone-hot.tar.gz", "", ""
    ),
]


def plant(root, defect):
    path = root / defect.path
    if not defect.old:
        data = bytearray(path.read_bytes())
        data[len(data) // 2] ^= 1
        path.write_bytes(data)
        return
    text = path.read_text()
    if text.count(defect.old) != 1:
        raise ValueError(f"{defect.name}: expected exactly one {defect.old!r}")
    path.write_text(text.replace(defect.old, defect.new))


def copy(parent, name):
    root = Path(parent) / name
    root.mkdir()
    tracked = subprocess.check_output(["git", "ls-files", "-z"], text=True).split("\0")
    # real/.lake holds all of Mathlib, and no target here builds that package.
    real = [f for f in tracked if f.startswith("real/")]
    tops = {f.split("/", 1)[0] for f in tracked if f} - {"real"} | {"build", ".lake"}
    # Preserve timestamps so make rebuilds only what the defect touches.
    run = ["cp", "-a", "--reflink=auto"]
    subprocess.run([*run, *sorted(tops), str(root)], check=True)
    if real:
        subprocess.run([*run, "--parents", *real, str(root)], check=True)
    return root


def make(root, target):
    done = subprocess.run(
        ["make", target],
        cwd=root,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
        check=False,
    )
    if found := REJECTED.search(done.stdout):
        return None, found[0] + done.stdout[found.end() :].split("\n", 1)[0], True
    lines = [x for x in done.stdout.splitlines() if x.strip()]
    last = next((x for x in reversed(lines) if not x.startswith("make")), "")
    return (
        done.returncode,
        last,
        re.search(r"^\d+ errors? generated", done.stdout, re.MULTILINE),
    )


def trial(parent, name, target, defect=None):
    root = copy(parent, name)
    if defect:
        plant(root, defect)
    status, last, broken = make(root, target)
    shutil.rmtree(root)
    # A pass that does not compile was never tested.
    if defect and status is not None and broken and defect.path.startswith("llvm/"):
        status, last = 0, f"does not compile: {last}"
    return status, last[:140]


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("names", nargs="*", metavar="NAME")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("-j", type=int, default=4)
    args = parser.parse_args()
    if unknown := set(args.names) - {d.name for d in DEFECTS}:
        parser.error(f"unknown defects {sorted(unknown)}")
    chosen = [d for d in DEFECTS if not args.names or d.name in args.names]
    if args.list:
        for d in chosen:
            print(f"{d.name}: {d.target} on {d.path}")
        return
    # A fresh clone has neither.
    for folder in ("build", ".local"):
        Path(folder).mkdir(exist_ok=True)
    survived = []
    # Outside build, which is itself copied.
    with (
        tempfile.TemporaryDirectory(dir=".local") as tmp,
        ThreadPoolExecutor(args.j) as pool,
    ):
        targets = sorted({d.target for d in chosen})
        for target, (status, last) in zip(
            targets, pool.map(lambda t: trial(tmp, f"control-{t}", t), targets)
        ):
            if status != 0:
                raise SystemExit(f"{target} fails without a defect: {last}")
        for d, (status, last) in zip(
            chosen, pool.map(lambda d: trial(tmp, d.name, d.target, d), chosen)
        ):
            verdict = {None: "REJECTED", 0: "SURVIVED"}.get(status, "caught  ")
            print(f"{verdict} {d.name:18} {d.target:26} {last}", flush=True)
            if not status:
                survived.append(d.name)
    if survived:
        raise SystemExit(
            f"{len(survived)} defects survived or did not compile: {' '.join(survived)}"
        )
    print(f"All {len(chosen)} planted defects were caught.")


if __name__ == "__main__":
    main()
