"""Plant single-site defects and require the intended failure in each check.

Run in the pinned shell from the repository root. The clean control and each
mutant use the same tracked files in fresh private copies. Native builds start
empty. Proof targets can reuse a private copy of the Lake build cache.

python3 -BO tests/mutations.py --list
python3 -BO tests/mutations.py --self-test
python3 -BO tests/mutations.py [--logs DIR] [NAME ...]
"""

import argparse
import gzip
import json
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import batched
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING or __package__:
    from tests import mutation_diagnostics as diagnostics
else:
    import mutation_diagnostics as diagnostics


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
    *(
        Defect(
            name,
            target,
            "kernels/x86_64/row_masked.S",
            "reread 128, %zmm4, %k2",
            "reread 0, %zmm4, %k2",
        )
        for name, target in (("masked-half", "row-text"), ("masked-half-run", "packed"))
    ),
    Defect(
        "masked-blind",
        "packed",
        "tests/kernels/packed.c",
        "if (k.flush && dst[i] != exact[i]) ++lost;",
        "if (!i && k.fn == as_if_bf16_masked) continue;\n"
        "            if (k.flush && dst[i] != exact[i]) ++lost;",
    ),
    # Distinguish incorrect answers from a count inflated by skipped work.
    Defect(
        "bfone-products",
        "bfone-recount",
        "tests/llvm/bfone_recount.c",
        "if (!n) continue;",
        "if (!n || (p == 1 && e == 0)) continue;",
    ),
    Defect(
        "bfone-addends",
        "bfone-recount",
        "tests/llvm/bfone_recount.c",
        "for (uint32_t c = 0",
        "for (uint32_t c = 1",
    ),
    Defect(
        "bfone-tags",
        "bfone-recount",
        "tests/llvm/bfone_recount.c",
        "(m + 895) / 1152",
        "(m + 1023) / 1280",
    ),
    Defect(
        "frem-half-blind",
        "frem",
        "tests/kernels/frem_half.c",
        "i < WORDS; ++i) {",
        "i < WORDS - 1; ++i) {",
    ),
    Defect(
        "gap-weight",
        "apple-controls",
        "tests/observations/gaps.h",
        "(p.exp >= GapOne - 1)",
        "(p.exp > GapOne - 1)",
    ),
    Defect(
        "metal-layout",
        "evidence-math",
        "tests/observations/apple_bounds.py",
        "i % 2 == j % 2",
        "i % 2 != j % 2",
    ),
    Defect(
        "metal-tie",
        "evidence-math",
        "tests/observations/apple_bounds.py",
        "fp.divide(fp.ONE - 1, t[34])",
        "fp.mul(fp.ONE - 1, t[35])",
    ),
    Defect(
        "lost-fma",
        "observation-oracles",
        "tests/observations/counterexamples.py",
        "show(rn(rn(z), 8), 8)",
        "show(rn(z, 8), 8)",
    ),
    Defect(
        "clamped-weight",
        "observation-oracles",
        "tests/observations/positive.py",
        "mass = state.bit_count() + (state & 1) * extra_zeros",
        "mass = state.bit_count()",
    ),
    Defect(
        "line-right-edge",
        "observation-oracles",
        "tests/observations/line_visibility.py",
        "writers.get(address, j) + 1, j + 1",
        "writers.get(address, j) + 1, j",
    ),
    Defect(
        "line-target",
        "observation-oracles",
        "tests/observations/line_identification.py",
        "image.append(1 - previous)",
        "image.append(1 - image[-1])",
    ),
    Defect(
        "reflect-uniform",
        "observation-oracles",
        "tests/observations/line_storage.py",
        "if all(pair) or not any(pair):",
        "if all(pair) and not any(pair):",
    ),
    Defect(
        "strip-too-wide",
        "observation-oracles",
        "tests/observations/line_storage.py",
        "1 + (d * width - 1) % page",
        "2 + (d * width - 1) % page",
    ),
    Defect(
        "line-optimist",
        "observation-oracles",
        "tests/observations/line_tradeoff.py",
        "worst = max(solve(child, a, b) for child in split)",
        "worst = min(solve(child, a, b) for child in split)",
    ),
    Defect(
        "line-anchor",
        "observation-oracles",
        "tests/observations/line_tradeoff.py",
        "elif not answer & (1 << j):",
        "else:",
    ),
    Defect(
        "line-early",
        "observation-oracles",
        "tests/observations/line_tradeoff.py",
        "0xC808B0C087C0B0C0",
        "0xC808B0C087C0B0C1",
    ),
    Defect(
        "line-continuation",
        "evidence-vision",
        "benchmarks/line_recovery.py",
        "segments.append(0)",
        "segments.append(segments.pop())",
    ),
    Defect(
        "choice-pairs",
        "observation-oracles",
        "tests/observations/sharing.py",
        "all(p[i] == p[j] for p in cuts)",
        "len({(v[i], v[j]) for v in rows}) < len({v[i] for v in rows}) * len({v[j] for v in rows})",
    ),
    Defect(
        "choice-frozen",
        "observation-oracles",
        "tests/observations/sharing.py",
        "threshold_run(t, iter(v)) for v in product(s, repeat=len(inorder(t)))",
        "threshold_run(t, repeat(x)) for x in s",
    ),
    Defect(
        "choice-environments",
        "observation-oracles",
        "tests/observations/sharing.py",
        "for c in subsets(range(len(f))):",
        "for c in (s for s in subsets(range(len(f))) if len(s) in (1,len(f))):",
    ),
    Defect(
        "call-missing-input",
        "observation-oracles",
        "tests/observations/sharing.py",
        "progress = all(at(target, i) for i in bits)",
        "progress = bool(target)",
    ),
    Defect(
        "head-mixing",
        "observation-oracles",
        "tests/inference/head_frontier.py",
        "low[0] * high[1] > high[0] * low[1]",
        "False",
    ),
    Defect(
        "head-bounds",
        "observation-oracles",
        "tests/inference/head_query_records.py",
        "elif not p and asked > 1:",
        "elif not p and asked > 0:",
    ),
    Defect(
        "head-resume",
        "observation-oracles",
        "tests/inference/head_resume.py",
        "j for j in needed if j not in prefix",
        "j for j in needed",
    ),
    Defect(
        "head-rotation",
        "observation-oracles",
        "tests/inference/head_weighted.py",
        "zip(rivals, orders, strict=True)",
        "zip(rivals[::-1], orders, strict=True)",
    ),
    Defect(
        "head-dual",
        "observation-oracles",
        "tests/inference/head_weighted.py",
        "mass[0] = scale",
        "mass[0] = scale - 1",
    ),
    Defect(
        "head-price-leak",
        "observation-oracles",
        "tests/inference/head_robust.py",
        "totals[i] += mass * loss",
        "totals[i] += mass * min(row.trees)",
    ),
    Defect(
        "head-forget-price",
        "observation-oracles",
        "tests/inference/head_feedback.py",
        "prices is not None and prices[i] > 1",
        "False",
    ),
    Defect(
        "head-menu-rounding",
        "observation-oracles",
        "tests/inference/head_menu.py",
        "weights.append(min(right, total - paid))",
        "weights.append(min(right + 1, total - paid))",
    ),
    Defect(
        "head-dependent",
        "observation-oracles",
        "tests/inference/head_star.py",
        "s = r * c",
        "s = q * c",
    ),
    Defect(
        "sweep-repeat",
        "oracle-thread-errors",
        "tests/llvm/sweep_domain.h",
        "if (bits != *next)",
        "if (bits > *next)",
    ),
    Defect(
        "softmax-rank",
        "softmax-sweep",
        "tests/observations/softmax.c",
        "0x80000000u + i - 1 : 0",
        "0x80000000u + i - (i == 1 ? 2 : 1) : 0",
    ),
    Defect(
        "softmax-upper",
        "softmax-check",
        "tests/observations/softmax.c",
        "G0 = 0x1p-25f",
        "G0 = 0x1.000002p-25f",
    ),
    Defect(
        "softmax-lower",
        "softmax-check",
        "tests/observations/softmax.c",
        "G0 = 0x1p-25f",
        "G0 = 0x1.fffffep-26f",
    ),
    Defect(
        "softmax-first",
        "softmax-check",
        "tests/observations/softmax.c",
        "x[i] > x[k]",
        "x[i] >= x[k]",
    ),
    Defect(
        "softmax-reciprocal",
        "softmax-check",
        "tests/observations/softmax.c",
        "0x1.fffffep-1f / d",
        "0x1.fffffep-1f * (1.0f / d)",
    ),
    Defect(
        "softmax-reverse",
        "softmax-check",
        "tests/observations/softmax.c",
        "weight(x[i] - m)",
        "weight(x[n - 1 - i] - m)",
    ),
    Defect(
        "softmax-sixth",
        "softmax-check",
        "tests/observations/softmax.c",
        "0x34d00002",
        "0x34d00003",
    ),
    Defect(
        "softmax-readout",
        "softmax-check",
        "tests/observations/softmax.c",
        "q[i] = w[i] * reciprocal;",
        "q[i] = asif_mc_u2f(asif_mc_f2u(w[i] * reciprocal) ^ (n == 49152 && i == 0));",
    ),
    Defect(
        "softmax-readout-exp",
        "softmax-check",
        "tests/observations/softmax.c",
        "Row r = check_row(x, N, work);",
        "Row r = check_row(x, N, work); work[0] = asif_mc_u2f(asif_mc_f2u(work[0]) ^ 1);",
    ),
    Defect(
        "softmax-readout-sum",
        "softmax-check",
        "tests/observations/softmax.c",
        "asif_mc_f2u(r.d)};",
        "asif_mc_f2u(r.d) ^ 1};",
    ),
    Defect(
        "softmax-calibration",
        "softmax-check",
        "tests/observations/softmax.c",
        "q[i] = w[i] * reciprocal;",
        "q[i] = asif_mc_u2f(asif_mc_f2u(w[i] * reciprocal) ^ "
        "(n == 49152 && x[k] < 1 && i == 0));",
    ),
    Defect(
        "softmax-gap",
        "observation-oracles",
        "tests/observations/softmax.py",
        "    0x34600001,",
        "    0x34600000,",
    ),
    Defect(
        "softmax-endpoint",
        "observation-oracles",
        "tests/observations/softmax_guard.py",
        "== (-bound < p <= bound),",
        "== (-bound <= p <= bound),",
    ),
    Defect(
        "softmax-stock",
        "observation-oracles",
        "tests/inference/softmax_records.py",
        "observed.leaders == STOCK[tag]",
        "observed.leaders[0] == STOCK[tag][0]",
    ),
    # Compiler passes
    Defect(
        "root-cut", "root-proof", "llvm/AsIf.cpp", "Prev.next(/*nextDown=*/true);", ""
    ),
    Defect(
        "divide-cut",
        "divide-proof",
        "llvm/Divide.h",
        "C.next(/*nextDown=*/true);",
        "(void)C;",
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
        # Give subnormals a hidden bit, preserving all exponent bounds.
        "            m |= (uint64_t)1 << 52;\n            if (k != 0) {\n",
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
    # The vector and scalar cores share their hard-input table. Compare
    # the scalar result with a fixed expected word in the attention case.
    Defect(
        "hard-word",
        "oracle-scalar-regression",
        "kernels/x86_64/math_core_cr.h",
        "0x3b429d37u, 0x3f804385u",
        "0x3b429d37u, 0x3f804386u",
    ),
    # The fixed sample misses all four inputs. The first check detects a
    # stale archive. The second must actually produce the four wrong words.
    Defect(
        "vector-coefficient",
        "oracle-coverage",
        "kernels/x86_64/math_core_avx512.h",
        "0x3d690c3du",
        "0x3d6d0c3du",
    ),
    Defect(
        "atanh-packets",
        "oracle-vector-regression",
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
    # Independent field decoders, ranks, quantization and optimizer state
    Defect(
        "frontier-mxfp4-scale",
        "llm-frontiers",
        "kernels/x86_64/llm_frontiers.h",
        "asif_u32_to_f32((uint32_t)e << 23)",
        "asif_u32_to_f32((uint32_t)(e + 1u) << 23)",
    ),
    Defect(
        "frontier-fp8-scale",
        "llm-frontiers",
        "kernels/x86_64/llm_frontiers.h",
        "asif_u32_to_f32(0x36800000u)",
        "asif_u32_to_f32(0x37000000u)",
    ),
    Defect(
        "frontier-topk-ties",
        "llm-frontiers",
        "kernels/x86_64/llm_frontiers.h",
        "a.score == b.score && a.idx < b.idx",
        "a.score == b.score && a.idx > b.idx",
    ),
    Defect(
        "frontier-gradient-ties",
        "llm-frontiers",
        "kernels/x86_64/llm_frontiers.h",
        "nearbyint((double)g",
        "round((double)g",
    ),
    Defect(
        "frontier-gradient-control",
        "llm-frontiers",
        "tests/kernels/llm_frontiers.c",
        "r += g[WORKERS - 1 - w];",
        "r += g[w];",
    ),
    Defect(
        "frontier-adam-decay",
        "llm-frontiers",
        "kernels/x86_64/llm_frontiers.h",
        "(*theta) * wd_factor",
        "(*theta) * (wd_factor + 0.001f)",
    ),
    Defect(
        "adamw-fingerprint",
        "adamw-reference",
        "tests/kernels/llm_frontiers.c",
        "0x637d024c332f9f5d",
        "0x637d024c332f9f5c",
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
    Defect(
        "reduction-short-fraction",
        "reduction-windows",
        "tests/oracle/reduction_walk.c",
        "return width == 128 ? replay4(arg, table) : replay5(arg, table);",
        "return width == 128 ? (replay4(arg, table) & ~(Wide)1) : replay5(arg, table);",
    ),
    # The high binade includes its outer sum tie. An odd result, by
    # contrast, must reject equality with its lower rounding boundary.
    Defect(
        "norm-upper-boundary",
        "norm-cells",
        "tests/oracle/norm_cells.cpp",
        "16 * gap > scale",
        "16 * gap >= scale",
    ),
    Defect(
        "algebraic-odd-tie",
        "oracle-midpoints",
        "tests/oracle/second_bounds.h",
        "(lo > 0 || (even && !lo))",
        "(lo >= 0)",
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
        # One bit of the baseline hash in block 0 of the first hot pair.
        # Keep the gzip and tar framing valid so the reader checks the record.
        "evidence-bit",
        "evidence-bf16",
        "benchmarks/evidence/bfone-hot.tar.gz",
        "\r\n0,941346,593708,0188b9e2",
        "\r\n0,941346,593708,1188b9e2",
    ),
]


def mutated(data, defect):
    """Require one identifiable edit, even inside a compressed archive."""
    compressed = defect.path.endswith(".gz")
    if compressed:
        data = gzip.decompress(data)
    before, after = defect.old.encode(), defect.new.encode()
    if not before or before == after or data.count(before) != 1:
        raise ValueError(f"{defect.name}: expected one edit of {defect.old!r}")
    result = data.replace(before, after)
    return gzip.compress(result, mtime=0) if compressed else result


def check_plan():
    for d in DEFECTS:
        if not re.fullmatch(r"[\w-]+", d.name) or d.name.startswith("control-"):
            raise ValueError(f"invalid mutation name {d.name!r}")
        if (
            d.name not in diagnostics.CHECKS
            or diagnostics.CHECKS[d.name].target != d.target
        ):
            raise ValueError(f"{d.name}: no diagnostic for {d.target}")
    if len({d.name for d in DEFECTS}) != len(DEFECTS):
        raise ValueError("duplicate defect name")
    if extra := diagnostics.CHECKS.keys() - {d.name for d in DEFECTS}:
        raise ValueError(f"diagnostics without defects {sorted(extra)}")


# Only these targets depend on 'proof'. Lake rechecks its build traces in
# each private copy. Never seed build/, which contains generated checkers,
# linked code, measurement inputs and potentially stale pass outputs.
PROOFS = {
    "proof",
    "x86-text",
    "row-text",
    "root-proof",
    "bfone-proof",
    "divide-proof",
    "oracle-lean-core",
    "oracle-lean-core64",
    "oracle-lean-defined64",
}
COPY = ["cp", "-a", "--reflink=auto"]


def snapshot(parent, defects):
    source = parent / "source"
    source.mkdir()
    files = subprocess.check_output(["git", "ls-files", "-z"], text=True).split("\0")
    paths = [Path(f) for f in files if f]
    for path in paths:
        if (
            path.parts[0] in {".local", ".lake", "build"}
            or path.is_symlink()
            or not path.is_file()
        ):
            raise ValueError(f"expected a regular tracked source at {path}")
    if missing := {d.path for d in defects} - set(files):
        raise ValueError(f"untracked mutation sites {sorted(missing)}")
    # Copy individual tracked files once. Top-level directory copies would
    # include untracked files, nested build trees and real/.lake.
    for batch in batched(paths, 256):
        subprocess.run([*COPY, "--parents", "--", *batch, source], check=True)
    if any(d.target in PROOFS for d in defects) and Path(".lake/build").is_dir():
        subprocess.run([*COPY, ".lake/build", parent / "lake-build"], check=True)


def trial(parent, logs, target, defect=None, *, skip=False):
    name = defect.name if defect else f"control-{target}"
    status = None
    output = b""
    if skip:
        verdict, reason = "INCONCLUSIVE", f"blocked by control-{target}"
    else:
        try:
            with tempfile.TemporaryDirectory(dir=parent) as tmp:
                root = Path(tmp)
                subprocess.run([*COPY, f"{parent}/source/.", root], check=True)
                (root / "build").mkdir()
                if target in PROOFS and (parent / "lake-build").exists():
                    (root / ".lake").mkdir()
                    subprocess.run(
                        [*COPY, parent / "lake-build", root / ".lake/build"], check=True
                    )
                if defect:
                    path = root / defect.path
                    path.write_bytes(mutated(path.read_bytes(), defect))
                # Keep inherited make flags from skipping or ignoring failed recipes.
                env = os.environ.copy()
                for key in (
                    "MAKEFLAGS",
                    "MFLAGS",
                    "GNUMAKEFLAGS",
                    "MAKELEVEL",
                    "MAKEFILES",
                ):
                    env.pop(key, None)
                env.update(NO_COLOR="1", TERM="dumb", PWD=str(root))
                done = subprocess.run(
                    ["make", "-j1", "--no-print-directory", target],
                    cwd=root,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    check=False,
                )
                status, output = done.returncode, done.stdout
                verdict, reason = diagnostics.classify(
                    target,
                    defect.name if defect else None,
                    status,
                    output.decode(errors="replace"),
                )
        except (OSError, subprocess.CalledProcessError, ValueError) as exc:
            verdict, reason = "INCONCLUSIVE", str(exc)
    if logs:
        (logs / f"{name}.log").write_bytes(output)
    return {
        "name": name,
        "target": target,
        "status": status,
        "verdict": verdict,
        "detail": reason,
    }


def run(chosen, jobs, logs):
    Path(".local").mkdir(exist_ok=True)
    failed = []

    def report(result):
        if logs:
            with (logs / "index.jsonl").open("a") as index:
                print(json.dumps(result), file=index)
        detail = " ".join(result["detail"].split())[:160]
        print(
            f"{result['verdict']:12} {result['name']:26} {result['target']:26} {detail}",
            flush=True,
        )
        if result["verdict"] not in {"PASS", "caught"}:
            failed.append(result["name"])

    with (
        tempfile.TemporaryDirectory(dir=".local") as tmp,
        ThreadPoolExecutor(jobs) as pool,
    ):
        parent = Path(tmp).resolve()
        snapshot(parent, chosen)
        targets = sorted({d.target for d in chosen})
        blocked = set()
        for result in pool.map(lambda t: trial(parent, logs, t), targets):
            report(result)
            if result["verdict"] != "PASS":
                blocked.add(result["target"])
        for result in pool.map(
            lambda d: trial(parent, logs, d.target, d, skip=d.target in blocked), chosen
        ):
            report(result)
    if failed:
        raise SystemExit(f"{len(failed)} unsuccessful trials: {' '.join(failed)}")
    print(f"All {len(chosen)} planted defects were caught.")


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("names", nargs="*", metavar="NAME")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true")
    mode.add_argument(
        "--self-test",
        action="store_true",
        help="test classification and edit sites without building",
    )
    parser.add_argument(
        "--logs",
        type=Path,
        metavar="DIR",
        help="save merged logs and index.jsonl in an empty directory",
    )
    parser.add_argument("-j", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    check_plan()
    if unknown := set(args.names) - {d.name for d in DEFECTS}:
        parser.error(f"unknown defects {sorted(unknown)}")
    chosen = [d for d in DEFECTS if not args.names or d.name in args.names]
    if args.list:
        for d in chosen:
            print(f"{d.name}: {d.target} on {d.path}")
        return
    if args.self_test:
        diagnostics.self_test()
        for d in chosen:
            mutated(Path(d.path).read_bytes(), d)
        print(f"Verified one edit site for each of {len(chosen)} defects in memory.")
        return
    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
        if any(args.logs.iterdir()):
            parser.error(f"log directory is not empty: {args.logs}")
    if args.j > 1 and any(d.target in PROOFS for d in chosen):
        parser.error("use serial execution for targets that build Lean proofs")
    run(chosen, args.j, args.logs)


if __name__ == "__main__":
    main()
