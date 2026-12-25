"""Run one Linux x86-64 CI tier and reject incomplete or downgraded runs."""

import argparse
import hashlib
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

FEATURES = {
    "cx16",
    "lahf_lm",
    "popcnt",
    "pclmulqdq",
    "pni",
    "ssse3",
    "sse4_1",
    "sse4_2",
    "abm",
    "xsave",
    "avx",
    "avx2",
    "fma",
    "f16c",
    "bmi1",
    "bmi2",
    "movbe",
    "avx512f",
    "avx512cd",
    "avx512bw",
    "avx512dq",
    "avx512vl",
    "avx512_bf16",
    "avx512_vnni",
}

PROOFS = {
    r"replayed [1-9][0-9]*/[1-9][0-9]* modules of AsIf \(shard rest, 0 failed\)",
    r"as-if: audited [1-9][0-9]* theorems",
    r"Lean vs ELF objects .+ single-bit control rejected \(no execution\)",
    *(
        f"replaying {module} with --fresh"
        for module in (
            "CheckBFOne",
            "CheckBFPack",
            "CheckBFOneRow",
            "CheckBFPackRow",
        )
    ),
}
REAL = {
    r"as-if: audited [1-9][0-9]* theorems",
    r"as-if-real: audited [1-9][0-9]* theorems",
}
RESIDUAL3 = (
    "Residual3: only the descending tree passes in each of six orders "
    "for both predicates, even with arbitrary sign lookup"
)
Q4_LIMITS = re.escape("Q4 limits matched twelve runtime-quantized rows in scalar code.")
KERNELS = {
    Q4_LIMITS,
    RESIDUAL3,
    "SmolLM2 weight and trace controls passed",
    "Vulkan explog controls passed on llvmpipe",
    # Both pass engagement (below) and execution are required.
    re.escape(
        "LLVM as-if-hypot native differential test PASS (const/runtime r, selected predicates, branch 2-FMA, 3D hypot3, ties, specials)"
    ),
    "cbrt-native: 4903750 comparisons verified with 0 mismatches",
    "explog-native: 30928625 comparisons matched the sampled reference",
    "actgate-native: 49630148 comparisons matched the sampled reference",
    "Vulkan hypot controls passed on llvmpipe",
    "Vulkan autoreg controls passed on llvmpipe",
    "Vulkan model controls passed on llvmpipe",
    r"integer cuts centers=118259 stream=3b6e5d93c03a71f1d3a26d0fac9c3b1c6f8dd7a987c811cfd6e6688655d6f726",
    r"cbrtf_cr nonfinite: 0 / 16777216 mismatches .+ nans=16777214 unchanged_signaling=0 .+",
    "Vulkan cube-root controls passed for coverage, NaN class, signed zero and rounding",
    "CPU: 4294967296 encodings matched the BF16 oracle",
    r"4294967296 patterns, zero byte differences; sum=[0-9]+",
    *(
        f"{family} C fixture checked before default<O3>"
        for family in ("hypot", "cbrt", "explog", "actgate")
    ),
}
# Ubuntu 24.04's system Make 4.3 describes a phony target with no
# prerequisites differently from the pinned Make 4.4.1 in the Nix jobs.
TRACE = re.compile(
    r"^\S+:\d+: (?:update target '([^']+)' due to: .+|target '([^']+)' does not exist)$"
)
OPTIONAL_MODEL = (
    "[4/4] Real 30L SmolLM2 skipped (no ",
    "SmolLM2-135M GGUF not found at ",
)

ORDERED_SQ = (
    "cases=7864 accept=2893 reject=1717 trials=10983 "
    "sha256=cfc16c85a17ef90f307abb4fa760e5e282e3589875a177a332450e52f0f20e11"
)
ORDERED_SUMS = (
    "rows=1542 terms=401328 probes=1701 hits=123,226,271 forced-errors=72,72,74"
)
SIGNED_SPLIT = (
    f"fma=0 {ORDERED_SUMS} sha256="
    "bd77ed48d6706324904a2f39980d80f13d05e3cbaea349df6dde6351fb769737"
)
SIGNED_FUSED = (
    f"fma=3 {ORDERED_SUMS} sha256="
    "708ed97c70db729521387b1f58dee3bba77464d9ece7d6149c66d7617f998cef"
)
SQUARE_MEAN = (
    "rows=1582 lanes=330270 guards=531 hits=1343 fallback=170 unguarded-errors=26 "
    "sha256=5097c993aba0239c35510cadf88c0dac03ddbc67adfa03c94a5004d410444abf"
)

OBSERVED_SCALE = (
    "probes=3795 cases=1591 merged=49 rejected=467 "
    "sha256=e2ecf8cb2d9d742118fa79990af80d43bc79784e3272429f9aa8f0c9cb640088"
)

# Bind common output lines to their own target. A successful vector
# comparison must never substitute for a missing scalar comparison.
BY_TARGET: dict[str, tuple[str, ...]] = {
    "scale-sources": (
        "CUDA science source rebuilt from three headers and rejected byte and dependency drift",
    ),
    "scale-portable": (f"Observed RMS portable {OBSERVED_SCALE}",),
    "scale-avx2": (f"Observed RMS avx2 {OBSERVED_SCALE}",),
    "scale-avx512": (f"Observed RMS avx512 {OBSERVED_SCALE}",),
    "ordered-llvm": (
        (
            "Ordered LLVM x86-64 declined=102 empty=1 fast=1151 slow=68 replay=492 forced-errors=32 "
            "sha256=57590dd2977258a256d1f7cb4eeac83111998ecdb5c49bb08dd6eda944ec6a68"
        ),
    ),
    "signed-llvm": (
        (
            "Signed LLVM x86-64 declined=128 paths=[[1, 31, 123, 191], [2, 62, 226, 306], "
            "[2, 62, 271, 265]] forced=[72, 72, 74] contraction=4 rows64=45 "
            "sha256=7d9b813f9c3ee15848338ccce3113f122512570c181f04b1566d62bacb140f6e"
        ),
        "Ordered headers verified SSE2 and rejected x87 with Clang and GCC",
        "Ordered targets checked both plugin orders and declined x87",
    ),
    "signed-portable": (
        f"Ordered sums portable {SIGNED_SPLIT}",
        "Ordered sums rejected trace, forced result, decision, NaN and framing mutations",
    ),
    "signed-avx2": (f"Ordered sums avx2 {SIGNED_FUSED}",),
    "signed-avx512": (f"Ordered sums avx512 {SIGNED_FUSED}",),
    "mean-portable": (
        f"Ordered mean portable {SQUARE_MEAN}",
        "Ordered mean rejected endpoint, tree, NaN, output and length mutations",
    ),
    "mean-avx2": (f"Ordered mean avx2 {SQUARE_MEAN}",),
    "mean-avx512": (f"Ordered mean avx512 {SQUARE_MEAN}",),
    "reciprocal-cycle": (
        "Reciprocal cycles checked half, float and double chains and rejected a changed cutoff",
    ),
    "sq-portable": (
        f"Ordered squares portable {ORDERED_SQ}",
        "Ordered squares blocked the empty-row overread at the guard page",
        "Ordered squares rejected split wrap odd ties boundary bypass",
    ),
    "sq-avx2": (f"Ordered squares avx2 {ORDERED_SQ}",),
    "sq-avx512": (f"Ordered squares avx512 {ORDERED_SQ}",),
    "oracle-thread-errors": (
        "Thread completion, reuse, cross-wiring, early return and cancellation checked",
        "Scalar driver rejected launch and join errors before totals",
        "LLVM reciprocal root driver rejected simulated success with zero workers",
    ),
    "pin-decoded": (
        "PinMerge Lean, row and flag probe slices matched, mutation rejected for both programs",
    ),
    "pin-status": (
        "PinMerge MXCSR blocked 1.0 with invalid vs 1.0 without",
        "PinMerge slice cases=3112960 clean-status differences=16352 all signaling",
    ),
    "nv-byte-objects": (
        "NV Q8 byte and prefetch objects, both layouts and displacement faults checked",
    ),
    "byte-lookup-llvm": (
        "ByteLookup 434 of 864 programs, 105 guards, three widths, Clang disassembly",
    ),
    "pin-mir": (
        "PinMerge preserved the Clang status observer on a finite seed",
        "PinMerge rejected shared constant drift with unchanged instructions",
        "PinMerge MIR controls and two VEX source edits verified without SIMD execution",
    ),
    "grid-scale": (
        "grid-scale restored=1679735 lost=1877515",
        "grid-scale flags=0000 last=115",
    ),
    "grid-scale-mx": (
        "grid-scale restored=1679735 lost=1877515",
        "grid-scale flags=0000 last=115",
        "grid-scale flags=0040 last=92",
        "grid-scale flags=8000 last=92",
        "grid-scale flags=8040 last=92",
    ),
    "nvfp4-scope": (
        "NV Q8 MXCSR scopes checked with missing-call controls (Clang and GCC, no execution)",
    ),
    "nvfp4-portable": (
        "NV Q8 positions portable 576 a42acaaf9e35d3c5dc53bf727703bd1ebc499a3e9cfe407a6784a3621d1a80fd",
        "NV Q8 split controls 1744 872 29 c72f3ffeeec456c5ca365ea463ba7d7608518f6c24ab269b3d136bac2f5c4f83",
        "NV Q8 peak 41585 38fb180ae8fec44c402cdc365e90db5bcba6aa886b3d6d57696bd0e91c45602f",
        "NV Q8 fusion 1744 0 bb0c5e936fe06260f050fc90a557ccb83dfc622e83a45461ce13429875c90c30",
        "NVFP4 88 cases, 1711872 lanes, sha256 49d5adde5b2c8accce2dcf1349f03bb5d08a180db1bc923676ca6192ec4ffecd",
        "NVFP4 portable cases=88 rows=1664 narrow=34 selection=e36a3feed43d4b1951debc3e00d319ca9a8b6767754b2d18e9e92e65fcea4a40",
        "NV Q8 portable exact trees and 4031488 scale pairs 529e78644a7741b58f60c50d67cc4a8295e0a8ab55e8b28a4dc6583b73c6d08f",
    ),
    "nvfp4-vnni": (
        "NV Q8 positions vnni 576 a42acaaf9e35d3c5dc53bf727703bd1ebc499a3e9cfe407a6784a3621d1a80fd",
        "NVFP4 vnni cases=88 rows=1664 narrow=34 selection=e36a3feed43d4b1951debc3e00d319ca9a8b6767754b2d18e9e92e65fcea4a40",
        "NV Q8 vnni exact trees and 4031488 scale pairs 529e78644a7741b58f60c50d67cc4a8295e0a8ab55e8b28a4dc6583b73c6d08f",
    ),
    "inkling-portable": (
        "Inkling finite half steps and nonmonotone boundary controls passed",
        "Inkling state schema, transplant masks and malformed input controls passed",
        "Inkling CPU projection replay rejected changed codes and split arithmetic",
        "Inkling observer, consumed routes, bit differences and walk controls passed",
        "Inkling synthetic weight controls rejected corrupt headers, layouts, scales and slices",
        "Inkling expert controls checked inputs, routes, pair reduction and final scale",
        "Inkling measurement controls checked logit bits, consumed IDs, bracket and capture pins",
        "Inkling carry controls split K, V, recurrent and retained edits across a stride change",
        "Inkling recorder paired each expert observer with its own intervention and CPU donor",
        "Inkling RMSNorm controls checked rounding gaps, aliases, frame coverage and shared rows",
        "Inkling synthetic RMSNorm record matched two orders and three integer and MPFR references",
    ),
    "page-order": (
        "paged basis pages=1..65 cases=8320 words=1064960 errors=0",
        "paged single head pages=1..32 live=1..32 cases=1024 errors=0",
    ),
    "attention-isa": ("Attention headers compiled for AVX-512F without DQ or VNNI",),
    "residual3": (
        "Split norm correction rejected unsorted residual shortcuts and false ties",
    ),
    "hypot-midpoint-scalar": (
        "pairs=92772 record_sha256=67a4b2941fb72a7d8b69f032ef818f1f4897b58e8ce7b6290d8b97b3c751ea22",
        "midpoint checked=92772 wrong=0",
    ),
    "norm3-vectors": ("build/norm3.vectors: OK",),
    "norm3-scalar": ("norm3 simd=0 triples=105402 decisions=25714090 wrong=0",),
    "norm3-avx512": ("norm3 simd=1 triples=105402 decisions=25714090 wrong=0",),
    "rsqrt-split": (
        "midpoint squares=8388608 low=3190221 adjacent signs=16777216 wrong=0",
    ),
    "wide-root-text": (
        "as_if_wide_root8: 41 bytes, SHA-256 12a14d75333e5ba915f5cc850d90195d3b5d891d72d7ad8c5f5dc54b790ae4d6 (Lean, build/wide-root-x86_64.o, 1 linked + mapped)",
        "as_if_wide_parallel8: 47 bytes, SHA-256 ce3ca5e927eccb1aa829e57fd86d337509cd1718d08eead7ad23efb3f53d52f3 (Lean, build/wide-parallel-x86_64.o, 1 linked + mapped)",
        "serial and parallel wide root AVX-512 positive finite=25167855 integer failures=0",
    ),
    "direct8": (
        "direct8 seeds=16777216 bound=6/16384 errors=0",
        "direct8 tail words=11220 guard errors=0",
        "rsqrt direct8 [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    "direct16": (
        "direct16 seeds=16777216 bound=1/16384 errors=0",
        "direct16 tail words=11220 guard errors=0",
        "rsqrt direct16 [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    **{
        name: (
            f"{name} unlifted VRSQRTPS control rejected",
            f"{name} tail words=11220 guard errors=0",
            f"{name} seeds and refinements=16781292 subnormal=4 errors=0",
            f"rsqrt {name} [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
        )
        for name in ("unscaled8", "unscaled16", "converted8", "subtracted8")
    },
    "direct-mpfr": (
        "x=3fed3230 g=3f3c0050 y=3f3c0ec6 z=3f3c0ec8 q=3f3c0ec9",
        "MPFR inputs=16777216 min=5034742*2^-73 x=403a18e3 hard=51 seeds=380427 failures=1",
        "MPFR cubic=463483 witnesses=1/1 shifted=77245 optimal=111503 edge=1/3 late=371 RNmiss=3",
        "MPFR boundary outside +1/1/1 -0/0/0",
        "MPFR endpoints matched, six adjacent cuts failed, linear losses=9 parallel 3/8 losses=3",
    ),
    "direct-correction": (
        "build/direct-correction.log: OK",
        "direct correction inputs=16777216 errors[-2..2]=0,0,0,0,3",
    ),
    "force-sample": (
        "Linear probes rejected 1152 forbidden pairs from 767 inputs and 1143 from 762 normals",
        "Direct force CPU sample complete",
        "build/force-sample.vec: OK",
        "T4 force CPU sample matches all 12 GPU frames",
    ),
    "direct-oracle": (
        "Raw seed and refinement checks crossed 79980 MPFR boundaries",
        "Direct integer CUDA test oracle matched MPFR and rejected adjacent output mutations",
        "Direct census staged=556013448 minimum-gap=5034742 A=24392134 j=9838750",
        "Direct and force transfers rejected stale, ambiguous, corrupted and incomplete artifacts",
    ),
    "direct-seeds": (
        "midpoint cover checked 107 hits in 35854 rows",
        "rejected 107 false empty strips and 6 malformed covers",
        "cubic neighbors=102 coeff=800001..bfffff",
        "shifted radius=2^-14 pairs=77245 coeff=8290d3..92e9a2",
        "shifted radius=max-open pairs=111497 coeff=927a52..92e9a2",
        "directed pairs=380427 wrong=1 b=5043",
        "up pairs=371 coefficient=896c6e..9b5b96",
        "parallel pairs=371 coefficient=d3700c..e7f881",
        "serial pairs=371 coefficient=c00001..e130ed",
        "affine obstruction verified for three pairs and four rounding modes",
    ),
    "rsqrt-cr": (
        "rsqrt avx512 [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    "rsqrt-cr-scalar": (
        "rsqrt scalar [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    "llm-spirv-strict": (
        "Strict SPIR-V verified 9 binaries, 37 fused sites and valid negative controls",
    ),
    "proof-coverage": (
        "proof coverage rejected a missing root, missing imports on disk and an orphan",
    ),
    "portable-objects": (
        "ELF extraction, recipe coverage and negative controls passed",
    ),
    "bfone-cross-replay": (
        "CheckBFOne: audited 5 certificates and 4 helpers",
        "CheckBFOneRow: audited 2 certificates and 0 helpers",
        "CheckBFPack: audited 6 certificates and 4 helpers",
        "CheckBFPackRow: audited 4 certificates and 0 helpers",
    ),
    "bench-test": (
        "python3 -BO benchmarks/unit.py",
        "Benchmark unit coverage complete",
    ),
    "oracle-scalar-regression": (
        "binary32 lanes=1",
        "checked=188 wrong=0 signaling_outputs=0",
        "Historical witnesses=74 panel words=99264 wrong=0 signaling_outputs=0",
        "exp2(+x)=3f804385 score=bcf3a937 exp2(score)=3f7ac6b1 denominator=3ffd6358 P[1,0]=O[1,0]=dV[0,0]=3efd5c74",
    ),
    "oracle-vector-regression": (
        "binary32 lanes=16",
        "checked=188 wrong=0 signaling_outputs=0",
        "Historical witnesses=74 panel words=99264 wrong=0 signaling_outputs=0",
    ),
    "oracle-coverage": (
        "raw comparisons=429496729600 ledger=f7170071aa25e668450da5e38a3c971e4ae2f2e4cd49a3aa1612867e407f47ae",
        "Matched reviewed source chain",
        "sweep unit coverage complete",
        "individually complete ledgers for 100 of 100 functions, index=1d0b4b6cd6f4dffd38a5c165456aebce47a01fefcdaf0ed45450ecf9daa392ef",
        "AVX-512 sweep covers 100 functions at the current sources",
    ),
    "one-plus": (
        "dropping the mass and step limits gave false accepts 516 405",
        "OnePlus boundaries checked 196810 records sha256=2268420a8f28a9f292f09be4a2796d1d1c157aec2e8d8354c1c6ae933bead3af",
    ),
    "expf-ledger": (
        "Exponential ledger 4294967296 words x 2 layouts x 2 compilers sha256=b3a48354b20ad2ac0599fd518b9994c83ff863814fa4e4cce020dcd585fd9c35",
        "Rejected changed dispatch, mask, interval, method, rounded and host results",
    ),
    "expf-panel": (
        "Exponential x86 panel 9744 inputs sha256=4692a64b882f245f0e01793d15f728fb1c2569019404d81fab319f23b8485f6d",
        "Exponential panel rejected split residual, coefficient change and signaling NaN",
    ),
    "expf-design": (
        "Exponential degree certificates 10 8 7 6 6 5 data=022ad83f58c8c2d150f148ff9b8672f40179134d6007b95faf872ca195c6c029",
        "MPFR confirmed 90 distinct exponential witnesses and all scales",
        "Rejected changed target, sign, weight, scale and incomplete exponential systems",
    ),
    "loss-orders": (
        "Loss controls matched MPFR real intervals and both rounded operation orders",
    ),
    "oracle-compare-control": (
        "Raw comparator rejected signed zero, ULP, NaN, last word and environment changes",
    ),
    "oracle-trace": (
        "Oracle trace checked 2402 integer powers by exact division",
        "Oracle trace resolved five binary64 midpoints and five activation controls",
        "Oracle trace preserved five FP32 verdicts across unresolved binary64 ties",
    ),
    "smol-law": ("joint unit coverage complete",),
}


# The three result lines an exhaustive sweep can print for zero mismatches.
SWEEP = re.compile(
    r"\S.*: 0 / [0-9,]+ diffs \(.+\)(?: ->)? PASS"
    r"|\S+ exhaustive 2\^32 x [0-9]+ kernels \(.+\): errs=0 \(.+\)"
    r"|as-if-rsqrt LLVM 23 native check: .+ = 0/[0-9]+ diffs \| f64 edges = 0/14 diffs"
)


def shard(names, choice):
    """Select every Nth sweep. The shards partition the whole inventory."""
    match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", choice)
    if not match or int(match[1]) > int(match[2]) or int(match[2]) > len(names):
        raise ValueError(f"bad sweep shard {choice}")
    return sorted(names)[int(match[1]) - 1 :: int(match[2])]


def missing_features(source: str) -> list[str]:
    cores = []
    for block in re.split(r"\n\s*\n", source.strip()):
        fields = [line.partition(":") for line in block.splitlines()]
        flags = [
            value.split()
            for key, colon, value in fields
            if colon and key.strip() == "flags"
        ]
        if (
            len(flags) != 1
            or sum(key.strip() == "processor" for key, _, _ in fields) != 1
        ):
            return ["incomplete CPU inventory"]
        cores.append(set(flags[0]))
    return sorted(FEATURES - set.intersection(*cores))


def summary(message):
    print(message, flush=True)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as f:
            print(message, file=f)
            print(file=f)


# The roots have independent coverage. A phony target can be
# recipe-free and still require checks such as the two oracle drivers.
ROOTS = (
    "check",
    "portable-kernels",
    "portable-proof",
    "replay",
    "evidence",
    "llvm-sweeps",
)
PINS = Path(__file__).with_name("ci-targets.txt")


def inspect_plan(source):
    """Return per-tier execution sets and the raw recipe/dependency inventory.

    Make's database contains unrelated environment values. Keep only
    phony targets reachable from this study and never save the database.
    """
    before, sep, section = source.partition("\n# Files\n")
    if (
        not sep
        or ".SHELLFLAGS := -eu -o pipefail -c" not in before.splitlines()
        or "SHELL := bash" not in before.splitlines()
    ):
        raise ValueError("expected the pinned shell and Make database format")
    if re.search(r"^\.IGNORE\s*:", section, re.MULTILINE):
        raise ValueError("make may ignore errors")
    [decl] = [l for l in section.splitlines() if l.startswith(".PHONY: ")]
    phony = set(decl.split()[1:])
    deps = {}
    recipes = {}
    for block in section.split("\n\n"):
        lines = block.splitlines()
        for i, line in enumerate(lines):
            name, colon, inputs = line.partition(":")
            if colon and name in phony:
                if name in deps:
                    raise ValueError(f"multiple declarations of {name} in database")
                deps[name] = inputs.split()
                recipes[name] = [l[1:] for l in lines[i + 1 :] if l.startswith("\t")]
    active = set()
    tiers = {}
    for root in ROOTS:
        todo = [root]
        covered = set()
        while todo:
            name = todo.pop()
            if name in covered:
                continue
            if name not in deps:
                raise ValueError(f"missing phony target {name}")
            covered.add(name)
            todo.extend(p for p in deps[name] if p in phony)
        tiers[root] = {t for t in covered if recipes[t]}
        active.update(covered)

    lines = []
    for name in sorted(active):
        commands = recipes[name]
        # Separately pin dependencies so changes of membership and order
        # can be distinguished from changes of the test body.
        sha = (
            hashlib.sha256("\n".join(commands).encode()).hexdigest()
            if commands
            else "-"
        )
        parents = hashlib.sha256(" ".join(deps[name]).encode()).hexdigest()
        lines.append(f"{name} {parents} {sha}\n")
    return tiers, "".join(lines)


def graph(source):
    tiers, actual = inspect_plan(source)
    expected = PINS.read_text()
    if expected != actual:
        diff = set(actual.splitlines()) ^ set(expected.splitlines())
        names = sorted({line.split(" ", 1)[0] for line in diff})
        raise ValueError(f"review changed CI target, dependency or recipe: {names}")
    return tiers


def readers():
    # Each reader prints deterministic observations from retained data.
    # The command is its ID. Its *own* complete output is the receipt.
    expected = {}
    for line in Path(__file__).with_name("evidence.sha256").read_text().splitlines():
        sha, _, name = line.partition("  ")
        if not re.fullmatch("[0-9a-f]{64}", sha) or not name.startswith("python3 -B"):
            raise ValueError(f"bad evidence inventory: {line}")
        if name in expected:
            raise ValueError(f"duplicate evidence reader: {name}")
        expected[name] = sha
    if len(expected) != 63:
        raise ValueError("review changed evidence reader inventory")
    return expected


def check_readers(lines, expected):
    # Make --output-sync=target keeps each recipe's output together.
    # Independent targets are free to finish in either order.
    seen = {}
    current = None
    for line in lines:
        if TRACE.match(line):
            current = None
        elif line.startswith("python3 "):
            current = line.rstrip("\n")
            if current in seen or current not in expected:
                raise ValueError(f"unexpected or duplicate evidence command: {current}")
            seen[current] = hashlib.sha256()
        elif current:
            seen[current].update(line.encode())
    bad = [
        name
        for name, sha in expected.items()
        if name not in seen or sha != seen[name].hexdigest()
    ]
    if bad:
        raise ValueError(f"missing or changed reader output: {bad}")


def plan(suite, tiers, missing, part="1/1"):
    if suite == "sweeps":
        names = shard({n for n in tiers["llvm-sweeps"] if n.endswith("-native")}, part)
        return ["doctor", *names], {"doctor", *names}, set()
    if suite == "replay":
        match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", part)
        if not match or int(match[1]) > int(match[2]):
            raise ValueError(f"bad replay shard {part}")
        return (
            ["doctor", f"REPLAY_SHARD={part}", "replay"],
            # A shard builds only its own modules.
            tiers["replay"] - {"proof"} | {"doctor"},
            {
                rf"replayed [1-9][0-9]*/[1-9][0-9]* modules of AsIf \(shard {re.escape(part)}, 0 failed\)"
            },
        )
    if suite == "unit":
        return ["bench-test"], {"bench-test"}, set()
    if suite == "real":
        targets = {"doctor", "proof", "proof-real"}
        return ["doctor", "proof-real"], targets, REAL
    if suite == "proofs":
        # The replay shards leave out the modules that only assemble theirs.
        targets = ["doctor", "portable-proof", "REPLAY_SHARD=rest", "replay"]
        required = tiers["portable-proof"] | {"doctor", "proof", "replay"}
        if not missing:
            targets.append("check")
            required |= tiers["check"]
            return (
                targets,
                required,
                PROOFS
                | {
                    RESIDUAL3,
                    Q4_LIMITS,
                    re.escape(
                        "Q4 limits matched twelve runtime-quantized rows with VNNI and forced FMA."
                    ),
                    *(
                        re.escape(
                            f"Q4 layout {layout} passed column dispatch, sliced outputs and fallbacks."
                        )
                        for layout in (1, 2)
                    ),
                    re.escape(
                        "Q4 columns matched scalar and packed references across 237568 output words. Four unsafe FMA witnesses rejected."
                    ),
                    "directed stride=65536 centers=1048576 wrong_boundaries=0",
                    "Cutoff sorting passed all binary lanes, all sorted binary merges and random tables",
                },
            )
        return targets, required, PROOFS
    if suite == "kernels":
        return (
            ["ROW_CC=clang $(FLAGS) -march=x86-64", "doctor", "portable-kernels"],
            tiers["portable-kernels"] | {"doctor"},
            KERNELS,
        )
    if suite != "evidence":
        raise ValueError("unknown CI tier")
    return (
        ["-j2", "-k", "--output-sync=target", "evidence"],
        tiers["evidence"],
        readers(),
    )


def validate(lines, required, receipts, swept=()):
    evidence = isinstance(receipts, dict)
    records = []
    seen = Counter()
    found = Counter()
    unexpected = []
    current = None
    target_lines = Counter()
    sweeps = Counter()
    failures = []
    ignored = []
    for line in lines:
        sys.stdout.write(line)
        if evidence:
            records.append(line)
        line = line.strip()
        if match := TRACE.match(line):
            current = match[1] or match[2]
            seen[current] += 1
        elif line in BY_TARGET.get(current, ()):
            target_lines[current, line] += 1
        elif SWEEP.fullmatch(line):
            sweeps[current] += 1
        if re.match(r"^make(?:\[\d+\])?: \*\*\* ", line):
            failures.append(line)
        if re.search(r"^make(?:\[\d+\])?: .*\(ignored\)$", line):
            ignored.append(line)
        for receipt in () if evidence else receipts:
            if re.fullmatch(receipt, line):
                found[receipt] += 1
        if re.search(r"\bskip(?:ped|ping)\b", line, re.IGNORECASE):
            if line.startswith(OPTIONAL_MODEL):
                summary(f"Optional model check omitted. {line}")
            else:
                unexpected.append(line)
    # Drain the full pipe first. Errors from make can follow an unrelated
    # reader under -k, or be masked by a successful shell command.
    if failures:
        raise ValueError(f"failed make recipes: {failures[:5]}")
    if evidence:
        check_readers(records, receipts)
        receipts = set()
    targets = sorted(name for name in required if seen[name] != 1)
    absent = sorted(name for name in receipts if found[name] != 1)
    local = [
        (target, text)
        for target in sorted(required)
        for text in BY_TARGET.get(target, ())
        if target_lines[target, text] != 1
    ]
    unswept = sorted(name for name in swept if sweeps[name] != 1)
    if targets or absent or local or unswept or unexpected or ignored:
        raise ValueError(
            f"incomplete CI targets={targets}, output={absent}, target output={local}, "
            f"sweeps={unswept}, "
            f"skipped={unexpected[:5]}, ignored failures={ignored[:5]}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "suite",
        choices=[
            "unit",
            "proofs",
            "replay",
            "real",
            "kernels",
            "evidence",
            "sweeps",
            "inventory",
        ],
    )
    parser.add_argument(
        "--shard", default="1/1", help="one part of sweeps or replay, as I/N"
    )
    options = parser.parse_args()
    suite = options.suite
    # Do not inherit -n, -i, -t or external makefiles from a parent make.
    env = os.environ.copy()
    for key in ("MAKEFLAGS", "MFLAGS", "GNUMAKEFLAGS", "MAKEFILES"):
        env.pop(key, None)
    env["LC_ALL"] = "C.UTF-8"
    tiers, missing = {}, []
    if suite != "unit":
        database = subprocess.run(
            ["make", "-prRq", "check"],
            check=False,
            env=env,
            stdout=subprocess.PIPE,
            text=True,
        )
        if database.returncode != 1:
            raise ValueError("expected pending phony checks in the make database")
        if suite == "inventory":
            print(inspect_plan(database.stdout)[1], end="")
            return
        tiers = graph(database.stdout)
        missing = missing_features(Path("/proc/cpuinfo").read_text())
    if suite == "proofs":
        summary(
            "Hosted coverage excludes physical GPUs, real model weights and controlled timings."
        )
        if missing:
            summary(
                "::warning::Native make check omitted. Missing on at least one CPU — "
                + ", ".join(missing)
            )
            summary(
                "Outside portable coverage — "
                + ", ".join(
                    sorted(
                        tiers["check"]
                        - tiers["portable-proof"]
                        - tiers["portable-kernels"]
                        - {"doctor", "proof", "bench-test"}
                    )
                )
            )
    args, required, marks = plan(suite, tiers, missing, options.shard)
    with subprocess.Popen(
        ["make", "--trace", *args],
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    ) as proc:
        if proc.stdout is None:
            raise ValueError("no CI output")
        validate(
            proc.stdout,
            required,
            marks,
            required - {"doctor"} if suite == "sweeps" else (),
        )
        if status := proc.wait():
            raise SystemExit(status)
    summary(f"Completed {suite} — verified target coverage and required output.")


if __name__ == "__main__":
    main()
