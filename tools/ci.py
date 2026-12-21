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

# Some of these have a portable counterpart. These are the actual target
# names in the check graph that still need a separate native build.
SPECIAL = {
    "packed",
    "packed-isa",
    "fused-isa",
    "divide-isa",
    "iou-isa",
    "difference-isa",
    "dot-isa",
    "tile-isa",
    "dot",
    "merge-isa",
    "x86-isa",
    "hypot",
    "cbrt",
    "llm-softmax",
    "llm-rmsnorm",
    "llm-quantdot",
    "llm-transformer",
    "llm-autoreg",
    "llm-frontiers",
    "llm-sampling",
    "llm-layernorm",
    "llm-paged-attn",
    "eft-dot2",
    "softmax-range",
    "shifted-directed",
    "q4-columns",
    "fixed",
    "fixed-isa",
    "hypot-midpoint",
    "oracle-regression",
}

PROOFS = {
    r"as-if: audited [1-9][0-9]* theorems",
    r"Lean vs ELF objects .+ single-bit control rejected \(no execution\)",
    *(
        f"replaying {module} with --fresh"
        for module in (
            "AsIf",
            "CheckBFOne",
            "CheckBFPack",
            "CheckBFOneRow",
            "CheckBFPackRow",
        )
    ),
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
TRACE = re.compile(r"^\S+:\d+: update target '([^']+)'")
OPTIONAL_MODEL = (
    "[4/4] Real 30L SmolLM2 skipped (no ",
    "SmolLM2-135M GGUF not found at ",
)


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


def graph(source):
    def members(name):
        [line] = [line for line in source.splitlines() if line.startswith(name + ": ")]
        words = line.split()[1:]
        if not words or len(set(words)) != len(words):
            raise ValueError(f"missing or duplicate {name} prerequisite")
        return set(words)

    tiers = {
        name: members(name)
        for name in ("check", "portable-kernels", "portable-proof", "evidence")
    }
    # In particular protect gates outside 'check'. Dropping one from
    # portable-* does not move it into the set of native-only targets.
    expected = {"portable-proof": 20, "portable-kernels": 107, "evidence": 7}
    for tier, size in expected.items():
        if len(tiers[tier]) != size:
            raise ValueError(
                f"review changed {tier} coverage, expected {size} prerequisites"
            )
    phony = {
        word
        for line in source.splitlines()
        if line.startswith(".PHONY:")
        for word in line.split()[1:]
    }
    if missing := set.union(*tiers.values()) - phony:
        raise ValueError(f"CI requires unconditional targets: {sorted(missing)}")
    portable = (
        tiers["portable-proof"]
        | tiers["portable-kernels"]
        | {"doctor", "proof", "bench-test"}
    )
    other = tiers["check"] - portable
    objects = {x for x in other if x.endswith("-text")}
    sweeps = {x for x in other if x.endswith("-native")}
    ir = {x for x in tiers["portable-kernels"] if x.endswith("-ir")}
    if (len(objects), len(sweeps), len(ir)) != (42, 31, 38) or (
        other - objects - sweeps
    ) != SPECIAL:
        raise ValueError(
            f"review changed CI partition: {sorted(other ^ (objects | sweeps | SPECIAL))}"
        )
    # Attach the two children of the only recipe-free check prerequisite.
    if members("oracle-regression") != {
        "oracle-scalar-regression",
        "oracle-vector-regression",
    }:
        raise ValueError("incomplete oracle drivers")
    tiers["check"].remove("oracle-regression")
    tiers["check"].update(members("oracle-regression"))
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
    if len(expected) != 19:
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


def plan(suite, tiers, missing):
    if suite == "proofs":
        targets = ["doctor", "portable-proof"]
        required = tiers["portable-proof"] | {"doctor", "proof"}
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


def validate(lines, required, receipts):
    evidence = isinstance(receipts, dict)
    records = []
    seen = Counter()
    found = Counter()
    unexpected = []
    for line in lines:
        sys.stdout.write(line)
        if evidence:
            records.append(line)
        line = line.strip()
        if match := TRACE.match(line):
            seen[match[1]] += 1
        for receipt in () if evidence else receipts:
            if re.fullmatch(receipt, line):
                found[receipt] += 1
        if re.search(r"\bskip(?:ped|ping)\b", line, re.IGNORECASE):
            if line.startswith(OPTIONAL_MODEL):
                summary(f"Optional model check omitted. {line}")
            else:
                unexpected.append(line)
    if evidence:
        check_readers(records, receipts)
        receipts = set()
    targets = sorted(name for name in required if seen[name] != 1)
    absent = sorted(name for name in receipts if found[name] != 1)
    if targets or absent or unexpected:
        raise ValueError(
            f"incomplete CI targets={targets}, output={absent}, skipped={unexpected[:5]}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["proofs", "kernels", "evidence"])
    suite = parser.parse_args().suite
    # Do not inherit -n, -i, -t or external makefiles from a parent make.
    env = os.environ.copy()
    for key in ("MAKEFLAGS", "MFLAGS", "GNUMAKEFLAGS", "MAKEFILES"):
        env.pop(key, None)
    env["LC_ALL"] = "C.UTF-8"
    database = subprocess.run(
        ["make", "-prRq", "check"],
        check=False,
        env=env,
        stdout=subprocess.PIPE,
        text=True,
    )
    if database.returncode != 1:
        raise ValueError("expected pending phony checks in the make database")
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
    args, required, marks = plan(suite, tiers, missing)
    with subprocess.Popen(
        ["make", "--trace", *args],
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    ) as proc:
        if proc.stdout is None:
            raise ValueError("no CI output")
        validate(proc.stdout, required, marks)
        if status := proc.wait():
            raise SystemExit(status)
    summary(f"Completed {suite} — verified target coverage and required output.")


if __name__ == "__main__":
    main()
