"""Run one Linux x86-64 CI tier and reject incomplete or downgraded runs."""

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tests.oracle import math64_record
from tools import (
    evidence_readers,
    lean_build,
    machine_reports,
    portable_bytes,
    replay_shards,
)
from tools.ci_receipts import BY_TARGET as COMMON_REPORTS
from tools.ci_receipts import REPORT_PREFIXES, SWEEPS

if COMMON_REPORTS.keys() & machine_reports.BY_TARGET.keys():
    raise ValueError("conflicting CI receipts for machine tests")
BY_TARGET = COMMON_REPORTS | machine_reports.BY_TARGET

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
INCOMPLETE_CPU = "incomplete CPU inventory"
# The linked scalar image uses BMI1, BMI2 and LZCNT (Linux abm). The
# exhaustive softmax driver is compiled with -mfma. Neither requires AVX-512.
NATIVE_FALLBACK = {
    "oracle-scalar-sample": {"avx", "fma", "bmi1", "bmi2", "abm"},
    "softmax-sweep": {"avx", "fma"},
}


# Suite-dependent reports and variable fields still belong to a single
# Make recipe. A different target cannot supply the missing output.
def literal(target: str, text: str) -> tuple[str, str]:
    return target, re.escape(text)


def audit_receipts(*, real=False):
    # The Lean audits visit every project module, including import-only
    # prefixes that would select a whole subtree in leanchecker.
    root = replay_shards.ROOT
    audits = [("proof", "as-if", root, "AsIf")]
    if real:
        audits.append(("proof-real", "as-if-real", root / "real", "AsIfReal"))
    reports = set()
    for target, label, folder, package in audits:
        n = len(replay_shards.discover_modules(folder, package))
        reports.add((target, rf"{label}: audited [1-9][0-9]* theorems"))
        reports.add(
            literal(
                target,
                f"{label}: the compiler tables of {n} modules have only known entries",
            )
        )
    return reports


FRESH = {
    literal("bfone-cross-replay", f"replaying {module} with --fresh")
    for module in ("CheckBFOne", "CheckBFPack", "CheckBFOneRow", "CheckBFPackRow")
}
# Reject an extra failure or another shard's result alongside a valid
# receipt. Other uses of leanchecker may also print "replaying" lines.
STRICT_REPORTS = (
    *REPORT_PREFIXES,
    "as-if: audited",
    "as-if-real: audited",
    "replayed ",
    "replaying CheckBF",
    "FAIL replay ",
    "failed replay ",
    "CheckBFOne",
    "CheckBFPack",
    "Lean vs ELF objects",
    "conditions of ",
)
NUMBERED_REPORT = re.compile(
    r"^[0-9]+ (?:operations (?:agree with C|and [0-9]+ functions agree)|"
    r"functions agree with C|functions, [0-9]+ helpers and |headers and |"
    r"corpus rows agree|scalar and Metal dictionaries|defects: [0-9]+ found,)"
)
RESIDUAL3 = literal(
    "residual3",
    "Residual3: only the descending tree passes in each of six orders "
    "for both predicates, even with arbitrary sign lookup",
)
Q4_LIMITS = literal(
    "q4-limits", "Q4 limits matched twelve runtime-quantized rows in scalar code."
)
KERNELS = {
    Q4_LIMITS,
    RESIDUAL3,
    literal("smol-trace-controls", "SmolLM2 weight and trace controls passed"),
    literal("gpu-explog-soft", "Vulkan explog controls passed on llvmpipe"),
    # Both pass engagement (below) and execution are required.
    literal(
        "hypot-native",
        "LLVM as-if-hypot native differential test PASS (const/runtime r, selected predicates, branch 2-FMA, 3D hypot3, ties, specials)",
    ),
    literal(
        "cbrt-native", "cbrt-native: 4903750 comparisons verified with 0 mismatches"
    ),
    literal(
        "explog-native",
        "explog-native: 30928625 comparisons matched the sampled reference",
    ),
    literal(
        "actgate-native",
        "actgate-native: 49630148 comparisons matched the sampled reference",
    ),
    literal("gpu-hypot-soft", "Vulkan hypot controls passed on llvmpipe"),
    literal("gpu-autoreg-soft", "Vulkan autoreg controls passed on llvmpipe"),
    literal("gpu-model-controls", "Vulkan model controls passed on llvmpipe"),
    literal(
        "shifted",
        "integer cuts centers=118259 stream=3b6e5d93c03a71f1d3a26d0fac9c3b1c6f8dd7a987c811cfd6e6688655d6f726",
    ),
    (
        "gpu-cbrt-soft",
        r"cbrtf_cr nonfinite: 0 / 16777216 mismatches .+ nans=16777214 unchanged_signaling=0 .+",
    ),
    literal(
        "gpu-cbrt-soft",
        "Vulkan cube-root controls passed for coverage, NaN class, signed zero and rounding",
    ),
    literal("cpu-all", "CPU: 4294967296 encodings matched the BF16 oracle"),
    ("exhaustive", r"4294967296 patterns, zero byte differences; sum=[0-9]+"),
    *(
        literal(f"{family}-native", f"{family} C fixture checked before default<O3>")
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


def shard(names, choice):
    """Select every Nth target. The shards partition the whole inventory."""
    match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", choice)
    if not match or int(match[1]) > int(match[2]) or int(match[2]) > len(names):
        raise ValueError(f"bad target shard {choice}")
    return sorted(names)[int(match[1]) - 1 :: int(match[2])]


def missing_features(
    source: str, *, required_cpus: set[int] | None = None
) -> list[str]:
    cores = {}
    for block in re.split(r"\n\s*\n", source.strip()):
        fields = [line.partition(":") for line in block.splitlines()]
        ids = [
            value.strip()
            for key, colon, value in fields
            if colon and key.strip() == "processor"
        ]
        flags = [
            value.split()
            for key, colon, value in fields
            if colon and key.strip() == "flags"
        ]
        if (
            len(ids) != 1
            or not re.fullmatch(r"[0-9]+", ids[0])
            or int(ids[0]) in cores
            or len(flags) != 1
            or not flags[0]
        ):
            return [INCOMPLETE_CPU]
        cores[int(ids[0])] = set(flags[0])
    if required_cpus is not None and not required_cpus <= cores.keys():
        return [INCOMPLETE_CPU]
    return sorted(FEATURES - set.intersection(*cores.values()))


def summary(message):
    print(message, flush=True)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as f:
            print(message, file=f)
            print(file=f)


def runner_budget(env, available, cores):
    """Lower explicit hosted Lean limits when sharing a smaller runner."""
    limit = lean_build.hosted_limit(available, cores)
    for key in ("LEAN_BUILD_THREADS", "LEAN_NUM_THREADS"):
        requested = int(env.get(key, env.get("LEAN_BUILD_THREADS", "1")))
        if requested < 1:
            raise ValueError(f"invalid hosted setting {key}")
        env[key] = str(min(limit, requested))


# The roots have independent coverage. A phony target can be
# recipe-free and still require checks such as the two oracle drivers.
ROOTS = (
    "check",
    "portable-kernels",
    "portable-backends",
    "portable-images",
    "portable-math64",
    "proof-real",
    "portable-proof",
    "replay",
    "evidence",
    "llvm-sweeps",
)
PINS = Path(__file__).with_name("ci-targets.txt")


def inspect_plan(source):
    """Return the full execution sets, recipe inventory and hosted Make goals.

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

    def closure(roots):
        todo = list(roots)
        covered = set()
        while todo:
            name = todo.pop()
            if name in covered:
                continue
            if name not in deps:
                raise ValueError(f"missing phony target {name}")
            covered.add(name)
            todo.extend(p for p in deps[name] if p in phony)
        return covered

    full = {root: closure([root]) for root in ROOTS}
    active = set.union(*full.values())
    tiers = {root: {t for t in group if recipes[t]} for root, group in full.items()}

    # Only expand recipe-free groups. Preserve Make's ordering and prove that
    # moving the slow checks leaves every other prerequisite reachable.
    math, images = "portable-math64", "portable-images"
    for group, shared in ((math, []), (images, ["proof"])):
        leaves = tiers[group] - set(shared)
        if (
            not leaves
            or set(deps[group]) != leaves
            or len(deps[group]) != len(leaves)
            or recipes[group]
            or any(deps[t] != shared for t in leaves)
        ):
            raise ValueError(f"expected independent checks in {group}")
    if not tiers["portable-backends"] <= tiers["check"]:
        raise ValueError("missing backend checks")
    # Keep the unexpanded command lines. Compare the entire multiset
    # with the reviewed manifest before executing any offline reader.
    goals = {
        "evidence": [
            command for name in sorted(tiers["evidence"]) for command in recipes[name]
        ]
    }
    for root, groups in (("check", {math, images}), ("portable-kernels", {math})):
        if recipes[root] or any(deps[root].count(g) != 1 for g in groups):
            raise ValueError(f"expected {root} to include each separate group once")
        goals[root] = [t for t in deps[root] if t not in groups]
        removed = set.union(*(full[g] for g in groups)) - {"proof"}
        if closure(goals[root]) != full[root] - removed - {root}:
            raise ValueError(f"overlapping or missing checks in {root}")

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
    return tiers, "".join(lines), goals


def graph(source):
    tiers, actual, goals = inspect_plan(source)
    expected = PINS.read_text()
    if expected != actual:
        diff = set(actual.splitlines()) ^ set(expected.splitlines())
        names = sorted({line.split(" ", 1)[0] for line in diff})
        raise ValueError(f"review changed CI target, dependency or recipe: {names}")
    return tiers, goals


def readers(commands=None):
    inventory = evidence_readers.read(Path(__file__).resolve().parents[1])
    if commands is not None and sorted(commands) != sorted(inventory):
        missing = sorted(inventory.keys() - set(commands))
        extra = sorted(set(commands) - inventory.keys())
        duplicate = sorted(cmd for cmd, n in Counter(commands).items() if n > 1)
        raise ValueError(
            f"changed evidence reader inventory: missing={missing}, extra={extra}, "
            f"duplicate={duplicate}"
        )
    return {name: reader.digest for name, reader in inventory.items()}


def check_readers(lines, expected):
    # Each command owns its output up to the next command or target.
    # The digest check alone is independent of target order.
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


def replay_receipt(part):
    modules = replay_shards.discover_modules()
    closures = replay_shards.read_closures(modules)
    selected = replay_shards.select_shard(closures, part)
    checked = replay_shards.drop_import_lists(selected, modules)
    if not checked:
        raise ValueError(f"empty replay part {part}")
    return replay_shards.shard_receipt(checked, len(modules), part)


def object_plan():
    # portable_bytes invokes a child Make with inherited --trace. Only its
    # pinned object targets can intervene before the Lean receipt. Several
    # bindings may use the same object, so count them before deduplication.
    counts = dict.fromkeys(portable_bytes.ARCH_ELF, 0)
    objects = {"build"}
    for line in portable_bytes.INVENTORY.read_text().splitlines():
        constant, _, path, *_ = line.split()
        counts[constant.split(".")[1]] += 1
        objects.add(path)
    return objects, literal(
        "portable-objects",
        f"Lean vs ELF objects {counts}, single-bit control rejected (no execution)",
    )


def observation_receipt(targets):
    if "observation-replay" not in targets:
        return set()
    _, report = replay_shards.observation_plan()
    return {literal("observation-replay", report)}


def native_omissions(tiers, required):
    """Subtract the scheduled fallback and the other jobs from make check."""
    covered = required | {"bench-test"}  # unit
    for root, targets in tiers.items():
        if root not in {"check", "portable-backends"}:
            covered.update(targets)
    return sorted(tiers["check"] - covered)


def plan(suite, tiers, missing, part="1/1", *, goals=None):
    if suite == "math64":
        # The pinned MPFR and defect drivers compile with -mfma. Neither
        # switching ISA nor accepting an illegal-instruction crash verifies them.
        if {"fma", "avx", INCOMPLETE_CPU}.intersection(missing):
            raise ValueError("math64 requires AVX and FMA on every CPU")
        leaves = tiers["portable-math64"]
        if leaves != math64_record.TARGETS.keys() or not all(
            BY_TARGET.get(name) for name in leaves
        ):
            raise ValueError("missing math64 completion records")
        names = shard(leaves, part)
        return ["doctor", *names], {"doctor", *names}, set()
    if suite == "sweeps":
        if tiers["llvm-sweeps"] != SWEEPS.keys():
            raise ValueError("review changed binary32 sweep inventory")
        names = shard(SWEEPS, part)
        return ["doctor", *names], {"doctor", *names}, set()
    if suite == "replay":
        match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", part)
        if not match or int(match[1]) > int(match[2]):
            raise ValueError(f"bad replay shard {part}")
        return (
            ["doctor", f"REPLAY_SHARD={part}", "replay"],
            # A shard builds only its own modules.
            tiers["replay"] - {"proof"} | {"doctor"},
            {literal("replay", replay_receipt(part))},
        )
    if suite == "unit":
        return ["bench-test"], {"bench-test"}, set()
    if suite == "assemble":
        return (
            ["doctor", "proof-coverage"],
            {"doctor", "proof", "proof-coverage"},
            audit_receipts(),
        )
    if suite == "real":
        targets = {"doctor", "proof", "proof-real"}
        receipt = replay_shards.real_receipt(replay_shards.real_modules())
        return (
            ["doctor", "proof-real"],
            targets,
            audit_receipts(real=True) | {literal("proof-real", receipt)},
        )
    if suite == "proofs":
        # Replay modules that import several shards. Never run native code here.
        targets = ["doctor", "portable-proof", "REPLAY_SHARD=rest", "replay"]
        required = tiers["portable-proof"] | {"doctor", "proof", "replay"}
        _, receipt = object_plan()
        return (
            targets,
            required,
            audit_receipts()
            | FRESH
            | observation_receipt(required)
            | {receipt, literal("replay", replay_receipt("rest"))},
        )
    if suite == "machine":
        return (
            ["doctor", "portable-images"],
            tiers["portable-images"] | {"doctor"},
            audit_receipts(),
        )
    if suite == "native":
        if missing:
            unavailable = set(missing)
            available = FEATURES - unavailable if unavailable <= FEATURES else set()
            extra = [t for t, needs in NATIVE_FALLBACK.items() if needs <= available]
            if not all(t in tiers["check"] and BY_TARGET.get(t) for t in extra):
                raise ValueError("missing native fallback target or completion records")
            return (
                ["doctor", "portable-backends", *extra],
                tiers["portable-backends"] | {"doctor", *extra},
                audit_receipts(),
            )
        if goals is None:
            raise ValueError("missing native check plan")
        required = (
            tiers["check"] - tiers["portable-math64"] - tiers["portable-images"]
        ) | {"proof"}
        return (
            goals["check"],
            required,
            {
                *audit_receipts(),
                *observation_receipt(required),
                RESIDUAL3,
                Q4_LIMITS,
                literal(
                    "q4-columns",
                    "Q4 limits matched twelve runtime-quantized rows with VNNI and forced FMA.",
                ),
                *(
                    literal(
                        "q4-columns",
                        f"Q4 layout {layout} passed column dispatch, sliced outputs and fallbacks.",
                    )
                    for layout in (1, 2)
                ),
                literal(
                    "q4-columns",
                    "Q4 columns matched scalar and packed references across 237568 output words. Four unsafe FMA witnesses rejected.",
                ),
                literal(
                    "shifted-directed",
                    "directed stride=65536 centers=1048576 wrong_boundaries=0",
                ),
                literal(
                    "shifted-sort",
                    "Cutoff sorting passed all binary lanes, all sorted binary merges and random tables",
                ),
            },
        )
    if suite == "kernels":
        if goals is None:
            raise ValueError("missing portable kernel plan")
        return (
            [
                "ROW_CC=clang $(FLAGS) -march=x86-64",
                "doctor",
                *goals["portable-kernels"],
            ],
            (tiers["portable-kernels"] - tiers["portable-math64"]) | {"doctor"},
            KERNELS,
        )
    if suite != "evidence":
        raise ValueError("unknown CI tier")
    if not goals or "evidence" not in goals:
        raise ValueError("missing evidence check plan")
    # GNU Make can print the next --trace header before flushing a
    # buffered recipe, even with --output-sync=target. Validation attributes
    # receipts to the last header, so run these readers serially in CI.
    return (
        ["-j1", "-k", "evidence"],
        tiers["evidence"],
        readers(goals["evidence"]),
    )


def match_receipt(line, receipts):
    for target, pattern in receipts:
        if re.fullmatch(pattern, line):
            return target, pattern
    return None


def validate(lines, required, receipts):
    evidence = isinstance(receipts, dict)
    patterns = () if evidence else receipts
    children = object_plan()[0] if "portable-objects" in required else set()
    building_objects = False
    records = []
    seen = Counter()
    found = Counter()
    unexpected = []
    current = None
    target_lines = Counter()
    micro_index = Counter()
    extra_reports = []
    failures = []
    ignored = []
    math = {t: [] for t in required & math64_record.TARGETS.keys()}
    for line in lines:
        sys.stdout.write(line)
        if evidence:
            records.append(line)
        original = line.rstrip("\n")
        line = line.strip()
        if match := TRACE.match(line):
            target = match[1] or match[2]
            seen[target] += 1
            if not building_objects or target not in children:
                current = target
                building_objects = False
        else:
            if current in math:
                math[current].append(original)
            if (
                current == "portable-objects"
                and line == "python3 -BO tools/portable_bytes.py"
            ):
                building_objects = True
            if current in required and line in BY_TARGET.get(current, ()):
                target_lines[current, line] += 1
                if current in machine_reports.MICRO:
                    plan = BY_TARGET[current]
                    i = micro_index[current]
                    if i >= len(plan) or plan[i] != line:
                        extra_reports.append(
                            (current, f"out of order at {i + 1}: {line}")
                        )
                    micro_index[current] += 1
            elif receipt := match_receipt(line, patterns):
                if current == receipt[0] and current in required:
                    found[receipt] += 1
                else:
                    extra_reports.append((current, line))
            elif (
                line.startswith(STRICT_REPORTS)
                or re.match(r"^(x86-64|neon|metal|cuda): \d+ functions on ", line)
                or NUMBERED_REPORT.match(line)
                or line.endswith(" unit coverage complete")
                or (
                    current == "vmath"
                    and (
                        line.startswith(("found:", "AVX-512 kernels built but NOT RUN"))
                        or re.match(r"^\w+ avx\w+ inputs=", line)
                    )
                )
                or (
                    current is not None
                    and current in required
                    and machine_reports.unexpected(current, line)
                )
                or (
                    current
                    in {
                        "bfone-cross-replay",
                        "frozen-proof",
                        "observation-replay",
                        "portable-objects",
                    }
                    and line.startswith("replaying ")
                )
            ):
                extra_reports.append((current, line))
        if re.match(r"^make(?:\[\d+\])?: \*\*\* ", line):
            failures.append(line)
        if re.search(r"^make(?:\[\d+\])?: .*\(ignored\)$", line):
            ignored.append(line)
        if re.search(r"\bskip(?:ped|ping)\b|^skip\b", line, re.IGNORECASE):
            if line.startswith(OPTIONAL_MODEL):
                summary(f"Optional model check omitted. {line}")
            else:
                unexpected.append(line)
    # Drain the full pipe first. Errors from make can follow an unrelated
    # reader under -k, or be masked by a successful shell command.
    if failures:
        raise ValueError(f"failed make recipes: {failures[:5]}")
    for name, transcript in math.items():
        reports = math64_record.check_live(name, transcript)
        if n := reports.get("undefined", {}).get("counter"):
            summary(
                f"Leak counter alone detected {n} exit controls. No LeakSanitizer attribution for those edits."
            )
    if evidence:
        check_readers(records, receipts)
        receipts = set()
    targets = sorted(name for name in required if seen[name] != 1)
    absent = sorted(name for name in receipts if found[name] != 1)
    local = [
        (target, text)
        for target in sorted(required)
        for text, expected in Counter(BY_TARGET.get(target, ())).items()
        if target_lines[target, text] != expected
    ]
    if targets or absent or local or extra_reports or unexpected or ignored:
        raise ValueError(
            f"incomplete CI targets={targets}, output={absent}, target output={local}, "
            f"unexpected reports={extra_reports[:5]}, "
            f"skipped={unexpected[:5]}, ignored failures={ignored[:5]}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "suite",
        choices=[
            "unit",
            "assemble",
            "machine",
            "native",
            "proofs",
            "replay",
            "real",
            "kernels",
            "math64",
            "evidence",
            "sweeps",
            "inventory",
        ],
    )
    parser.add_argument(
        "--shard", default="1/1", help="one part of sweeps, math64 or replay, as I/N"
    )
    options = parser.parse_args()
    suite = options.suite
    # Do not inherit -n, -i, -t or external makefiles from a parent make.
    env = os.environ.copy()
    for key in ("MAKEFLAGS", "MFLAGS", "GNUMAKEFLAGS", "MAKEFILES"):
        env.pop(key, None)
    env["LC_ALL"] = "C.UTF-8"
    if env.get("GITHUB_ACTIONS") == "true" and suite in {
        "replay",
        "assemble",
        "proofs",
        "real",
        "native",
        "machine",
    }:
        total, available = lean_build.host_memory_gib()
        if total is None or available is None:
            raise ValueError("cannot measure memory on the Lean runner")
        cores = len(os.sched_getaffinity(0))
        runner_budget(env, available, cores)
        free = shutil.disk_usage(".").free / 2**30
        summary(
            f"{suite} runner has {cores} CPUs, {available:.1f} of {total:.1f} GiB RAM "
            f"available and {free:.1f} GiB workspace free. "
            f"Lean build and runtime limits are {env['LEAN_BUILD_THREADS']} and "
            f"{env['LEAN_NUM_THREADS']} threads."
        )
    tiers, missing, goals = {}, [], {}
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
            _, pins, goals = inspect_plan(database.stdout)
            readers(goals["evidence"])
            print(pins, end="")
            return
        tiers, goals = graph(database.stdout)
    if suite in {"native", "math64"}:
        try:
            missing = missing_features(
                Path("/proc/cpuinfo").read_text(), required_cpus=os.sched_getaffinity(0)
            )
        except OSError:
            missing = [INCOMPLETE_CPU]
    args, required, marks = plan(suite, tiers, missing, options.shard, goals=goals)
    if suite == "native":
        summary(
            "Hosted coverage excludes physical GPUs, real model weights and controlled timings."
        )
        if missing:
            summary(
                "::warning::Reduced native checks. CPU requirements unavailable — "
                + ", ".join(missing)
            )
            summary("Native fallback targets — " + ", ".join(args[1:]))
            summary(
                "Make check targets outside hosted coverage — "
                + (", ".join(native_omissions(tiers, required)) or "none")
            )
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
