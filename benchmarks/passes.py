"""Isolated LLVM pass costs on replicated, previously checked IR."""

import argparse
import gzip
import json
import math
import os
import random
import re
import statistics
import subprocess
from pathlib import Path

from record import host, require
from trial import Session, command, digest

PLUGIN = Path("build/AsIf.so")
# Source stem: pass, copies, functions, rewritten idiom count, forbidden leftovers.
ROOT = r"call [^\n]*@llvm\.sqrt\."
FMA = r"call [^\n]*@llvm\.fma\."
CASES = {
    "roots": ("as-if", 4, 1152, 1152, ROOT),
    "root-input": ("as-if-fma", 64, 24, 72, ROOT),
    "chains": ("as-if-cuts", 2, 1200, 1200, rf"{ROOT}|{FMA}| = f(?:add|sub|mul|div) "),
    "odd-stock": ("as-if-odd", 512, 2, 6, FMA),
    "divide-fixture": ("as-if-divide", 4, 1056, 1056, r" = fdiv "),
}
QUOTIENT = {
    **{
        f"{stem}-fixture": (f"as-if-divide{suffix}", copies, sites, sites, r" = fdiv ")
        for stem, suffix, copies, sites in (
            ("divide", "", 4, 1056),
            ("residual", "-fma", 5, 768),
            ("mixed", "-bits", 5, 768),
            ("promote", "", 9, 432),
            ("promote_fma", "-fma", 11, 360),
            ("promote_bits", "-bits", 11, 360),
        )
    },
    **{
        f"{stem}-fixture": (
            "as-if-divide-difference",
            copies,
            sites,
            sites,
            r" = (?:fsub|fdiv|fpext) ",
        )
        for stem, copies, sites in (("difference", 40, 96), ("difference_ext", 20, 192))
    },
}
BFMA = r"call [^\n]*@llvm\.fma\.(?:v\d+)?bf16\("
BFONE = {
    "bfone-fixture": ("as-if-bfone", 80, 38, 38, BFMA),
    "bfpack-fixture": ("as-if-bfpack", 80, 38, 38, BFMA),
    "bfone-v3-init": ("as-if-bfone", 1024, 2, 1, BFMA),
    "bfone-v3-stock": ("as-if-bfone", 512, 2, 5, BFMA),
    **{
        f"{name}-{row}": (f"as-if-{name}", 768, 2, sites, BFMA)
        for row, sites in (("v3-force", 2), ("zen-stock", 3))
        for name in ("bfone", "bfpack")
    },
}
HYPOT_CBRT = {
    "hypot-llvm-opt-in": ("as-if-hypot", 128, 8, 3, r"call float @hypotf\("),
    "cbrt-llvm-opt-in": (
        "as-if-cbrt",
        256,
        3,
        3,
        r"call (?:float @cbrtf|double @cbrt)\(",
    ),
}
STUDIES = {
    "original": CASES,
    "quotient": QUOTIENT,
    "bfone": BFONE,
    "hypot_cbrt": HYPOT_CBRT,
}
# The passes now decline an undefined one-lane BF16 load. The archived study
# had one more function in this fixture.
CURRENT = STUDIES | {
    "bfone": BFONE
    | {f"{p}-fixture": (f"as-if-{p}", 80, 37, 37, BFMA) for p in ("bfone", "bfpack")}
}
# SHA-256 of json.dumps(manifest, sort_keys=True). This binds the host, revision,
# LLVM, plugin, fixture bytes and every observation, independent of gzip metadata.
RETAINED = {
    "original": (
        "passes.json.gz",
        "b2d586586103c3f68ea2360e7f9178227c6f29782c50a1cee6ae36e6c0958b39",
    ),
    "hypot_cbrt": (
        "passes-hypot.json.gz",
        "12247526290cf4cbef4a62a0f4e541fe9e1bd4b19e035aa899964f9cbbfd0054",
    ),
    "quotient": (
        "passes-quotient.json.gz",
        "ca908cda09f5f831c54174740dd49be33d76bb0f350a4c88812958c886d65256",
    ),
    "bfone": (
        "passes-bfone.json.gz",
        "13d52b413655e8544ea6c75a96d120c83e61ac7c981a46ed9d86b487eb0a7be2",
    ),
}
FUNCTION = re.compile(r"^define [^@\n]*@(\w+)\([^\n]*\{.*?^}", re.MULTILINE | re.DOTALL)
ALLOWED_LIBCALLS = {"hypotf", "hypot", "hypot3f", "hypot3", "cbrtf", "cbrt"}


def replicate(text, copies, functions):
    # Only for the known IR in CASES. These functions call intrinsics or
    # pure math libcalls exclusively, so bodies can be copied with fresh names.
    matches = list(FUNCTION.finditer(text))
    require(
        len(matches) == functions
        and text.count("\ndefine ") + text.startswith("define ") == functions,
        "input functions",
    )
    for match in matches:
        require(
            all(
                name.startswith("llvm.") or name in ALLOWED_LIBCALLS
                for name in re.findall(r"@([\w.]+)", match[0][match[0].index("(") :])
            ),
            "external call",
        )
    extra = [
        match[0].replace("@" + match[1] + "(", f"@{match[1]}.copy{n}(", 1)
        for n in range(1, copies)
        for match in matches
    ]
    return text + "\n" + "\n".join(extra) + "\n"


def run_opt(path, strategy, *flags):
    return subprocess.run(
        [
            "opt",
            "-load-pass-plugin=" + str(PLUGIN),
            "-passes=" + strategy,
            *flags,
            str(path),
        ],
        capture_output=True,
        text=True,
        check=True,
    )


def prepare(stem, cases=CASES):
    pipeline, copies, functions, sites, pattern = cases[stem]
    # Matched lowering comparisons must see identical bitcode input.
    src = (
        stem.replace("bfpack-", "bfone-")
        if stem in ("bfpack-v3-force", "bfpack-zen-stock")
        else stem
    )
    source = Path(f"build/{src}.ll")
    raw = source.read_text()
    marker = r" = fcmp " if pipeline == "as-if-cuts" else pattern
    if pipeline == "as-if-divide-difference":
        marker = r" = fdiv "
        require(raw.count(" = fsub ") == sites, f"{stem} missing difference")
    require(len(re.findall(marker, raw)) == sites, f"{stem} input count")
    bitcode = Path(f"build/cost-{stem}.bc")
    subprocess.run(
        ["opt", "-passes=verify", "-o", bitcode, "-"],
        text=True,
        check=True,
        input=replicate(raw, copies, functions),
    )
    output = run_opt(bitcode, pipeline, "-S", "-verify-each", "-o", "-").stdout
    require(
        len(re.findall(r"^define ", output, re.MULTILINE)) == functions * copies, stem
    )
    require(not re.search(pattern, output), f"{stem} incomplete rewrite")
    if pattern == BFMA:
        wide = len(re.findall(r"call [^\n]*@llvm\.fma\.(?:v\d+)?f32\(", output))
        extra = 8 if stem == "bfpack-fixture" else int(pipeline == "as-if-bfpack")
        require(wide == (sites + extra) * copies, "wrong number of widened FMAs")
        half = r"call [^\n]*@llvm\.fma\.(?:v\d+)?f16\("
        require(
            len(re.findall(half, output)) == len(re.findall(half, raw)) * copies,
            "half control changed",
        )
    return {
        "source": digest(source.read_bytes()),
        "bitcode": digest(bitcode.read_bytes()),
        "transformed": digest(output.encode()),
        "file": str(bitcode),
        "pipeline": pipeline,
        "copies": copies,
        "sites": sites,
        "functions": functions,
    }


# LLVM 23 prints user and/or system CPU time, combined CPU time and wall
# time. A column contains seconds and a percentage of its corresponding total.
COLUMN = re.compile(r"([0-9]+\.[0-9]{4}) +\( *([0-9]{1,3}\.[0-9])%\) +")


def wall(line, target):
    seconds = []
    pos = 0
    while column := COLUMN.match(line, pos):
        value = float(column[1])
        require(
            math.isfinite(value) and float(column[2]) <= 100,
            f"invalid timings for {target}: {line}",
        )
        seconds.append(value)
        pos = column.end()
    require(
        len(seconds) in (3, 4) and line[pos:] == target,
        f"invalid timings for {target}: {line}",
    )
    return seconds[-1]


def pass_name(pipeline, control):
    if control:
        return "NoOpFunctionPass"
    if pipeline in ("as-if-bfone", "as-if-bfpack"):
        return "asif::BFOnePass"
    if pipeline == "as-if-odd":
        return "asif::OddPass"
    return "(anonymous namespace)::AsIfPass"


def timed(info, control):
    name = "no-op-function" if control else info["pipeline"]
    target = pass_name(name, control)
    result = run_opt(info["file"], name, "-disable-output", "-time-passes")
    lines = [
        s.strip() for s in result.stderr.splitlines() if s.rstrip().endswith(target)
    ]
    require(len(lines) == 1, f"missing or ambiguous {target}: {result.stderr[:800]}")
    wall(lines[0], target)
    return lines[0]


def orders(cases=CASES):
    rng = random.Random(257)
    for _ in range(30):
        items = list(cases)
        rng.shuffle(items)
        for name in items:
            arms = ["pass", "noop"]
            rng.shuffle(arms)
            for arm in arms:
                yield name, arm


def matched(inputs):
    for kind in ("fixture", "v3-force", "zen-stock"):
        a, b = (inputs[f"{pass_id}-{kind}"] for pass_id in ("bfone", "bfpack"))
        require(
            a["source"] == b["source"]
            and a["bitcode"] == b["bitcode"]
            and a["transformed"] != b["transformed"],
            f"{kind}: unmatched pass inputs",
        )


def measure(out, cpu, study):
    session = Session(out, cpu, [PLUGIN], False)
    m = session.metadata
    m["study"] = study
    cases = CURRENT[study]
    m["opt"] = command("opt", "--version")
    inputs = m["inputs"] = {}
    for name in cases:
        inputs[name] = prepare(name, cases)
        for control in (True, False):
            timed(inputs[name], control)
        session.monitor()
    if study == "bfone":
        matched(inputs)
    session.save()
    report = m["pass_observations"] = []
    for stem, arm in orders(cases):
        if os.sched_getaffinity(0) != {cpu}:
            session.reject("lost CPU pin")
        line = timed(inputs[stem], arm == "noop")
        report.append([stem, arm, line])
        session.monitor()
    session.finish()


def read_manifest(path):
    def unique(pairs):
        fields = dict(pairs)
        require(len(fields) == len(pairs), "duplicate pass manifest field")
        return fields

    data = path.read_bytes()
    return json.loads(
        gzip.decompress(data) if path.suffix == ".gz" else data,
        object_pairs_hook=unique,
    )


def archive(study):
    return read_manifest(Path(__file__).with_name("evidence") / RETAINED[study][0])


def show(m, *, retained=None):
    # The first study predates the study field.
    study = m.get("study", "original")
    require(study in STUDIES and retained in (None, study), "unexpected study")
    host(m)
    require(
        "LLVM version " in m["opt"]
        and not m["runs"]
        and set(m["libraries"]) == {str(PLUGIN)}
        and re.fullmatch("[0-9a-f]{64}", m["libraries"][str(PLUGIN)]["sha256"]),
        "unexpected compiler or plugin",
    )
    cases, now = STUDIES[study], CURRENT[study]
    if retained is None and all(
        m["inputs"].get(name, {}).get("sites") == case[3] for name, case in now.items()
    ):
        cases = now
    require(set(m["inputs"]) == set(cases), "wrong pass fixtures")
    rows = m["pass_observations"]
    require([(k, a) for k, a, _ in rows] == list(orders(cases)), "incomplete sequence")
    summary = []
    for name, (pipeline, copies, functions, sites, _) in cases.items():
        info = m["inputs"][name]
        require(
            (info["pipeline"], info["copies"], info["functions"], info["sites"])
            == (pipeline, copies, functions, sites)
            and info.get("file") == f"build/cost-{name}.bc"
            and all(
                re.fullmatch("[0-9a-f]{64}", info.get(key, ""))
                for key in ("source", "bitcode", "transformed")
            ),
            f"unexpected pass fixtures for {name}",
        )
        values = {}
        for arm in ("pass", "noop"):
            target = pass_name(pipeline, arm == "noop")
            samples = [
                wall(line, target) for k, a, line in rows if (k, a) == (name, arm)
            ]
            values[arm] = statistics.median(samples)
        us = values["pass"] * 1e6 / copies
        summary.append(
            f"{name}: {copies} copies, median {1000 * values['pass']:.2f} ms "
            f"(noop {1000 * values['noop']:.2f} ms); {us:.1f} us/copy, {us / sites:.2f} us/site"
        )
    if study == "bfone":
        matched(m["inputs"])
    if retained is not None:
        require(
            digest(json.dumps(m, sort_keys=True, allow_nan=False).encode())
            == RETAINED[retained][1],
            f"{retained}: retained pass manifest changed",
        )
    print(*summary, sep="\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--out", type=Path)
    group.add_argument("--show", type=Path)
    group.add_argument(
        "--retained", choices=RETAINED, help="verify the pinned study archive"
    )
    p.add_argument("--cpu", type=int)
    p.add_argument("--study", choices=STUDIES)
    args = p.parse_args()
    if args.retained:
        if args.study or args.cpu is not None:
            p.error("--retained takes only the study name")
        show(archive(args.retained), retained=args.retained)
        return
    study = args.study or "original"
    if args.check:
        inputs = {}
        for name in CURRENT[study]:
            inputs[name] = prepare(name, CURRENT[study])
            print(name, inputs[name])
        if study == "bfone":
            matched(inputs)
            print("fixtures", digest(json.dumps(inputs, sort_keys=True).encode()))
        return
    if args.out:
        if args.cpu is None:
            p.error("--out needs --cpu")
        measure(args.out, args.cpu, study)
    path = args.show or args.out / "manifest.json"
    m = read_manifest(path)
    require(
        not args.study or args.study == m.get("study", "original"), "unexpected study"
    )
    show(m)


if __name__ == "__main__":
    main()
