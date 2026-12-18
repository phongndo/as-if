"""Isolated LLVM pass costs on replicated, previously checked IR."""

import argparse
import gzip
import json
import os
from pathlib import Path
import random
import re
import statistics
import subprocess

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
    **{f"{stem}-fixture": (f"as-if-divide{suffix}", copies, sites, sites, r" = fdiv ")
       for stem, suffix, copies, sites in (
           ("divide", "", 4, 1056),
           ("residual", "-fma", 5, 768), ("mixed", "-bits", 5, 768),
           ("promote", "", 9, 432), ("promote_fma", "-fma", 11, 360),
           ("promote_bits", "-bits", 11, 360),
       )},
    **{f"{stem}-fixture": ("as-if-divide-difference", copies, sites, sites,
                          r" = (?:fsub|fdiv|fpext) ")
       for stem, copies, sites in (("difference", 40, 96), ("difference_ext", 20, 192))},
}
STUDIES = {"original": CASES, "quotient": QUOTIENT}
FUNCTION = re.compile(r"^define [^@\n]*@(\w+)\([^\n]*\{.*?^}", re.M | re.S)


def replicate(text, copies, functions):
    # Only for the known IR in CASES. These functions call intrinsics
    # exclusively, so the bodies can be copied with a fresh external name.
    matches = list(FUNCTION.finditer(text))
    require(len(matches) == functions and text.count("\ndefine ") + text.startswith("define ")
            == functions, "input functions")
    for match in matches:
        require(all(name.startswith("llvm.") for name in
                    re.findall(r"@([\w.]+)", match[0][match[0].index("("):])), "external call")
    extra = [match[0].replace("@" + match[1] + "(", f"@{match[1]}.copy{n}(", 1)
             for n in range(1, copies) for match in matches]
    return text + "\n" + "\n".join(extra) + "\n"


def run_opt(path, strategy, *flags):
    return subprocess.run(["opt", "-load-pass-plugin=" + str(PLUGIN),
                           "-passes=" + strategy, *flags, str(path)],
                          capture_output=True, text=True, check=True)


def prepare(stem, cases=CASES):
    pipeline, copies, functions, sites, pattern = cases[stem]
    source = Path(f"build/{stem}.ll")
    raw = source.read_text()
    marker = r" = fcmp " if pipeline == "as-if-cuts" else pattern
    if pipeline == "as-if-divide-difference":
        marker = r" = fdiv "
        require(raw.count(" = fsub ") == sites, f"{stem} missing difference")
    require(len(re.findall(marker, raw)) == sites, f"{stem} input count")
    bitcode = Path(f"build/cost-{stem}.bc")
    subprocess.run(["opt", "-passes=verify", "-o", bitcode, "-"], text=True, check=True,
                   input=replicate(raw, copies, functions))
    output = run_opt(bitcode, pipeline, "-S", "-verify-each", "-o", "-").stdout
    require(len(re.findall(r"^define ", output, re.M)) == functions * copies, stem)
    require(not re.search(pattern, output), f"{stem} incomplete rewrite")
    return {"source": digest(source.read_bytes()), "bitcode": digest(bitcode.read_bytes()),
            "transformed": digest(output.encode()), "file": str(bitcode),
            "pipeline": pipeline, "copies": copies, "sites": sites, "functions": functions}


def wall(line):
    values = re.findall(r"([0-9]+\.[0-9]+)\s+\(\s*[0-9.]+%\)", line)
    require(values, f"unexpected -time-passes output: {line}")
    return float(values[-1])


def timed(info, control):
    name = "no-op-function" if control else info["pipeline"]
    target = "NoOpFunctionPass" if control else "OddPass" if name == "as-if-odd" else "AsIfPass"
    result = run_opt(info["file"], name, "-disable-output", "-time-passes")
    lines = [s.strip() for s in result.stderr.splitlines() if s.rstrip().endswith(target)]
    require(len(lines) == 1, f"missing or ambiguous {target}: {result.stderr[:800]}")
    wall(lines[0])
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


def measure(out, cpu, study):
    session = Session(out, cpu, [PLUGIN], False)
    m = session.metadata
    m["study"] = study
    cases = STUDIES[study]
    m["opt"] = command("opt", "--version")
    inputs = m["inputs"] = {}
    for name in cases:
        inputs[name] = prepare(name, cases)
        for control in (True, False):
            timed(inputs[name], control)
        session.monitor()
    session.save()
    report = m["pass_observations"] = []
    for stem, arm in orders(cases):
        if os.sched_getaffinity(0) != {cpu}:
            session.reject("lost CPU pin")
        line = timed(inputs[stem], arm == "noop")
        report.append([stem, arm, line])
        session.monitor()
    session.finish()


def show(m):
    host(m)
    cases = STUDIES[m.get("study", "original")]
    require(set(m["inputs"]) == set(cases), "wrong pass fixtures")
    rows = m["pass_observations"]
    require([(k, a) for k, a, _ in rows] == list(orders(cases)), "incomplete sequence")
    for name, (pipeline, copies, functions, sites, _) in cases.items():
        info = m["inputs"][name]
        require((info["pipeline"], info["copies"], info["functions"], info["sites"]) ==
                (pipeline, copies, functions, sites), "unexpected inputs")
        values = {}
        for arm in ("pass", "noop"):
            target = "NoOpFunctionPass" if arm == "noop" else \
                "OddPass" if pipeline == "as-if-odd" else "AsIfPass"
            samples = [wall(line) for k, a, line in rows
                       if (k, a) == (name, arm) and line.endswith(target)]
            require(len(samples) == 30 and min(samples) >= 0, "invalid timings")
            values[arm] = statistics.median(samples)
        us = values["pass"] * 1e6 / copies
        print(f"{name}: {copies} copies, median {1000*values['pass']:.2f} ms "
              f"(noop {1000*values['noop']:.2f} ms); {us:.1f} us/copy, {us/sites:.2f} us/site")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--out", type=Path)
    group.add_argument("--show", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--study", choices=STUDIES)
    args = p.parse_args()
    study = args.study or "original"
    if args.check:
        for name in STUDIES[study]:
            print(name, prepare(name, STUDIES[study]))
        return
    if args.out:
        if args.cpu is None:
            p.error("--out needs --cpu")
        measure(args.out, args.cpu, study)
    path = args.show or args.out / "manifest.json"
    data = path.read_bytes()
    m = json.loads(gzip.decompress(data) if path.suffix == ".gz" else data)
    require(not args.study or args.study == m.get("study", "original"), "unexpected study")
    show(m)


if __name__ == "__main__":
    main()
