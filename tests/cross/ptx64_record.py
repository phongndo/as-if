"""Keep the runs of the PTX modules on NVIDIA GPUs, and compare them with the tracked sources.

  python3 -B tests/cross/ptx64_record.py                                  check the record
  python3 -B tests/cross/ptx64_record.py --write COMPILE_LOG INDEX PLAN RUN...

A RUN is a folder with the logs of one GPU, *.jsonl, its files of counters, and `found.txt`, the wrong
inputs that `ptx64_lists.py --find` named. The check needs no GPU. It fails if a module or a part of
the test changed after the runs, if the code that ran is not the code that was compiled from the
tracked text, if a function or an input set is missing, if a result differs from the CPU, if a digest
of a binary32 function is not the one of the x86-64 core in ports-full.json, or if a planted defect
that changes results went unnoticed. Checks use the logged block digests and mismatch counts. Multiple
errors can cancel. The objects and native code are not archived, so the build check compares the
recorded commands, PTX hashes and loaded module hashes. A new run can be recorded for one architecture.
Checking the published result without --write requires all five builds and the T4 run in docs/ptx.md.
"""

import argparse
import functools
import hashlib
import json
import re
import struct
import sys
from collections import Counter
from pathlib import Path

from ptx64_bundle import DEFECTS, PLANTED, plant
from ptx64_cover import instrument
from ptx64_lists import FUNCTIONS as SIGNATURES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVIDENCE = ROOT / "tests/oracle/evidence"
RECORD = EVIDENCE / "ptx64-full.json"
PORTS = EVIDENCE / "ports-full.json"
FUNCTIONS = list(SIGNATURES)
TARGETS = {"sm_75", "sm_80", "sm_89", "sm_90", "sm_120"}
CONTROL_ROWS = 1 << 26
LACKING = {"fmod", "fmodf", "fma", "fmaf"}  # CORE-MATH has no list for these.
SWEEP = re.compile(r"(\w+) inputs=4294967296 scalar=([0-9a-f]{16})")
LEAST = 1 << 30
SOURCES = [
    *(f"kernels/ptx/{n}.ptx" for n in ("math64/library", "math64/memory", "math32/library")),
    *(f"tests/cross/ptx64_{n}" for n in (
        "bundle.py", "calls.h", "cover.py", "device.py", "dump.c", "functions.inc", "inputs.h",
        "kernels.c", "lists.py", "reference.c")),
]  # fmt: skip


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def rows(path):
    found = [json.loads(line) for line in Path(path).read_text().splitlines()]
    if found[-1] != {"done": True}:
        sys.exit(f"{path} is not complete")
    return found[:-1]


def write(compile_log, index_file, plan_file, runs):
    index, plan = (
        json.loads(Path(index_file).read_text()),
        json.loads(Path(plan_file).read_text()),
    )
    blocks = plan["counters"]
    record = {
        "revision": plan["revision"], "sources": {p: sha(p) for p in SOURCES},
        "reference": {k: v for k, v in index.items() if k != "functions"},
        "inputs": index["functions"],
        "defects": {n: {"change": m["defect"], "must_differ": m["must_differ"]}
                    for n, m in plan["modules"].items() if "defect" in m},
        "tools": rows(compile_log), "runs": [],
    }  # fmt: skip
    for folder in map(Path, runs):
        log = [r for path in sorted(folder.glob("*.jsonl")) for r in rows(path)]
        [device, *same] = [r for r in log if "device" in r]
        if any(r != device for r in same):
            sys.exit(f"{folder} has the logs of two machines")
        results, sweeps, planted, defects = {}, [], [], []
        run = {**device, "modules": {r["module"]: r["cubin"] for r in log if "cubin" in r},
               "results": results, "sweeps": sweeps, "planted": planted, "defects": defects}  # fmt: skip
        for r in log:
            if "function" in r:
                short = {
                    k: r[k] for k in ("count", "wrong_blocks", "digest", "seconds")
                }
                if r["module"] in ("math64", "cover"):
                    results.setdefault(r["module"], {}).setdefault(r["function"], {})[
                        r["inputs"]
                    ] = short
                else:
                    defects.append(
                        {
                            k: r[k]
                            for k in (
                                "module",
                                "function",
                                "inputs",
                                "count",
                                "wrong_blocks",
                            )
                        }
                    )
            elif "sweep" in r and r["module"] == "math32":
                (planted if r["planted"] else sweeps).append(r["sweep"])
            elif "sweep" in r:
                defects.append({"module": r["module"], "sweep": r["sweep"]})
        total, calls = [0] * len(blocks), {}
        for name in FUNCTIONS:
            [file] = folder.glob(f"cover.{name}.*.counts")
            counts = struct.unpack(f"<{len(blocks)}Q", file.read_bytes())
            total = [a + b for a, b in zip(total, counts, strict=True)]
            entry = {
                f: c
                for (f, block), c in zip(blocks, counts, strict=True)
                if block == "bb.0"
            }
            calls[name] = {
                "exact": exact(entry),
                "allocations": entry.get("asif_m64_limbs", 0),
            }
        run["calls"] = calls
        run["found"] = [
            json.loads(line) for line in (folder / "found.txt").read_text().splitlines()
        ]
        run["idle"] = [
            f"{f} {b}" for (f, b), c in zip(blocks, total, strict=True) if not c
        ]
        run["blocks"] = len(blocks)
        record["runs"].append(run)
    verify(record, complete=False)
    RECORD.write_text(json.dumps(record, indent=1) + "\n")


def exact(entry):
    """The calls of the steps that decide what the fast path left open."""
    names = ("asif_m64_power_hard", "asif_m64_sine_hard", "asif_m64_dd_code", "asif_m64_ln_side",
             "asif_m64_hyper_above", "asif_m64_trig_above", "asif_m64_sinpi_above", "asif_m64_tan_above",
             "asif_m64_tanpi_above", "asif_m64_atan2_above", "asif_m64_atanpi_above", "asif_m64_pow_tie",
             "asif_m64_powf_tie", "asif_m64_cbrt_search", "asif_m64_rsqrt_search", "asif_m64_hypot_search")  # fmt: skip
    missing = [n for n in names if n not in entry]
    if missing:
        sys.exit(f"no function {missing}")
    return {n.removeprefix("asif_m64_"): entry[n] for n in names if entry[n]}


@functools.cache
def bundle():
    """Regenerate the tracked and instrumented PTX and every planted defect, without Clang."""
    texts: dict[str, str] = {
        name.replace("/", "-"): (ROOT / f"kernels/ptx/{name}.ptx").read_text()
        for name in ("math32/library", "math64/library", "math64/memory")
    }
    texts["cover64"], blocks = instrument(texts["math64-library"])
    rest = {"math64": ["math64-memory", "kernels64"], "math32": ["kernels32"]}
    links = {n: [n + "-library", *parts] for n, parts in rest.items()}
    links["cover"] = ["cover64", *rest["math64"]]
    defects = {}
    for label, module, where, old, new, _, must in DEFECTS:
        name = "defect-" + label
        texts[name] = plant(texts[module.replace("/", "-")], where, old, new)
        links[name] = [name, *rest[module.split("/")[0]]]
        defects[name] = {
            "change": f"{where}: {old!r} => {new!r}".replace("\\t", " "),
            "must_differ": must,
        }
    hashes = {n: hashlib.sha256(t.encode()).hexdigest() for n, t in texts.items()}
    return hashes, links, defects, {f"{f} {b}" for f, b in blocks}


def builds(record, complete):
    """Check the compile and link records for each target. Objects and cubins are not archived."""
    texts, links, defects, _ = bundle()
    if record["defects"] != defects:
        raise ValueError("the defect plan changed")
    commands = {}
    arches = set()
    for row in record["tools"]:
        if "command" not in row:
            continue
        command = row["command"]
        target = re.search(r" -arch=(sm_\w+) ", command)
        if not target or command in commands:
            raise ValueError(f"unknown or repeated command: {command}")
        arches.add(target[1])
        commands[command] = row
    if complete and (missing := TARGETS - arches):
        raise ValueError(f"missing builds: {sorted(missing)}")
    # The two wrapper modules come from Clang. The log only lets us check
    # that the same wrapper text was used across architectures.
    hashes, built = dict(texts), {}
    for arch in arches:
        for source in {part for parts in links.values() for part in parts}:
            command = f"ptxas -arch={arch} -c {source}.ptx -o {source}.{arch}.o"
            row = commands.pop(command, {})
            digest = row.get("ptx", "")
            if (
                not re.fullmatch(r"[0-9a-f]{64}", digest)
                or digest != hashes.setdefault(source, digest)
                or not re.fullmatch(r"[0-9a-f]{64}", row.get("object", ""))
            ):
                raise ValueError(f"missing or different PTX build: {command}")
        for name, parts in links.items():
            objects = " ".join(f"{part}.{arch}.o" for part in parts)
            command = f"nvlink -arch={arch} {objects} -o {name}.{arch}.cubin"
            digest = commands.pop(command, {}).get("cubin", "")
            if not re.fullmatch(r"[0-9a-f]{64}", digest):
                raise ValueError(f"missing link: {command}")
            built.setdefault(arch, {})[name] = digest
    if commands:
        raise ValueError(f"unexpected command: {next(iter(commands))}")
    return built


def coverage(run):
    """The list of counters is reproducible. The raw counts are not archived."""
    _, _, _, blocks = bundle()
    idle = set(run["idle"])
    if (
        run["blocks"] != len(blocks)
        or len(idle) != len(run["idle"])
        or not idle < blocks
    ):
        raise ValueError("inconsistent coverage counters")
    if set(run["calls"]) != set(FUNCTIONS):
        raise ValueError("missing coverage results")
    for name, calls in run["calls"].items():
        counts = [calls["allocations"], *calls["exact"].values()]
        if any(type(n) is not int or n < 0 for n in counts):
            raise ValueError(f"{name}: invalid call counts")


def controls(run, want32, complete):
    flips = [m for row in run["planted"] if (m := SWEEP.fullmatch(row))]
    if (
        len(run["planted"]) != len(PLANTED)
        or len(set(run["planted"])) != len(PLANTED)
        or Counter(m[1] for m in flips) != Counter(n for n, _ in PLANTED)
        or any(want32[m[1]] == m[2] for m in flips)
    ):
        raise ValueError("missing or undetected bit flips")

    # A single differing digest for a module does not tell us which inputs
    # exposed it. Require all trials, including those where the carry fault
    # went undetected, and a witness for every mismatching set.
    trials, sweeps = {}, {}
    for row in run["defects"]:
        if "sweep" in row:
            key, table = row["module"], sweeps
        else:
            key, table = (row["module"], row["function"], row["inputs"]), trials
        if key in table:
            raise ValueError(f"duplicate control: {key}")
        table[key] = row
    minimum = CONTROL_ROWS if complete else 1 << 20
    wrong = {}
    for label, module, _, _, _, functions, must in DEFECTS:
        name = "defect-" + label
        seen = False
        for func in functions:
            if module == "math32/library":
                m = SWEEP.fullmatch(sweeps.pop(name, {}).get("sweep", ""))
                if not m or m[1] != func:
                    raise ValueError(f"{name}: missing sweep of {func}")
                seen = m[2] != want32[func]
                continue
            for kind, original in run["results"]["math64"][func].items():
                key = name, func, kind
                trial = trials.pop(key, None)
                if not trial:
                    raise ValueError(f"missing trial: {key}")
                count, bad = trial["count"], trial["wrong_blocks"]
                random = kind == "random"
                size = (1 << 20) if random else 1024
                if (
                    (
                        random
                        and (
                            count < minimum or count % size or count > original["count"]
                        )
                    )
                    or (not random and count != original["count"])
                    or not 0 <= bad <= (count + size - 1) // size
                ):
                    raise ValueError(f"invalid trial counts: {key}")
                if bad:
                    wrong[key] = count, size
                    seen = True
                if complete and run["arch"] == "sm_75":
                    detected = must
                    if label == "carry":
                        detected = func in {"exp", "log"} and kind in {
                            "tests",
                            "listed",
                        }
                    if bool(bad) != detected:
                        raise ValueError(f"changed T4 control outcome: {key}")
        if seen != must:
            raise ValueError(f"{name}: unexpected control outcome")
    if trials or sweeps:
        raise ValueError("unexpected controls")
    witnesses(run["found"], wrong)


def witnesses(found, wrong):
    """Check the reported counterexamples, including bounds within the last partial block."""
    for row in found:
        key = row["module"], row["function"], row["inputs"]
        if key not in wrong:
            raise ValueError(f"unexpected witness: {key}")
        count, size = wrong.pop(key)
        arity, bits = SIGNATURES[row["function"]]
        remaining = min(size, count - row["block"] * size)
        words = [*row["arguments"], row["cpu"], row["device"]]
        if (
            len(row["arguments"]) != arity
            or any(
                not re.fullmatch(r"[0-9a-f]{16}", w) or int(w, 16) >= 1 << bits
                for w in words
            )
            or row["cpu"] == row["device"]
            or not 0 <= row["block"] * size < count
            or not 0 <= row["row"] < remaining
            or not 0 < row["wrong"] <= remaining
        ):
            raise ValueError(f"invalid mismatch witness: {key}")
    if wrong:
        raise ValueError(f"missing witness: {next(iter(wrong))}")


def samples(record, run, controls_minimum):
    """Both versions need the same lists. Random inputs may use different prefix lengths."""
    where = run["device"]
    for module in ("math64", "cover"):
        results = run["results"][module]
        if [*results] != FUNCTIONS:
            raise ValueError(f"{where}: {module} lacks a function")
        for name, sets in results.items():
            inputs = record["inputs"][name]
            if (inputs["arguments"], inputs["bits"]) != SIGNATURES[name]:
                raise ValueError(f"{name}: invalid input signature")
            planned = {k: v["count"] for k, v in inputs["lists"].items()}
            if set(planned) != {"edges", "tests"} | (
                {"listed"} if name not in LACKING else set()
            ) or any(n <= 0 for n in planned.values()):
                raise ValueError(f"{name}: the inputs are not complete")
            if {k: v["count"] for k, v in sets.items() if k != "random"} != planned:
                raise ValueError(f"{where}: {name} did not run on all of its inputs")
            random = sets.get("random", {}).get("count", 0)
            minimum = LEAST if module == "math64" else controls_minimum
            if (
                random < minimum
                or random % (1 << 20)
                or random > record["reference"]["blocks"] << 20
            ):
                raise ValueError(f"{where}: {module} {name} invalid random count")
            for kind, result in sets.items():
                original = run["results"]["math64"][name][kind]
                if result["wrong_blocks"] or not re.fullmatch(
                    r"[0-9a-f]{16}", result.get("digest", "")
                ):
                    raise ValueError(
                        f"{where}: {name} missing or wrong block comparison"
                    )
                if (
                    result["count"] == original["count"]
                    and result["digest"] != original["digest"]
                ):
                    raise ValueError(
                        f"{where}: {name} has inconsistent reference digests"
                    )


def verify(record, *, complete=True):
    stale = [p for p in SOURCES if record["sources"].get(p) != sha(p)]
    if stale:
        raise ValueError(f"run the test again for {stale}")
    reference = json.loads(PORTS.read_text())["x86-64"]["results"]
    want32 = {m[1]: m[2] for row in reference
              if (m := re.fullmatch(r"(\w+) inputs=4294967296 wrong=0 scalar=([0-9a-f]{16})", row))}  # fmt: skip
    if len(want32) != 100 or len(reference) != 100 or len(FUNCTIONS) != 38:
        raise ValueError("the lists of functions are not complete")
    arches = [r["arch"] for r in record["runs"]]
    if not arches or len({*arches}) != len(arches):
        raise ValueError("no run, or two runs of one architecture")
    if complete and not any(
        r["arch"] == "sm_75" and r["device"] == "Tesla T4" for r in record["runs"]
    ):
        raise ValueError("missing Tesla T4 run")
    built = builds(record, complete)
    for run in record["runs"]:
        where = run["device"]
        if built.get(run["arch"]) != run["modules"]:
            raise ValueError(
                f"{where}: missing module or code different from the build"
            )
        coverage(run)
        samples(record, run, CONTROL_ROWS if complete else 1 << 20)
        swept = {m[1]: m[2] for r in run["sweeps"] if (m := SWEEP.fullmatch(r))}
        if swept != want32 or len(run["sweeps"]) != 100:
            raise ValueError(
                f"{where}: a binary32 sweep is missing or has another digest"
            )
        controls(run, want32, complete)


def rejects(record):
    try:
        verify(record)
    except ValueError:
        return True
    return False


def corrupted(record):
    """Copies of the record with one thing wrong."""

    def change(path, value):
        copy = json.loads(json.dumps(record))
        place = copy
        for key in path[:-1]:
            place = place[key]
        place[path[-1]] = value(place[path[-1]]) if callable(value) else value
        return copy

    for path in SOURCES:
        yield change(["sources", path], "0" * 64)
    yield change(["runs"], [])
    yield change(["defects", "defect-carry", "must_differ"], False)
    yield change(["tools"], lambda r: [d for d in r if "ptx" not in d])
    yield change(
        ["tools"],
        lambda rows: [r for r in rows if "sm_120" not in r.get("command", "")],
    )
    for i, row in enumerate(record["tools"]):
        command = row.get("command", "")
        if command.endswith(("-o math64-library.sm_75.o", "-o defect-carry.sm_75.o")):
            yield change(["tools", i, "ptx"], "0" * 64)
        if command.endswith("-o math64.sm_75.cubin"):
            yield change(
                ["tools", i, "command"],
                command.replace("math64-library.", "defect-floor."),
            )
    for i, run in enumerate(record["runs"]):
        yield change(["runs", i, "calls"], {})
        yield change(["runs", i, "idle"], ["outside of the text"])
        if run["arch"] == "sm_75":
            yield change(["runs", i, "device"], "unknown")
        yield change(["runs", i, "blocks"], 0)
        yield change(["runs", i, "planted"], lambda rows: rows[:1] * 4)
        yield change(["runs", i, "found", 0, "cpu"], run["found"][0]["device"])
        yield change(["runs", i, "found", 0, "row"], 1 << 20)
        yield change(
            ["runs", i, "results", "cover", "exp"],
            lambda sets: {k: v for k, v in sets.items() if k != "random"},
        )
        yield change(
            ["runs", i, "results", "cover", "exp", "tests", "digest"], "0" * 16
        )
        yield change(
            ["runs", i, "defects"],
            lambda rows: [
                r
                for r in rows
                if r["module"] != "defect-carry" or r["function"] != "sin"
            ],
        )
        yield change(
            ["runs", i, "defects"],
            lambda rows: [
                r | {"count": 0} if r.get("inputs") == "random" else r for r in rows
            ],
        )
        yield change(
            ["runs", i, "results", "math64", "exp", "random", "wrong_blocks"], 1
        )
        yield change(
            ["runs", i, "results", "math64", "sin", "tests", "count"], lambda n: n - 1
        )
        yield change(
            ["runs", i, "results", "math64", "pow", "random", "count"], lambda n: n - 1
        )
        yield change(
            ["runs", i, "results", "math64"],
            lambda r: {k: v for k, v in r.items() if k != "tan"},
        )
        yield change(["runs", i, "sweeps"], lambda r: r[1:])
        yield change(
            ["runs", i, "sweeps", 0], lambda r: r[:-1] + ("0" if r[-1] != "0" else "1")
        )
        yield change(["runs", i, "planted"], lambda r: r[1:])
        yield change(["runs", i, "found"], lambda r: r[1:])
        yield change(["runs", i, "modules", "math64"], "0" * 64)
        yield change(["runs", i, "defects"], lambda r: r[1:] if len(r) < 2 else [
            d | {"wrong_blocks": 0} if "wrong_blocks" in d else d for d in r])  # fmt: skip


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--write", nargs="+", metavar="FILE")
    given = parser.parse_args().write
    if given:
        write(given[0], given[1], given[2], given[3:])
        print(
            "Recorded the supplied runs. Run without --write to check the complete archive."
        )
        return
    record = json.loads(RECORD.read_text())
    verify(record)
    wrong = [i for i, r in enumerate(corrupted(record)) if not rejects(r)]
    if wrong:
        sys.exit(f"the check accepted corrupt records: {wrong}")
    for run in record["runs"]:
        count = sum(
            v["count"]
            for sets in run["results"]["math64"].values()
            for v in sets.values()
        )
        print(f"{run['device']} {run['arch']}: 38 functions on {count} inputs, 100 on all 2^32 words, "
              f"{run['blocks'] - len(run['idle'])} of {run['blocks']} blocks ran")  # fmt: skip
    built = {
        m[1]
        for r in record["tools"]
        if (m := re.search(r"-arch=(\w+)", r.get("command", "")))
    }
    print(
        "compiled, but not run:", *sorted(built - {r["arch"] for r in record["runs"]})
    )


if __name__ == "__main__":
    main()
