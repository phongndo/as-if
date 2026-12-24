"""Keep the runs of the PTX modules on NVIDIA GPUs, and compare them with the tracked sources.

  python3 -B tests/cross/ptx64_record.py                                  check the record
  python3 -B tests/cross/ptx64_record.py --write COMPILE_LOG INDEX PLAN RUN...

A RUN is a folder with the logs of one GPU, *.jsonl, its files of counters, and `found.txt`, the wrong
inputs that `ptx64_lists.py --find` named. The check needs no GPU. It fails if a module or a part of
the test changed after the runs, if the code that ran is not the code that was compiled from the
tracked text, if a function or an input set is missing, if a result differs from the CPU, if a digest
of a binary32 function is not the one of the x86-64 core in ports-full.json, or if a planted defect
that changes results went unnoticed.
"""

import argparse
import hashlib
import json
import re
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVIDENCE = ROOT / "tests/oracle/evidence"
RECORD = EVIDENCE / "ptx64-full.json"
PORTS = EVIDENCE / "ports-full.json"
KIND = re.compile(r"^(UNARY|BINARY|TERNARY)(64|32)\((\w+)\)$", re.MULTILINE)
FUNCTIONS = [m[2] for m in KIND.findall((HERE / "ptx64_functions.inc").read_text())]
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
    verify(record)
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


def verify(record):
    stale = [p for p in SOURCES if record["sources"].get(p) != sha(p)]
    if stale:
        raise ValueError(f"run the test again for {stale}")
    want32 = {m[1]: m[2] for r in json.loads(PORTS.read_text())["x86-64"]["results"]
              if (m := re.fullmatch(r"(\w+) inputs=\d+(?: wrong=0)? scalar=(\w+)", r))}  # fmt: skip
    if len(want32) != 100 or len(FUNCTIONS) != 38:
        raise ValueError("the lists of functions are not complete")
    arches = [r["arch"] for r in record["runs"]]
    if not arches or len({*arches}) != len(arches):
        raise ValueError("no run, or two runs of one architecture")
    texts = {r["ptx"] for r in record["tools"] if "ptx" in r}
    if not {record["sources"][p] for p in SOURCES if p.endswith(".ptx")} <= texts:
        raise ValueError("the tracked text is not what was compiled")
    built = {
        Path(r["command"].split()[-1]).name: r["cubin"]
        for r in record["tools"]
        if "cubin" in r
    }
    for run in record["runs"]:
        where = run["device"]
        if {*run["modules"]} != {"math64", "math32", "cover", *record["defects"]}:
            raise ValueError(f"{where}: a module did not run")
        if any(
            built.get(f"{n}.{run['arch']}.cubin") != h
            for n, h in run["modules"].items()
        ):
            raise ValueError(
                f"{where}: another code ran than the one that was compiled"
            )
        for module in ("math64", "cover"):
            results = run["results"][module]
            if [*results] != FUNCTIONS:
                raise ValueError(f"{where}: {module} lacks a function")
            for name, sets in results.items():
                planned = {
                    k: v["count"] for k, v in record["inputs"][name]["lists"].items()
                }
                if {*planned} != {"edges", "tests"} | (
                    {"listed"} if name not in LACKING else set()
                ):
                    raise ValueError(f"{name}: the inputs are not complete")
                if {k: v["count"] for k, v in sets.items() if k != "random"} != planned:
                    raise ValueError(
                        f"{where}: {name} did not run on all of its inputs"
                    )
                if module == "math64" and sets["random"]["count"] < LEAST:
                    raise ValueError(
                        f"{where}: {name} did not run on 2^30 random inputs"
                    )
                if any(v["wrong_blocks"] for v in sets.values()):
                    raise ValueError(f"{where}: {name} differs from the CPU")
        swept = {m[1]: m[2] for r in run["sweeps"] if (m := SWEEP.fullmatch(r))}
        if swept != want32 or len(run["sweeps"]) != 100:
            raise ValueError(
                f"{where}: a binary32 sweep is missing or has another digest"
            )
        flips = [m for r in run["planted"] if (m := SWEEP.fullmatch(r))]
        if len(flips) != 4 or any(want32[m[1]] == m[2] for m in flips):
            raise ValueError(f"{where}: a wrong last bit went unnoticed")
        for name, defect in record["defects"].items():
            tried = [d for d in run["defects"] if d["module"] == name]
            lines = [m for d in tried if (m := SWEEP.fullmatch(d.get("sweep", "")))]
            seen = any(d.get("wrong_blocks") for d in tried) or any(
                want32[m[1]] != m[2] for m in lines
            )
            if not tried or seen != defect["must_differ"]:
                raise ValueError(
                    f"{where}: the defect {name} was {'seen' if seen else 'not seen'}"
                )
        wrong = {
            (d["module"], d["function"], d["inputs"])
            for d in run["defects"]
            if d.get("wrong_blocks")
        }
        if wrong != {(f["module"], f["function"], f["inputs"]) for f in run["found"]}:
            raise ValueError(f"{where}: no wrong input is named for a wrong digest")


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
    yield change(["tools"], lambda r: [d for d in r if "ptx" not in d])
    for i in range(len(record["runs"])):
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
