"""Recount a binary64 test session from every program and every planted edit.

Run from the root. No compiler is needed to read the record. To produce a
new candidate, run under the build lock with --run PATH. Review the diff
before replacing the archive. This checks driver diagnostics. It cannot
establish which individual instructions executed.
"""

import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import UTC, datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tests.kernels.math64 import run

ARCHIVE = Path(__file__).with_name("evidence") / "math64-ci.json"
ROUNDS = {
    "mpfr": [],
    "sanitized": ["--sanitize"],
    "undefined": ["--sanitize", "--defects"],
    "defect": ["--defects"],
    "environments": ["--modes"],
    "modes": ["--modes", "--defects"],
}
DRIVER = ["python3", "-B", "tests/kernels/math64/run.py"]
TARGETS = {
    "oracle-math64": ("mpfr",),
    "oracle-math64-defects": ("defect",),
    "oracle-math64-sanitize": ("sanitized", "undefined"),
    "oracle-math64-modes": ("environments", "modes"),
}
WARNING = "WARNING: AddressSanitizer failed to allocate 0x3fffffffffffff0 bytes"
# From an independent run of the three CI shards. Some edited programs
# stop random tests early or do extra work on a changed branch. Bind
# their observed (wrong, tested) counts to individual edits.
OUTCOMES = {
    "defect": "211491a1909ca948d80764069d1a3ae4318cdf458efbd747878855c62d545dc0",
    "undefined": "0ff1c584a24caaa6a0875c6fa11a536b58b2405da48882c5cdaa67c6556d399f",
}
# Counted directly during the independent leak controls. Their address
# sanitizer callback used to confuse exit with a failure on the last input.
UNFREED = {"atan_side": 100705, "hyper_side": 416776, "ln_side": 764629}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate archive field")
    return fields


def digest(data):
    return hashlib.sha256(data).hexdigest()


def snapshot():
    files = sorted(
        p
        for base in (run.KERNELS, "tests/kernels/math64")
        for p in (ROOT / base).rglob("*")
        if p.suffix in (".h", ".c", ".py")
    )
    return digest(
        "".join(
            f"{digest(p.read_bytes())}  {p.relative_to(ROOT)}\n" for p in files
        ).encode()
    )


def fingerprint(records):
    return digest(json.dumps(sorted(records), separators=(",", ":")).encode())


def line_for(kind, records, totals):
    return f"math64 {kind} {totals} sha256={fingerprint(records)}"


def previous():
    """The earlier two-host table independently fixes the clean domains.

    Its ln_side entry counts six sanitizer edits. The cited source lists
    seven. Do not infer detector attribution or mutant totals from it.
    """
    sizes = {}
    for line in ARCHIVE.with_name("math64-tests.txt").read_text().splitlines():
        row = re.fullmatch(
            r"(\w+) inputs=(\d+) mismatches=0(?: modes=(\d+)x8)? "
            r"defects=\d+ undefined=\d+ in-modes=\d+",
            line,
        )
        if row:
            name, compared, called = row.groups("0")
            require(name not in sizes, f"duplicate historical program {name}")
            sizes[name] = int(compared), int(called)
    require(len(sizes) == 49, "incomplete historical domain")
    return sizes


def check_details(line):
    for match in re.finditer(r"\b(\d+) of (\d+) ", line):
        require(
            0 <= int(match[1]) <= int(match[2]) and int(match[2]), "invalid fraction"
        )


def panel(kind, lines):
    """Read the ordinary comparison and mode tables, including helper tests."""
    modes = kind == "environments"
    names = sorted(p.stem for p in run.HERE.glob("*.c"))
    if modes:
        names = sorted(
            p.stem for p in (ROOT / run.KERNELS).glob("*.h") if run.public(p.stem)
        )
    rows = defaultdict(list)
    uncovered = []
    for line in lines[:-1]:
        if line == WARNING and kind == "sanitized":
            continue
        if "outermost regions in kernels/math64" in line or line.startswith("  "):
            uncovered.append(line)
            continue
        check_details(line)
        name, sep, _ = line.partition(": ")
        require(sep and name in names, f"unexpected {kind} report {line!r}")
        rows[name].append(line)
    require(list(rows) == names, f"wrong {kind} program list")
    if kind == "sanitized":
        require(lines.count(WARNING) == 1, "missing allocation control")
        require(
            uncovered
            == [
                "5 outermost regions in kernels/math64 have no recorded coverage",
                "  atan_side.h:42: n = asif_m64_more(n)",
                "  base.h:44: abort()",
                "  base.h:51: abort()",
                "  rsqrt.h:49: y = asif_m64_rsqrt_search(m)",
                "  trig_core.h:280: 256",
            ],
            "changed coverage gaps",
        )
    else:
        require(not uncovered, f"unexpected coverage for {kind}")
    results = [(0, "\n".join(rows[name])) for name in names]
    counts = run.totals(names, results, modes)
    expected = {
        n: (compared, called if modes else 0)
        for n, (compared, called) in previous().items()
        if not modes or called
    }
    require(counts == expected, f"{kind} comparison domain")
    inputs, calls = map(sum, zip(*counts.values()))
    totals = f"programs={len(counts)} inputs={inputs} calls={8 * calls}"
    require(lines[-1] == line_for(kind, counts.items(), totals), f"{kind} totals")
    details = {
        n: [s for s in lines if not s.endswith(" environments")]
        for n, lines in rows.items()
    }
    return counts, details


def check_edit(kind, item, line, outcomes, *, live=False):
    name, header, wanted, old, new = item
    source = (ROOT / run.KERNELS / header).read_text()
    require(source.count(old) == 1 and old != new, f"invalid edit in {header}")
    change = f" for {old!r} => {new!r}"
    if wanted in ("differ", "guesses", "leak"):
        prefix = f"{name}: found {wanted}{change} ("
        require(line.startswith(prefix) and line.endswith(")"), f"{name} edit")
        report = line[len(prefix) : -1].replace(" / ", "\n")
        require(
            all(r.startswith(f"{name}: ") for r in report.splitlines()),
            f"{name} attribution",
        )
        require(run.observed_failure(name, 1, report, wanted), f"{name} {wanted}")
        result = run.comparisons(name, report)
        if not result:
            raise ValueError(f"{name} missing comparisons")
        outcomes.append((*item, *result))
        return wanted
    if wanted == "uninitialized":
        require(
            line == f"{name}: Clang reports {wanted!r}{change}", "compiler diagnostic"
        )
        return "compiler"
    prefix = f"{name}: found {wanted!r} "
    require(line.startswith(prefix) and line.endswith(change), f"{name} diagnostic")
    where = line[len(prefix) : -len(change)]
    if wanted == "arrays of limbs are not free":
        # The retained run identified the leak with both detectors. Another
        # host can have a working allocation counter without LeakSanitizer.
        allowed = ("LeakSanitizer", "counter only") if live else ("LeakSanitizer",)
        require(
            where
            in {
                f"at exit ({name}: 0 of {previous()[name][0]} inputs differ / "
                f"{name}: {UNFREED[name]} arrays of limbs are not free / {detector})"
                for detector in allowed
            },
            "leak attribution",
        )
        return "counter" if where.endswith("counter only)") else "leak"
    helper = wanted == run.WATCHDOG
    intro = "in helper " if helper else "with last input "
    require(where.startswith(intro), f"{name} context")
    stop = run.STOPPED.fullmatch("stopped at the input " + where[len(intro) :])
    if not stop or not run.valid_context(name, wanted, kind == "modes", stop):
        raise ValueError(f"{name} stopped input")
    return "watchdog" if helper else "runtime"


def controls(kind, lines, *, live=False):
    records = [
        (p.stem, *edit)
        for p in sorted(run.HERE.glob("*.c"), key=lambda p: p.stem)
        for edit in run.defects(p.stem, kind)
    ]
    n = len(records)
    require(n and n == len(set(records)) and len(lines) == n + 1, f"{kind} edit count")
    outcomes = []
    counts = Counter(
        check_edit(kind, edit, line, outcomes, live=live)
        for edit, line in zip(records, lines[:-1], strict=True)
    )
    if kind in OUTCOMES:
        require(fingerprint(outcomes) == OUTCOMES[kind], f"{kind} comparison outcomes")
    else:
        require(not outcomes, f"unexpected comparisons under {kind}")
    require(lines[-1] == line_for(kind, records, f"detected={n}"), f"{kind} inventory")
    return dict(sorted(counts.items()))


def check_live(target, lines):
    """Bind a Make trace to the actual ordered responses of the workers.

    The driver's digest identifies its requested mutations. Recheck the
    returned edits, their detector, and their numerical outcomes separately.
    Keep indentation for coverage annotations and remove only ASan's PID.
    """
    reports = {}
    remaining = iter(lines)
    for kind in TARGETS[target]:
        args = ROUNDS[kind]
        require(next(remaining, None) == " ".join(DRIVER + args), f"{kind} command")
        data = []
        for line in remaining:
            data.append(re.sub(r"^==\d+==(?=WARNING:)", "", line))
            if line.startswith("math64 "):
                break
        else:
            raise ValueError(f"incomplete {kind} transcript")
        if "--defects" in args:
            reports[kind] = controls(kind, data, live=True)
        else:
            reports[kind], _ = panel(kind, data)
    require(next(remaining, None) is None, f"trailing output from {target}")
    return reports


def options():
    return {
        "clang": run.FLAGS,
        "arch": ["-mfma"],
        "sanitize": run.SANITIZE,
        "modes": run.MODES,
        "clean_sanitizer_coverage": run.COVERAGE,
        "runtime": run.OPTIONS,
        "libraries": ["-lmpfr", "-lgmp", "-lm"],
    }


def verify(record):
    require(
        set(record)
        == {"host", "base", "sources", "started", "finished", "options", "runs"},
        "unknown fields",
    )
    require(record["sources"] == snapshot(), "math64 sources changed")
    require(record["options"] == options(), "unexpected compiler or runtime options")
    require(re.fullmatch("[0-9a-f]{40}", record["base"]), "base revision")
    start = datetime.fromisoformat(record["started"])
    end = datetime.fromisoformat(record["finished"])
    require(start.tzinfo == end.tzinfo == UTC and start < end, "timestamps")
    host = record["host"]
    require(
        host.keys() == {"machine", "workers", "clang", "mpfr", "cpu", "kernel"}
        and host["machine"] == "x86_64"
        and type(host["workers"]) is int
        and host["workers"] == 4
        and host["clang"] == "clang version 23.1.5"
        and host["mpfr"] == "4.2.2"
        and host["cpu"] == "AMD Ryzen 9 9950X 16-Core Processor"
        and host["kernel"] == "6.18.67",
        "unexpected host",
    )
    runs = record["runs"]
    require(list(runs) == list(ROUNDS), "incomplete panels")
    counts = {}
    reports = {}
    for kind, args in ROUNDS.items():
        command, *lines = runs[kind]
        require(command == " ".join(DRIVER + args) and lines, f"command for {kind}")
        if "--defects" in args:
            counts[kind] = controls(kind, lines)
        else:
            counts[kind], reports[kind] = panel(kind, lines)
    for kind in ("sanitized", "environments"):
        for name, report in reports[kind].items():
            require(reports["mpfr"][name] == report, f"{name} different {kind} results")
    return counts


def output(*cmd):
    """Preserve the failing program reports, including a partial panel."""
    result = subprocess.run(cmd, stdout=subprocess.PIPE, text=True, check=False)
    if result.returncode:
        print(result.stdout, end="", file=sys.stderr)
        result.check_returncode()
    return result.stdout.strip()


def collect():
    host = {
        "kernel": platform.release(),
        "machine": platform.machine(),
        "cpu": next(
            line.split(":", 1)[1].strip()
            for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("model name")
        ),
        "clang": output("clang", "--version").splitlines()[0],
        "mpfr": output("pkg-config", "--modversion", "mpfr"),
        "workers": min(4, os.cpu_count() or 1),
    }
    record = {
        "host": host,
        "base": output("git", "rev-parse", "HEAD"),
        "sources": snapshot(),
        "options": options(),
        "started": datetime.now(UTC).isoformat(),
        "runs": {},
    }
    require(
        [arg for arg in run.mpfr() if arg.startswith("-l")] == ["-lmpfr", "-lgmp"],
        "unexpected MPFR link flags",
    )
    for kind, args in ROUNDS.items():
        cmd = DRIVER + args
        print(" ".join(cmd), flush=True)
        lines = output(*cmd).splitlines()
        record["runs"][kind] = [
            " ".join(cmd),
            *[re.sub(r"^==\d+==(?=WARNING:)", "", s) for s in lines],
        ]
    record["finished"] = datetime.now(UTC).isoformat()
    require(record["sources"] == snapshot(), "sources changed during collection")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, metavar="PATH")
    target = parser.parse_args().run
    if target:
        if target.resolve() == ARCHIVE.resolve() or target.exists():
            parser.error("record to a new candidate path and review the difference")
        record = collect()
        # Preserve the candidate for investigation even if calibration differs.
        with target.open("x") as f:
            json.dump(record, f, indent=2)
            f.write("\n")
    else:
        record = json.loads(ARCHIVE.read_bytes(), object_pairs_hook=unique)
    counts = verify(record)
    for kind, args in ROUNDS.items():
        if "--defects" in args:
            print(f"math64 archive {kind} {counts[kind]}")
        else:
            print("math64 archive", record["runs"][kind][-1].split(" sha256=")[0])
    print("Verified math64 archive", digest((target or ARCHIVE).read_bytes()))


if __name__ == "__main__":
    main()
