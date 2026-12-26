"""AVX-512 atanhf coefficient control. Run from the repository root.

The default invocation checks the archived results against the sources
and NEON witnesses without a compiler or device. --check-driver PATH runs a simd.c executable
on the four complete 16-lane packets, followed by a changed-answer control.
The augmented 252-word stream leaves the historical 188 cases untouched.

--sweep 6 --output build/vector-fault.json builds in isolation from committed
inputs. Six workers expose all four witnesses in vector_sweep.c, which logs
only the first failure per worker.

The sweep compares with candidate.c, ignoring quiet NaN signs and payloads.
The generated sample uses the interval reference. The extra packets use
rational bounds. Source identities and replay cannot authenticate a run.
"""

import argparse
import json
import os
import platform
import re
import subprocess
import tempfile
from datetime import UTC, date, datetime
from fractions import Fraction
from functools import cache
from hashlib import sha256
from pathlib import Path

import regression
from cases import corpus
from ports_run import NEW, OLD
from sweep_record import COMMON, ORACLE, ORACLE_FLAGS, SCALAR, unique
from vector_record import BUILD, SWEEP

RECORD = ORACLE / "evidence/vector-fault.json"
PORTS = ORACLE / "evidence/ports-full.json"
HEADER = Path("kernels/x86_64/math_core_avx512.h")
SELF = ORACLE / "vector_fault.py"
EXTRA = "simd.c vectors.h cases.py ports_run.py check.cpp domain.h reference.h ball.h"
FILES = (
    *COMMON,
    *SWEEP.sources,
    PORTS,
    SELF,
    *(ORACLE / f for f in EXTRA.split()),
    ORACLE / "regression.py",
    ORACLE / "regression.vectors",
    *(ORACLE / "evidence" / f for f in regression.HISTORY),
)
ARMS = ("clean", "edited")
BINARIES = {"oracle", "candidate.o"} | {
    f"{a}/{b}" for a in ARMS for b in ("build/oracle-avx512", "vector-sweep")
}
# Complete ordered oracle --vectors output, including the count.
VECTORS = "bf321cd7e7ea18ffc2dc7462f8f9f35ee05bef6825825c184d50716ac7bf4a79"
HISTORICAL = (
    "binary32 lanes=16\nchecked=188 wrong=0 signaling_outputs=0\n"
    "Historical witnesses=74 panel words=99264 wrong=0 signaling_outputs=0\n"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def change(header):
    require(header.count(OLD) == 1 and NEW not in header, "ambiguous coefficient edit")
    return header.replace(OLD, NEW)


def atanh(word: int) -> int:
    """Round these packets independently in the binade [1/8, 1/4)."""
    x = Fraction(2**23 + (word & 0x7FFFFF), 2**26)
    require((word & 0x7F800000) == 0x3E000000, "unexpected input binade")
    # atanh(x) = x + x^3/3 + ... . Bound the tail by a geometric series.
    lo = sum((x**i / i for i in range(1, 25, 2)), Fraction())
    hi = lo + x**25 / (25 * (1 - x * x))
    m = round(lo * 2**26)
    require(2**23 < m < 2**24 and round(hi * 2**26) == m, "unresolved midpoint")
    return (word & 0x80000000) | 0x3E000000 | (m - 2**23)


def witnesses():
    """Read the NEON diagnostics, independently checking the scalar answers."""
    run = json.loads(PORTS.read_bytes(), object_pairs_hook=unique)["neon"]
    capture = run["capture"]
    [clean] = [row for row in run["results"] if row.startswith("atanhf ")]
    require(
        capture["port"] == "neon"
        and capture["runner"] == digest((ORACLE / "ports_run.py").read_bytes())
        and capture["commands"][-1]
        == ["edit", f"./sweep {capture['threads']} atanhf", 1]
        and re.fullmatch(r"atanhf inputs=4294967296 wrong=0 scalar=[0-9a-f]{16}", clean)
        and run["controls"][-1] == clean.replace("wrong=0", "wrong=4"),
        "NEON coefficient control",
    )
    hits = {}
    for line in capture["diagnostics"][-1]:
        match = re.fullmatch(
            r"atanhf x=([0-9a-f]{8}) vector=([0-9a-f]{8}) scalar=([0-9a-f]{8})", line
        )
        if not match:
            raise ValueError("NEON witness format")
        x, got, want = (int(v, 16) for v in match.groups())
        require(x not in hits and got != want == atanh(x), "NEON witness")
        hits[x] = (got, want)
    require(len({x >> 4 for x in hits}) == len(hits) == 4, "four distinct NEON packets")
    return dict(sorted(hits.items()))


def packets(hits):
    """Keep simd.c's required function order and the four original lane positions."""
    data = (ORACLE / "regression.vectors").read_bytes()
    require(digest(data) == regression.VECTORS, "historical corpus")
    extra = "".join(
        f"atanhf {x:08x} {atanh(x):08x}\n"
        for hit in hits
        for x in range(hit & ~15, (hit & ~15) + 16)
    ).encode()
    i = data.index(b"atanhf ")
    return data[:i] + extra + data[i:].replace(b"end 188\n", b"end 252\n")


def output(status, stdout, stderr=""):
    return {"status": status, "stdout": stdout, "stderr": stderr}


def execute(root, cmd, data=b""):
    p = subprocess.run(cmd, cwd=root, input=data, capture_output=True, check=False)
    return output(p.returncode, p.stdout.decode(), p.stderr.decode())


def sample_result(total, errors):
    details = "".join(
        f"atanhf {x:08x} got={got:08x} want={want:08x}\n"
        for x, (got, want) in errors.items()
    )
    if errors:
        details += f"atanhf wrong={len(errors)}\n"
    summary = f"checked={total} wrong={len(errors)} signaling_outputs=0\n"
    return output(int(bool(errors)), f"binary32 lanes=16\n{details}{summary}")


def check_driver(driver):
    hits = witnesses()
    data = packets(hits)
    cmd = [str(driver.resolve())]
    result = execute(Path("."), cmd, data)
    if result == sample_result(252, hits):
        raise SystemExit(
            "AVX-512 atanhf coefficient fault\n" + result["stdout"].rstrip()
        )
    require(result == sample_result(252, {}), f"unexpected packet result {result}")
    # A driver printing a canned clean summary cannot pass both runs.
    x = next(iter(hits))
    bad, good = hits[x]
    wrong = data.replace(
        f"atanhf {x:08x} {good:08x}".encode(), f"atanhf {x:08x} {bad:08x}".encode()
    )
    negative = execute(Path("."), cmd, wrong)
    require(negative == sample_result(252, {x: (good, bad)}), "missed changed answer")
    print("AVX-512 atanhf packets=4 words=64 wrong=0 planted=1")


# Match tests/oracle/targets.mk, relative to each private build root.
def commands(n, flags):
    cc = [*ORACLE_FLAGS, "-march=x86-64-v4"]
    cxx = ["clang++", "-std=c++20", *ORACLE_FLAGS[2:], str(ORACLE / "check.cpp")]
    history = ["python3", "-BO", str(ORACLE / "regression.py")]
    return {
        "candidate": SCALAR,
        "oracle": [*cxx, "candidate.o", *flags, "-lm", "-o", "oracle"],
        "cases": ["python3", "-B", str(ORACLE / "cases.py")],
        "vectors": ["./oracle", "--vectors"],
        "scalar": ["./oracle", "--dump"],
        "simd": [*cc, str(ORACLE / "simd.c"), "-lm", "-o", "build/oracle-avx512"],
        "driver": BUILD,
        "sample": ["build/oracle-avx512"],
        "historical": [*history, "build/oracle-avx512", "--lanes", "16"],
        "check": ["python3", "-BO", str(SELF), "--check-driver", "build/oracle-avx512"],
        "sweep": ["./vector-sweep", str(n), "atanhf"],
    }


@cache
def sample_inputs():
    return b"".join(corpus(32))


def expected(n, flags, hits):
    inputs = sample_inputs()
    require(
        all(f"atanhf {x:08x}\n".encode() not in inputs for x in hits),
        "witness already sampled",
    )
    first = {}
    scalar = ""
    for x, (got, want) in hits.items():
        # The driver prints only the first failure in each worker's sequence.
        first.setdefault(
            (x >> 16) % n, f"atanhf x={x:08x} vector={got:08x} scalar={want:08x}\n"
        )
        scalar += f"atanhf {x:08x} got={want:08x} want={want:08x} precision=96 match\n"
    scalar += "checked=4 wrong=0 unresolved=0 refined=0 signaling_outputs=0\n"

    def arm(wrong):
        line = (
            f"atanhf avx512 all threads={n} lanes=16 inputs=4294967296 wrong={wrong}\n"
        )
        trial = sample_result(252, hits if wrong else {})
        check = (
            output(1, "", "AVX-512 atanhf coefficient fault\n" + trial["stdout"])
            if wrong
            else output(0, "AVX-512 atanhf packets=4 words=64 wrong=0 planted=1\n")
        )
        return {
            "sample": sample_result(inputs.count(b"\n"), {}),
            "historical": output(0, HISTORICAL),
            "packets": trial,
            "check": check,
            "sweep": output(
                int(bool(wrong)), line, "".join(sorted(first.values())) if wrong else ""
            ),
        }

    return {
        "sources": {str(p): digest(p.read_bytes()) for p in FILES},
        "edit": [
            str(HEADER),
            OLD.decode(),
            NEW.decode(),
            digest(change(HEADER.read_bytes())),
        ],
        "commands": commands(n, flags),
        "inputs": digest(inputs),
        "vectors": VECTORS,
        "sample_atanhf": inputs.count(b"atanhf "),
        "packets": digest(packets(hits)),
        "scalar": output(0, scalar),
        "clean": arm(0),
        "edited": arm(4),
    }


def worker_check(n, hits):
    require(type(n) is int and 1 <= n <= 256, "worker count")
    require(
        len({(x >> 16) % n for x in hits}) == 4,
        "use 6 workers to expose all four witnesses",
    )


def verify(record):
    meta = record["host"]
    n, flags = meta["threads"], meta["flint_flags"]
    keys = "threads revision cpu compiler flint flint_flags date platform"
    require(
        set(meta) == set(keys.split())
        and re.fullmatch("[0-9a-f]{40}", meta["revision"])
        and meta["platform"] == "Linux x86_64"
        and date.fromisoformat(meta["date"]).isoformat() == meta["date"]
        and re.fullmatch(r"clang version [^\n]+", meta["compiler"])
        and re.fullmatch(r"\S.*", meta["cpu"])
        and re.fullmatch(r"\d+\.\d+\.\d+", meta["flint"])
        and isinstance(flags, list)
        and "-lflint" in flags
        and all(re.fullmatch(r"-[IL]/\S+|-l(flint|mpfr|gmp)", f) for f in flags),
        "acquisition metadata",
    )
    binaries = record["binaries"]
    require(
        set(binaries) == BINARIES
        and len(set(binaries.values())) == len(BINARIES)
        and all(re.fullmatch("[0-9a-f]{64}", value) for value in binaries.values()),
        "expected distinct clean and edited binaries",
    )
    hits = witnesses()
    worker_check(n, hits)
    want = expected(n, flags, hits)
    require(record.keys() == want.keys() | {"host", "binaries"}, "record fields")
    for key, value in want.items():
        found = record[key]
        if key == "edited":
            # Preserve raw stderr. The order of different workers is unconstrained.
            sweep = found["sweep"]
            lines = sweep["stderr"].splitlines(keepends=True)
            found = found | {"sweep": sweep | {"stderr": "".join(sorted(lines))}}
        require(
            json.dumps(found, sort_keys=True) == json.dumps(value, sort_keys=True),
            f"unexpected {key}",
        )


def machine(n):
    def read(*cmd):
        return subprocess.check_output(cmd, text=True).strip()

    require(
        platform.system() == "Linux" and platform.machine() == "x86_64",
        "expected Linux x86_64",
    )
    cpu = Path("/proc/cpuinfo").read_text()
    needed = {"avx512f", "avx512bw", "avx512dq", "avx512vl", "avx512cd", "fma"}
    features = re.findall(r"^flags\s*: (.*)$", cpu, re.MULTILINE)
    require(
        features and all(needed <= set(s.split()) for s in features), "need AVX-512"
    )
    return {
        "platform": "Linux x86_64",
        "threads": n,
        "revision": read("git", "rev-parse", "HEAD"),
        "cpu": re.findall(r"^model name\s*: (.*)$", cpu, re.MULTILINE)[0],
        "compiler": read("clang", "--version").splitlines()[0],
        "flint": read("pkg-config", "--modversion", "flint"),
        "flint_flags": read("pkg-config", "--cflags", "--libs", "flint").split(),
        "date": datetime.now(UTC).date().isoformat(),
    }


def materialize(root, files):
    for p, data in files.items():
        (root / p).parent.mkdir(parents=True, exist_ok=True)
        (root / p).write_bytes(data)


def acquire(base, n):
    hits = witnesses()
    worker_check(n, hits)
    host = machine(n)
    plan = commands(n, host["flint_flags"])
    bins = {}
    files = {p: p.read_bytes() for p in FILES}
    for p, data in files.items():
        blob = subprocess.check_output(["git", "show", f"{host['revision']}:{p}"])
        require(data == blob, f"uncommitted input {p}")
    record = {
        "host": host,
        "binaries": bins,
        "commands": plan,
        "sources": {str(p): digest(data) for p, data in files.items()},
    }

    def build(root, name):
        cmd = plan[name]
        subprocess.run(cmd, cwd=root, check=True)
        binary = root / cmd[-1]
        bins[str(binary.relative_to(base))] = digest(binary.read_bytes())

    materialize(base, files)
    build(base, "candidate")
    build(base, "oracle")
    inputs = subprocess.run(plan["cases"], cwd=base, check=True, capture_output=True)
    record["inputs"] = digest(inputs.stdout)
    record["sample_atanhf"] = inputs.stdout.count(b"atanhf ")
    require(
        inputs.stderr == f"input sha256={record['inputs']}\n".encode(),
        "generator digest",
    )
    vectors = subprocess.run(
        plan["vectors"], cwd=base, input=inputs.stdout, capture_output=True, check=True
    )
    record["vectors"] = digest(vectors.stdout)
    require(
        not vectors.stderr and record["vectors"] == VECTORS, "changed interval vectors"
    )
    raw = "".join(f"atanhf {x:08x}\n" for x in hits).encode()
    record["scalar"] = execute(base, plan["scalar"], raw)
    probe = packets(hits)
    record["packets"] = digest(probe)
    for arm in ARMS:
        root = base / arm
        if arm == "edited":
            files[HEADER] = change(files[HEADER])
            record["edit"] = [
                str(HEADER),
                OLD.decode(),
                NEW.decode(),
                digest(files[HEADER]),
            ]
        materialize(root, files)
        (root / "candidate.o").hardlink_to(base / "candidate.o")
        (root / "build").mkdir()
        build(root, "simd")
        build(root, "driver")
        record[arm] = {
            "sample": execute(root, plan["sample"], vectors.stdout),
            "historical": execute(root, plan["historical"]),
            "packets": execute(root, plan["sample"], probe),
            "check": execute(root, plan["check"]),
            "sweep": execute(root, plan["sweep"]),
        }
        print(arm, json.dumps(record[arm]), flush=True)
        require(
            all((root / p).read_bytes() == data for p, data in files.items()),
            "source changed",
        )
    require(
        all(
            digest((base / name).read_bytes()) == value for name, value in bins.items()
        ),
        "binary changed",
    )
    verify(record)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sweep", type=int)
    mode.add_argument("--check-driver", type=Path)
    mode.add_argument("--record", type=Path, default=RECORD)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if (args.sweep is None) != (args.output is None):
        parser.error("--sweep requires --output and vice versa")
    if args.check_driver:
        return check_driver(args.check_driver)
    if args.sweep is None:
        record = json.loads(args.record.read_bytes(), object_pairs_hook=unique)
        verify(record)
    else:
        if args.output.exists():
            parser.error("capture needs a new output path")
        Path("build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir="build", prefix="vector-fault-") as tmp:
            record = acquire(Path(tmp), args.sweep)
            fresh = Path(tmp) / "capture.json"
            fresh.write_text(json.dumps(record, indent=1) + "\n")
            os.link(fresh, args.output)  # Publish whole, never overwrite.
    print(
        f"AVX-512 atanhf sample={record['sample_atanhf']} wrong=0 sweep=4294967296 wrong=4 NEON=4"
    )


if __name__ == "__main__":
    main()
