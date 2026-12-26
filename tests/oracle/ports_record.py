"""Tie the exhaustive runs on other processors to the ledger-checked scalar core.

Every driver runs all 100 functions on all 2^32 inputs and prints a digest of
the result words, described in neon_sweep.c. We compare the 64-bit digests
with the x86-64 scalar core, counting quiet NaNs as one. Multiple errors can
cancel. The NEON driver hashes the Arm scalar results and separately compares
every vector lane with them. This reader needs no device.

    python3 -B tests/oracle/ports_record.py --collect DIR/capture.json
    python3 -B tests/oracle/ports_record.py --cuda DATE REVISION

Point --record at a fresh file for a new series. Put a CUDA math-core
bundle transcript beside it in ports-cuda.txt. --write accepts plain
logs for local comparisons. The tracked series requires full captures.

Start with x86-64, then add neon, metal and cuda in any order. Each port
needs a planted error that changes a digest. For NEON also plant a vector
error that leaves the scalar digest intact. Run without --write to verify
the complete record.
"""

import argparse
import hashlib
import json
import re
from datetime import UTC, datetime
from pathlib import Path

import ports_run
from cases import FUNCTIONS
from ports_run import SOURCES, sha

HERE = Path("tests/oracle")
RECORD = HERE / "evidence/ports-full.json"
ROW = re.compile(r"(\w+) inputs=4294967296(?: wrong=(\d+))? scalar=([0-9a-f]{16})")


def parse_row(port, row):
    match = ROW.fullmatch(row)
    # Only neon_sweep.c (including its x86-64 build) reports a lane counter.
    cpu = port in {"neon", "x86-64"}
    if not match or (match[2] is not None) != cpu or match[1] not in FUNCTIONS:
        raise ValueError(f"{port}: invalid sweep row: {row}")
    return match[1], int(match[2] or 0), match[3]


def digests(port, rows):
    found = [parse_row(port, row) for row in rows]
    if [name for name, _, _ in found] != FUNCTIONS:
        raise ValueError("not one complete row for each function")
    if any(wrong for _, wrong, _ in found):
        raise ValueError("a run reports wrong results")
    if len({digest for _, _, digest in found}) != len(found):
        raise ValueError("two functions share a digest")
    return {name: digest for name, _, digest in found}


def mix(z):
    """The unsigned finalizer in the C, Metal and CUDA reductions."""
    mask = (1 << 64) - 1
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9 & mask
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB & mask
    return z ^ (z >> 31)


def faults(port, reference):
    """Predict the full 64-bit change from a single replaced summand."""

    def scalar(name, x, clean, bad=None):
        if bad is None:
            bad = clean ^ 1
        total = int(reference[name], 16)
        delta = mix((x << 32) | bad) - mix((x << 32) | clean)
        signaling = 0x7F800000 < (bad & 0x7FFFFFFF) < 0x7FC00000
        return (
            name,
            int(port == "neon" or (port == "x86-64" and signaling)),
            f"{(total + delta) % (1 << 64):016x}",
        )

    if port == "neon":
        # These two faults affect only a vector lane.
        for name in ("softsignf", "erfinvf"):
            yield name, 1, reference[name]
    else:
        yield scalar("softsignf", 0x3F800000, 0x3F000000)
    if port != "x86-64":
        yield scalar("softsignf", 0x80000000, 0x80000000)
    if port in {"metal", "cuda"}:
        # lgamma(2^-149) rounds to 0x42ce8ed0 in the scalar sweep.
        yield scalar("lgammaf", 1, 0x42CE8ED0)
    yield scalar("eluf", 0x7F800000, 0x7F800000)
    if port in {"x86-64", "neon"}:
        yield scalar("softsignf", 0x7F800001, 0x7FC00000, 0x7F800001)
    # Historical coefficient edit. The NEON change leaves the scalar
    # digest intact. The GPU digest is an observed regression value.
    if port == "neon":
        yield "atanhf", 4, reference["atanhf"]
    if port in {"metal", "cuda"}:
        yield "atanhf", 0, "05e7cb9b49ccc589"


def validate_capture(port, run):
    meta = run["capture"]
    if meta.keys() != {
        "port",
        "revision",
        "start",
        "end",
        "runner",
        "commands",
        "threads",
        "binaries",
        "diagnostics",
    }:
        raise ValueError("wrong capture fields")
    if (
        meta["port"] != port
        or not re.fullmatch(r"[a-f0-9]{40}", meta["revision"])
        or meta["runner"] != sha(ports_run.HERE)
    ):
        raise ValueError("wrong capture identity")
    times = []
    for key in ("start", "end"):
        t = datetime.fromisoformat(meta[key])
        if t.tzinfo != UTC or t.isoformat(timespec="microseconds") != meta[key]:
            raise ValueError("expected a canonical UTC timestamp")
        times.append(t)
    if times[0] >= times[1] or times[0].date().isoformat() != run["date"]:
        raise ValueError("wrong sweep dates")
    n = meta["threads"]
    if type(n) is not int or not 1 <= n <= 256:
        raise ValueError("invalid worker count")
    expected = [list(row) for row in ports_run.commands(port, n)]
    if json.dumps(expected) != json.dumps(meta["commands"]):
        raise ValueError("changed sweep commands or exit codes")
    binaries = {d + "/" + cmd.split()[-1] for d, cmd, _ in expected if " -o " in cmd}
    if meta["binaries"].keys() != binaries or any(
        not re.fullmatch("[0-9a-f]{64}", x) for x in meta["binaries"].values()
    ):
        raise ValueError("wrong sweep binaries")
    for (_, cmd, rc), messages in zip(expected, meta["diagnostics"], strict=True):
        if port == "metal" and " -o " not in cmd:
            if len(messages) != 1 or not messages[0].startswith("Metal device="):
                raise ValueError("missing Metal runtime")
        elif rc == 1:
            name = cmd.split()[2]
            if not messages or any(
                not re.fullmatch(
                    name + r" x=[0-9a-f]{8} vector=[0-9a-f]{8} scalar=[0-9a-f]{8}", s
                )
                for s in messages
            ):
                raise ValueError("missing fault witness")
            if " signal " in cmd and messages != [
                "softsignf x=7f800001 vector=7f800001 scalar=7f800001"
            ]:
                raise ValueError("missing identical signaling failure")
        elif messages:
            raise ValueError("unexpected diagnostics")


def cuda_run(data, date, revision):
    """Read one complete math-core bundle, including the fault commands."""
    lines = data.decode("ascii").splitlines()
    if len(lines) != 122 or not data.endswith(b"\n") or b"\r" in data:
        raise ValueError("CUDA transcript shape")
    sources = {name: sha(name) for name in SOURCES["cuda"]}
    uploaded = json.loads(lines[0].removeprefix("ASIF "))
    driver = lines[4].removeprefix("device ")
    compiler = lines[6].removeprefix("compiler ")
    if (
        not re.fullmatch(r"[0-9a-f]{40}", revision)
        or uploaded != sources
        or lines[0] != "ASIF " + json.dumps(uploaded)
        or not lines[1].startswith("host ")
        or lines[2] not in {"host avx512f True", "host avx512f False"}
        or lines[3]
        != "+ nvidia-smi --query-gpu=name,compute_cap,driver_version --format=csv,noheader"
        or not re.fullmatch(r"device Tesla T4, 7\.5, [0-9.]+", lines[4])
        or lines[5] != "+ nvcc --version"
        or not lines[6].startswith("compiler Build cuda_")
        or lines[7]
        != "compile nvcc -std=c++17 -O3 --fmad=false --ftz=false --prec-div=true --prec-sqrt=true -arch=sm_75 math_core.cu -o math_core"
        or not re.fullmatch(r"compiled in [0-9]+ s", lines[8])
        or not re.fullmatch(r"swept in [0-9]+ s", lines[109])
        or lines[110] != "controls"
        or lines[111:-1:2]
        != [
            "+ ./math_core softsignf 3f800000",
            "+ ./math_core softsignf 80000000",
            "+ ./math_core lgammaf 00000001",
            "+ ./math_core eluf 7f800000",
            "+ planted/math_core atanhf",
        ]
        or lines[-1] != "ASIF END math_core.py"
    ):
        raise ValueError("CUDA sweep provenance or controls")
    return {
        "date": date,
        "compiler": compiler,
        "device": driver,
        "sources": sources,
        "controls": lines[112:-1:2],
        "results": lines[9:109],
        "capture": {
            "revision": revision,
            "transcript": hashlib.sha256(data).hexdigest(),
        },
    }


def verify(record, *, complete=True, cuda=None, captured=False):
    if "x86-64" not in record or record.keys() - SOURCES.keys():
        raise ValueError("need the x86-64 reference and only known ports")
    if complete and (missing := SOURCES.keys() - record.keys()):
        raise ValueError(f"missing sweeps: {sorted(missing)}")
    reference = digests("x86-64", record["x86-64"]["results"])
    for port, run in record.items():
        if digests(port, run["results"]) != reference:
            raise ValueError(f"{port} differs from the x86-64 scalar core")
        if not run["compiler"].strip() or not run["device"].strip():
            raise ValueError("missing compiler or device")
        date = datetime.strptime(run["date"], "%Y-%m-%d").date().isoformat()
        if date != run["date"]:
            raise ValueError("invalid run date")
        if "capture" in run:
            if port == "cuda":
                if (
                    cuda is None
                    or cuda_run(cuda, date, run["capture"]["revision"]) != run
                ):
                    raise ValueError("CUDA capture differs from record")
            else:
                validate_capture(port, run)
        elif captured:
            raise ValueError("missing measurement provenance")
        got = [parse_row(port, row) for row in run["controls"]]
        if got != list(faults(port, reference)):
            raise ValueError(f"{port}: wrong controls, counts or digest changes")
        if set(run["sources"]) != set(SOURCES[port]):
            raise ValueError("wrong sweep source set")
        stale = [p for p in SOURCES[port] if run["sources"].get(p) != sha(p)]
        if stale:
            raise ValueError(f"rerun the {port} sweep for {stale}")


def rejects(record, cuda, captured):
    try:
        verify(record, cuda=cuda, captured=captured)
    except ValueError:
        return True
    return False


def corrupted(record):
    for port, run in record.items():
        yield {name: item for name, item in record.items() if name != port}
        rows = run["results"]
        if " wrong=" in rows[0]:
            wrong_shape = rows[0].replace(" wrong=0", "")
            failed = rows[0].replace(" wrong=0", " wrong=1")
            yield record | {port: run | {"results": [failed, *rows[1:]]}}
        else:
            wrong_shape = rows[0].replace(" scalar=", " wrong=0 scalar=")
        last = "0" if rows[0][-1] != "0" else "1"
        for change in (
            {"results": [wrong_shape, *rows[1:]]},
            {"results": rows[1:]},
            {"results": [rows[0][:-1] + last, *rows[1:]]},
            {"results": [rows[0].replace("=4294967296", "=4294967295"), *rows[1:]]},
            {"compiler": ""},
            {"device": ""},
            {"date": "2026-02-31"},
            {"controls": run["controls"][:-1]},
            {"controls": run["controls"] * 2},
            {"controls": run["controls"][::-1]},
            {"controls": rows[:1]},
            {"controls": []},
            *({"sources": run["sources"] | {p: "0" * 64}} for p in SOURCES[port]),
        ):
            yield record | {port: run | change}
        if "capture" in run and port != "cuda":
            meta = run["capture"]
            for edit in (
                {"commands": meta["commands"][:-1]},
                {"end": meta["start"]},
                {"binaries": {}},
                {"diagnostics": []},
                {"runner": "0" * 64},
            ):
                yield record | {port: run | {"capture": meta | edit}}
    # A scalar fault can trip both comparisons. Keep only these faults to
    # show that they cannot stand in for an independent vector control.
    neon = record["neon"]
    reference = digests("x86-64", record["x86-64"]["results"])
    scalar = []
    for row in neon["controls"]:
        name, _, digest = parse_row("neon", row)
        if digest != reference[name]:
            scalar.append(row)
    yield record | {"neon": neon | {"controls": scalar}}


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--record", type=Path, default=RECORD)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--collect", type=Path)
    group.add_argument("--cuda", nargs=2, metavar=("DATE", "REVISION"))
    group.add_argument(
        "--write",
        nargs=5,
        metavar=("PORT", "LOG", "CONTROLS", "COMPILER", "DEVICE"),
    )
    args = parser.parse_args()
    path = args.record
    logpath = path.with_name("ports-cuda.txt")
    cuda = logpath.read_bytes() if logpath.is_file() else None
    record = json.loads(path.read_bytes()) if path.exists() else {}
    if (
        path.exists()
        and (json.dumps(record, indent=1) + "\n").encode() != path.read_bytes()
    ):
        raise ValueError("noncanonical input or repeated field")
    captured = path.resolve() == RECORD.resolve()
    if args.collect:
        run = json.loads(args.collect.read_bytes())
        port = run["capture"]["port"]
        record[port] = run
    elif args.cuda:
        if cuda is None:
            raise ValueError("missing ports-cuda.txt")
        record["cuda"] = cuda_run(cuda, *args.cuda)
    elif args.write:
        port, log, controls, compiler, device = args.write
        if port not in SOURCES:
            parser.error(f"unknown port: {port}")
        record[port] = {
            "date": datetime.now(UTC).date().isoformat(),
            "compiler": compiler,
            "device": device,
            "sources": {p: sha(p) for p in SOURCES[port]},
            "controls": Path(controls).read_text().splitlines(),
            "results": Path(log).read_text().splitlines(),
        }
    if args.write or args.collect or args.cuda:
        verify(record, complete=False, cuda=cuda, captured=captured)
        path.write_text(json.dumps(record, indent=1) + "\n")
        return
    verify(record, cuda=cuda, captured=captured)
    if not all(rejects(r, cuda, captured) for r in corrupted(record)):
        raise SystemExit("the reader accepted a corrupt record")
    for port, run in record.items():
        print(f"{port}: {len(run['results'])} functions on {run['device']}")

    print(f"Port sweep record sha256={hashlib.sha256(path.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
