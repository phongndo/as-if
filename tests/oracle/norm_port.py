"""Build the same signed norm replay against CORE-MATH on Linux and macOS.

Run from the repository root. The prepare command writes a private directory
with selected, revision-checked sources. Run the resulting tests/oracle/norm_port.py
from inside that directory, with the census stream produced by norm_run.py.
"""

import argparse
import hashlib
import json
import platform
import re
import shutil
import subprocess
import tempfile
from datetime import UTC, datetime
from pathlib import Path

import norm_quick as quick
from norm_quick import require

CORE = "df4d068f2408344133a0963b08b80ef6b0752fd2"
HYPOT = "src/binary32/hypot/hypotf.c"
REFERENCE = "a4708f6537709f5cfcdba1fda22e8fa209820da7c5e1818b1ff81af49ffcb65f"
STREAM = "43a3968daf1019876199d0ce2cd9bd1fd92c7bf855474299c6c222cad47444a6"
SOURCE = (
    "kernels/hypot_midpoint.h",
    "tests/sweep_threads.h",
    "tests/oracle/norm_rows.h",
    "tests/oracle/norm_table.h",
    "tests/oracle/norm_packet.h",
    "tests/oracle/norm_packet.c",
    "tests/oracle/norm_live.cpp",
    "tests/oracle/norm_quick.py",
    "tests/oracle/norm_check.py",
    "tests/oracle/norm_loss.py",
    "tests/oracle/norm_port.py",
)
HOSTS = ("Linux-x86_64", "Darwin-arm64")
BINARY = ("packet.o", "reference.o", "check")
MANIFEST = Path("sources.json")


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def capture(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def now():
    return datetime.now(UTC).isoformat(timespec="microseconds")


def encode(data):
    return (json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def manifest(revision):
    return {
        "revision": revision,
        "core": CORE,
        "sources": {src: sha(src) for src in SOURCE} | {"hypotf.c": REFERENCE},
    }


def prepare(output, core):
    from scalar_words import check_revision

    revision = capture("git", "rev-parse", "HEAD")
    require(
        capture("git", "-C", core, "rev-parse", "HEAD") == CORE
        and sha(core / HYPOT) == REFERENCE,
        "need the pinned CORE-MATH hypotf.c",
    )
    record = manifest(revision)
    check_revision(revision, {p: record["sources"][p] for p in SOURCE})
    output.mkdir()
    for file in SOURCE:
        target = output / file
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(file, target)
    # Retain the copyright and permission notice in the original source.
    shutil.copyfile(core / HYPOT, output / "hypotf.c")
    (output / MANIFEST).write_bytes(encode(record))


def commands(host):
    require(host in HOSTS, "unsupported target")
    arch = ["-march=x86-64-v4"] if host == HOSTS[0] else []
    flags = ["-O3", "-fno-fast-math", "-ffp-contract=off", "-fno-lto", *arch]
    c = ["clang", "-std=c11", *flags]
    return [
        [*c, "-frounding-math", "-c", "hypotf.c", "-o", "@/reference.o"],
        [
            *c,
            "-Wall",
            "-Wextra",
            "-Werror",
            "-DNORM_CORE",
            "-fno-math-errno",
            "-fno-builtin-hypotf",
            "-c",
            "tests/oracle/norm_packet.c",
            "-o",
            "@/packet.o",
        ],
        [
            "clang++",
            "-std=c++20",
            *flags,
            "-Wall",
            "-Wextra",
            "-Werror",
            "tests/oracle/norm_live.cpp",
            "@/packet.o",
            "@/reference.o",
            "-lm",
            "-pthread",
            "-o",
            "@/check",
        ],
    ]


def machine(host):
    if host == HOSTS[1]:
        return {
            "cpu": capture("sysctl", "-n", "machdep.cpu.brand_string"),
            "os": capture("sw_vers", "-productVersion"),
            "build": capture("sw_vers", "-buildVersion"),
        }
    info = Path("/proc/cpuinfo").read_text()
    models = set(re.findall(r"^model name\s*: (.*)$", info, re.MULTILINE))
    features = re.findall(r"^flags\s*: (.*)$", info, re.MULTILINE)
    need = {"avx512f", "avx512vl", "avx512dq", "avx512bw", "avx512cd", "fma"}
    require(
        len(models) == 1 and features and all(need <= set(s.split()) for s in features),
        "need x86-64-v4",
    )
    return {
        "cpu": models.pop(),
        "os": platform.release(),
        "build": capture("getconf", "GNU_LIBC_VERSION"),
    }


def symbols(host, directory):
    # Check each call site in the unlinked object. A local accidental
    # definition of hypotf or cr_hypotf must not hide a missing call.
    prefix = "_" if host == HOSTS[1] else ""
    calls = capture("nm", "-g", directory / "packet.o").splitlines()
    defs = capture("nm", "-g", directory / "reference.o").splitlines()
    for symbol in ("hypotf", "cr_hypotf"):
        require(
            any(line.split()[-2:] == ["U", prefix + symbol] for line in calls),
            f"missing call to {symbol}",
        )
    require(
        any(line.split()[-2:] == ["T", prefix + "cr_hypotf"] for line in defs),
        "missing CORE-MATH definition",
    )
    if host == HOSTS[1]:
        libraries = capture("otool", "-L", directory / "check")
        require("/usr/lib/libSystem.B.dylib" in libraries, "system library")
        return "/usr/lib/libSystem.B.dylib"
    linked = capture("ldd", directory / "check")
    matches = re.findall(r"^\s*libm\.so\.6 => (\S+) ", linked, re.MULTILINE)
    require(len(matches) == 1, "libm identity")
    return sha(matches[0])


def controls(program, directory):
    path = directory / "fixture.bin"
    path.write_bytes(b"".join(quick.ROW.pack(*e) for e in quick.EXAMPLES))
    result = quick.native(quick.exercise(program, path, 2).decode().strip())
    expected, _ = quick.fixture()
    require(expected.items() <= result.items(), "fixture mismatch")
    for name, reason in quick.LIVE_FAULTS.items():
        quick.exercise(program, path, 2, name, failure=reason)
    return {"faults": quick.LIVE_FAULTS, "quick": result}


def replay(table, jobs):
    host = f"{platform.system()}-{platform.machine()}"
    require(host in HOSTS and 1 <= jobs <= 256, "unsupported system or worker count")
    revision = json.loads(MANIFEST.read_bytes())["revision"]
    record = manifest(revision)

    def unchanged():
        require(
            record == manifest(revision)
            and MANIFEST.read_bytes() == encode(record)
            and sha("hypotf.c") == REFERENCE
            and sha(table) == STREAM,
            "modified inputs",
        )

    unchanged()
    print(host, "building", flush=True)
    meta = machine(host)
    start = now()
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        directory = Path(tmp)
        for cmd in commands(host):
            subprocess.run([arg.replace("@/", f"{tmp}/") for arg in cmd], check=True)
        library = symbols(host, directory)
        binaries = {binary: sha(directory / binary) for binary in BINARY}
        program = directory / "check"
        tested = controls(program, directory)
        print(
            "Verified fixture and rejected", len(tested["faults"]), "faults", flush=True
        )
        live = capture(program, table, str(jobs))
        require(
            binaries == {binary: sha(directory / binary) for binary in BINARY},
            "modified binary",
        )
    unchanged()
    print(live, flush=True)
    return {
        **record,
        **meta,
        **tested,
        "started": start,
        "finished": now(),
        "table": STREAM,
        "host": host,
        "compiler": capture("clang", "--version").splitlines()[0],
        "cxx": capture("clang++", "--version").splitlines()[0],
        "jobs": jobs,
        "commands": commands(host),
        "library": library,
        "binaries": binaries,
        "live": live,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    tasks = parser.add_subparsers(required=True, dest="action")
    pack = tasks.add_parser("prepare")
    pack.add_argument("output", type=Path)
    pack.add_argument("--core", type=Path, default=Path(".local/refs/core-math"))
    runner = tasks.add_parser("run")
    runner.add_argument("table", type=Path)
    runner.add_argument("output", type=Path)
    runner.add_argument("--jobs", type=int, required=True)
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.output, args.core)
    else:
        result = replay(args.table, args.jobs)
        with args.output.open("xb") as out:
            out.write(encode(result))


if __name__ == "__main__":
    main()
