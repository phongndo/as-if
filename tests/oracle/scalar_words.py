"""Compare the scalar candidate, an instrumented build and the linked x86 image.

With --sample build all three and check each entry on 65,536 inputs. With
--acquire DIR run those checks first and then compare every input. The
separate scalar_record.py validates the archived full-domain summaries.
"""

import argparse
import gzip
import hashlib
import json
import os
import platform
import re
import shlex
import subprocess
import sys
import tempfile
from datetime import UTC, datetime
from pathlib import Path

import apple_direct
import lean_core
from cases import FUNCTIONS
from revisions import CURRENT, FLAGS, ORACLE, PLAN

from tools import image64
from tools.math32_history import SCALAR, before_shift

IMAGE = Path("tests/isa/math32-image.json")
ENTRY = [*FUNCTIONS, "sincosf"]
CFLAGS = ["clang", "-std=c11", *FLAGS, "-mfma"]
CHECKS = [
    "-fno-wrapv",
    "-fsanitize=undefined,local-bounds,float-cast-overflow",
    "-fno-sanitize-recover=all",
]
# Aggregate rows of the pilot sample. Keep the worker-dependent footer
# separate. This sample is identical in forward and reverse visit order.
SAMPLE = "7e608a3289fcd62ac4edafc5673d5f217fb60c780a7c7473d001d2634e80b181"
RUNTIME = "libclang_rt.ubsan_standalone-x86_64.a"
OPTIONS = "halt_on_error=1:exitcode=66:color=never:symbolize=0"
# Require the particular diagnostic as well as the sanitizer status.
DIAGNOSTICS = {
    "shift": "left shift of negative value -1",
    "float": "2.14748e+09 is outside the range of representable values of type 'int'",
    "clz": "passing zero to __builtin_clz(), which is not a valid argument",
    "overflow": "signed integer overflow: 1 + 2147483647 cannot be represented in type 'int'",
    "bounds": "index 2 out of bounds for type 'int[2]'",
}
FAULTS = {
    "offset": "wrong entry address",
    "text": "mapped text differs",
    "data": "mapped constants differ",
    "drop": "incomplete comparisons",
    "repeat": "wrong comparison position",
    "argument": "wrong floating-point argument",
    "result": "exp2f 00000000 output=0 oracle=3f800000 checked=3f800001 image=3f800000",
    "payload": "exp2f 7fc00000 output=0 oracle=7fc00000 checked=7fc00000 image=7fc00001",
    "first": "sincosf 00000000 output=0 oracle=00000000 checked=00000000 image=7f800001",
    "second": "sincosf 00000000 output=1 oracle=3f800000 checked=3f800000 image=ff800001",
    "shared": "wrong NaN word",
    "signal": "signaling result",
    "alias": "coincident destinations",
    "bounds": "disjoint store crossed boundary",
}
POLYS = {
    "asif_bessel_eval_df_poly": 25,
    "asif_ibessel_eval_df": 44,
    "asif_dawsn_eval_df_poly": 5,
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()


def sources():
    paths = [
        SCALAR,
        PLAN,
        IMAGE,
        Path("tests/sweep_threads.h"),
        Path("tools/image64.py"),
        Path("kernels/math32_image/boundary.h"),
        Path("kernels/math32_image/library.c"),
        Path("kernels/math32_image/x86.ld"),
        Path("kernels/math32_image/sys/math.h"),
        Path("kernels/math32_image/sys/string.h"),
        Path("tools/math32_history.py"),
        image64.Target("x86", 32).lean,
        Path("AsIf/X86/Calls32.lean"),
        Path("tools/image64_calls.py"),
        *(
            ORACLE / name
            for name in (
                "candidate.c",
                "checked_core.c",
                "scalar_words.c",
                "scalar_words.py",
                "sanitize_controls.c",
                "functions.inc",
                "cases.py",
                "revisions.py",
                "ledgers.py",
                "sweep.py",
                "apple_capture.py",
                "apple_direct.py",
                "apple_domain.py",
                "ports_record.py",
                "ports_run.py",
                "lean_core.py",
            )
        ),
    ]
    return {str(Path(p).resolve().relative_to(image64.ROOT)): sha(p) for p in paths}


def table_size(function, args):
    """Check the actual arrays at a call site, before decay hides the sizes."""
    *tables, index, _ = args
    require(index["kind"] == "IntegerLiteral", "nonliteral polynomial bound")
    n = int(index["value"])
    if function != "asif_bessel_eval_df_poly":
        n += 1  # The modified Bessel and Dawson functions take a degree.
    dawson = function == "asif_dawsn_eval_df_poly"
    # Dawson's final loop always uses pairs 9 through 0.
    require(n >= (10 if dawson else 1), "polynomial too short")
    require(len(tables) == (1 if dawson else 2), "polynomial table count")
    for table in tables:
        require(table.get("castKind") == "ArrayToPointerDecay", "expected array")
        (decl,) = table["inner"]
        shape = f"const uint32_t[{n}]" + ("[2]" if dawson else "")
        require(
            decl["kind"] == "DeclRefExpr" and decl["type"]["qualType"] == shape,
            f"{function} expected {shape}",
        )


def check_tables():
    counts = dict.fromkeys(POLYS, 0)
    for node in lean_core.walk(lean_core.parse(lean_core.HEADER)):
        if node["kind"] != "CallExpr":
            continue
        callee, *args = node["inner"]
        name = lean_core.strip(callee)["referencedDecl"]["name"]
        if name in counts:
            table_size(name, args)
            counts[name] += 1
    require(counts == POLYS, f"changed polynomial call inventory {counts}")
    return counts


def commands():
    """Each @ stands for the private build directory."""
    yield [*CFLAGS, "-c", str(ORACLE / "candidate.c"), "-o", "@/candidate.o"]
    yield [
        *CFLAGS,
        *CHECKS,
        "-Ikernels/x86_64",
        "-c",
        str(ORACLE / "checked_core.c"),
        "-o",
        "@/checked.o",
    ]
    yield [*CFLAGS, "-pthread", "-c", str(ORACLE / "scalar_words.c"), "-o", "@/main.o"]
    yield [
        *CFLAGS,
        *CHECKS,
        "-pthread",
        "@/main.o",
        "@/candidate.o",
        "@/checked.o",
        "-ldl",
        "-lm",
        "-o",
        "@/compare",
    ]
    yield [
        *CFLAGS,
        *CHECKS,
        "-I@/old",
        str(ORACLE / "sanitize_controls.c"),
        "-lm",
        "-o",
        "@/diagnose",
    ]


def effective(command):
    raw = subprocess.run([*command, "-###"], capture_output=True, text=True, check=True)
    (args,) = [
        shlex.split(line) for line in raw.stderr.splitlines() if '"-cc1"' in line
    ]
    flags = [
        a
        for a in args
        if a.startswith(
            (
                "-fsanitize=",
                "-fsanitize-trap=",
                "-fsanitize-recover=",
                "-fwrapv",
                "-std=",
                "-ffp-contract=",
            )
        )
    ]
    require(
        not any(a.startswith(("-fwrapv", "-fsanitize-recover=")) for a in flags),
        "suppressed diagnostics",
    )
    return flags


def image_inputs(target, out):
    """Run the full image check and bind the measured file to the same digest."""
    expected = json.loads(IMAGE.read_bytes())["images"]["x86"]["sha256"]
    obj = image64.make(target, out / "image")
    require(not obj.relocated and sha(obj.path) == expected, "unexpected x86 image")
    # Compare calls in this very image as well as checking the mapped
    # instructions, constants, sizes and offsets. The image tool also
    # supports other architectures where the memory check can decline.
    sys.path.insert(0, str(image64.ROOT / "tools"))
    image64.inspect(obj)
    image64.compare_lean(obj, image64.ROOT / target.lean)
    image64.compare_calls(obj)
    require(image64.compare_memory(obj), "image was not loaded")
    layout = [*obj.text, *obj.rodata]
    for name in ENTRY:
        layout += [
            obj.functions[f"as_if_{name}_cr"][0],
            int(name in apple_direct.FIXED),
        ]
    return obj.path.resolve(), " ".join(map(str, layout)) + "\n"


def run(command, layout="", status=0):
    result = subprocess.run(
        command,
        input=layout,
        capture_output=True,
        text=True,
        check=False,
        env=dict(os.environ, UBSAN_OPTIONS=OPTIONS, LC_ALL="C"),
    )
    if result.returncode != status or (result.stdout if status else result.stderr):
        raise ValueError(
            f"{command[-1]} exit {result.returncode}: {result.stderr[-1500:]}"
        )
    return result.stderr if status else result.stdout


def controls(out, library, layout):
    for mode, expected in DIAGNOSTICS.items():
        error = run([out / "diagnose", mode], status=66)
        location = "math_core_cr.h" if mode == "shift" else "sanitize_controls.c"
        if not re.search(
            re.escape(location)
            + r":\d+:\d+: runtime error: "
            + re.escape(expected)
            + "$",
            error,
            re.MULTILINE,
        ):
            raise ValueError(f"wrong {mode} diagnostic: {error}")
        yield [mode, 66, expected]
    for mode, expected in FAULTS.items():
        error = run([out / "compare", library, "1", mode], layout, 1)
        require(error == expected + "\n", f"wrong {mode} diagnostic: {error}")
        yield [mode, 1, expected]


def now():
    return datetime.now(UTC).isoformat(timespec="microseconds")


def sample_lines(raw, jobs):
    lines = raw.splitlines()
    require(lines and lines.pop() == completion(jobs, 1), "missing sample completion")
    for row, (name, side) in zip(lines, rows(), strict=True):
        m = re.fullmatch(
            rf"{name} {side}( [0-9a-f]{{16}}){{64}} inputs=65536 quiet=(\d+)", row
        )
        require(m and int(m[2]) <= 65536, "incomplete sample")
    data = ("\n".join(lines) + "\n").encode()
    digest = hashlib.sha256(data).hexdigest()
    require(digest == SAMPLE, "changed comparison sample")
    return digest


def rows():
    return [(name, 0) for name in ENTRY] + [("sincosf", 1)]


def completion(jobs, width):
    return f"completed {len(ENTRY)} entries, {jobs} workers, {width} words per slot"


def build(out):
    (out / "old").mkdir()
    historical = before_shift(SCALAR, SCALAR.read_bytes())
    (out / "old" / SCALAR.name).write_bytes(historical)
    commands_used = [[s.replace("@", str(out)) for s in c] for c in commands()]
    for cmd in commands_used:
        subprocess.run(cmd, check=True)
    require(
        effective(commands_used[1]) == effective(commands_used[-1]),
        "diagnostic probes compiled with different sanitizer settings",
    )
    binary = {
        name: sha(out / name)
        for name in ("candidate.o", "checked.o", "main.o", "compare", "diagnose")
    }
    identity = json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"]
    require(binary["candidate.o"] == identity, "wrong candidate object")
    return binary, effective(commands_used[1])


def check_revision(revision, inputs):
    """The receipt must name a revision that contains all measured inputs."""
    for path, expected in inputs.items():
        data = subprocess.check_output(["git", "show", f"{revision}:{path}"])
        require(
            hashlib.sha256(data).hexdigest() == expected,
            f"uncommitted measurement input {path}",
        )


def acquire(out, revision, jobs):
    require(
        platform.system() == "Linux" and platform.machine() == "x86_64",
        "run on Linux x86-64",
    )
    require(
        1 <= jobs <= 256 and len(set(ENTRY)) == len(ENTRY) == 101,
        "workers or functions",
    )
    cpu = Path("/proc/cpuinfo").read_text().splitlines()
    flags = [
        set(line.partition(":")[2].split())
        for line in cpu
        if line.partition(":")[0].strip() == "flags"
    ]
    # Linux calls the LZCNT feature "abm", including on Intel.
    required = {"avx", "fma", "bmi1", "bmi2", "abm"}
    require(
        flags
        and len(flags)
        == sum(line.partition(":")[0].strip() == "processor" for line in cpu)
        and all(required <= f for f in flags),
        "AVX, FMA, BMI1, BMI2 and LZCNT required on every CPU",
    )
    start, inputs = now(), sources()
    if revision is not None:
        check_revision(revision, inputs)
    tables = check_tables()
    target = image64.Target("x86", 32)
    library, layout = image_inputs(target, out)
    binary, cc1 = build(out)
    cmd = [out / "compare", library, str(jobs)]
    sample = sample_lines(run([*cmd, "sample"], layout), jobs)
    faults = list(controls(out, library, layout))
    print(
        f"Scalar builds checked {len(ENTRY)} entries x 65536 inputs, {sum(tables.values())} polynomial calls, {len(faults)} controls",
        flush=True,
    )
    if revision is None:
        return
    runtime = subprocess.check_output(
        ["clang", f"-print-file-name={RUNTIME}"], text=True
    ).strip()
    record = {
        "schema": 2,
        "revision": revision,
        "start": start,
        "sources": inputs,
        "system": platform.release(),
        "cpu": next(
            line.split(":", 1)[1].strip()
            for line in cpu
            if line.startswith("model name")
        ),
        "compiler": subprocess.check_output(
            ["clang", "--version"], text=True
        ).splitlines()[0],
        "build": list(commands()),
        "features": sorted(required),
        "cc1": cc1,
        "binaries": binary,
        "ubsan": OPTIONS,
        "runtime": {RUNTIME: sha(runtime)},
        "image": sha(library),
        "image_flags": [str(f) for f in target.flags],
        "tables": tables,
        "control": faults,
        "sample": sample,
        "jobs": jobs,
        "sweep_command": ["@/compare", f"@/image/{target.library}", str(jobs), "full"],
        "layout": layout,
        "sweep": now(),
    }
    # Keep partial output on failure. Publish a record only after a clean
    # exit, an empty error stream and the exact final completion line.
    log = out / "full.log"
    with log.open("x") as f:
        result = subprocess.run(
            [*cmd, "full"],
            input=layout,
            stdout=f,
            stderr=subprocess.PIPE,
            env=dict(os.environ, UBSAN_OPTIONS=OPTIONS, LC_ALL="C"),
            text=True,
            check=False,
        )
    require(
        result.returncode == 0 and not result.stderr,
        f"full exit {result.returncode}: {result.stderr}",
    )
    record["end"] = now()
    lines = log.read_text().splitlines()
    require(lines and lines[-1] == completion(jobs, 65536), "incomplete sweep")
    record["results"] = lines
    require(
        sources() == inputs
        and sha(library) == record["image"]
        and sha(runtime) == record["runtime"][RUNTIME]
        and all(sha(out / name) == h for name, h in binary.items()),
        "changed during sweep",
    )
    with (out / "scalar-words.json.gz").open("xb") as f:
        f.write(
            gzip.compress((json.dumps(record, sort_keys=True) + "\n").encode(), mtime=0)
        )
    print(f"Full comparison finished in {out}. Check with scalar_record.py.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sample", action="store_true")
    mode.add_argument("--acquire", type=Path, metavar="NEW_DIR")
    p.add_argument("--revision")
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    if args.sample:
        if args.revision is not None:
            p.error("--revision goes with --acquire")
        with tempfile.TemporaryDirectory() as directory:
            acquire(Path(directory), None, args.jobs)
    else:
        if not re.fullmatch("[a-f0-9]{40}", args.revision or ""):
            p.error("supply the full acquisition revision")
        args.acquire.mkdir(parents=True)
        acquire(args.acquire, args.revision, args.jobs)


if __name__ == "__main__":
    main()
