"""Compare compiled reduction prefixes with the integer quotient model.

A short run exercises the certificate probes, the first failing inputs and
the parser. With --output, compare both builds on the full entry domains.
"""

import argparse
import hashlib
import json
import platform
import re
import shlex
import struct
import subprocess
import tempfile
from pathlib import Path

import reduction_prefix as source
import reduction_windows as model
from scalar_words import check_revision, now, require, sha

BASE = Path("tests/oracle")
DRIVER = BASE / "reduction_walk.c"
COMMAND = (
    "clang -std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fno-lto"
)
CHECKS = "-fno-wrapv -fsanitize=undefined,local-bounds -fno-sanitize-recover=all"
BUILDS = {"optimized": COMMAND, "checked": f"{COMMAND} {CHECKS}"}
SUITES = {
    "shared": [(160, 254, 8388735), (160, 254, 8389114), (160, 130, 8388609)],
    "trig": [
        (128, 254, 14318497),
        (128, 254, 9857633),
        (128, 198, 8388609),
        (128, 142, 8388609),
    ],
}


def sources():
    paths = [
        "kernels/x86_64/math_core_cr.h",
        "AsIf/MathCore/Source.lean",
        DRIVER,
        *(
            BASE / f"{module}.py"
            for module in (
                "lean_core",
                "reduction_prefix",
                "reduction_windows",
                "reduction_run",
                "scalar_words",
            )
        ),
    ]
    return {str(path): sha(path) for path in paths}


def compile_command(name):
    include = shlex.quote('-DASIF_REDUCTION_STEPS="@/reduction-steps.h"')
    return f"{BUILDS[name]} {include} {DRIVER} -lm -o @/{name}"


def answer(table, query):
    width, exp, m = query
    shift = 62 if width == 128 else 32
    # High bits above the window vanish in the final modulus.
    return ((table >> (440 - width - exp)) * m >> shift) % (1 << (width - shift))


def changes(table, suite):
    """Check deletion of each query and every single-bit table change."""
    shared = suite == "shared"
    queries = SUITES[suite]
    shift, width, lo, hi = (26, 284, 0, 0) if shared else (58, 240, -17729, 14943)
    view = (table >> shift) % (1 << width)
    alternatives = [-1, 1, 1 << 283] if shared else [lo - 1, hi + 1, 1 << 128, 1 << 239]
    expected = [answer(table, query) for query in queries]

    def mask(t):
        return sum(
            (answer(t, q) != a) << i
            for i, (q, a) in enumerate(zip(queries, expected, strict=True))
        )

    for delta in sorted({0, lo, hi}):
        t = table + (delta << shift)
        require(mask(t) == 0, f"{suite} valid endpoint")
        yield from ((t, q) for q in queries)
    for i, delta in enumerate(alternatives):
        t = table + (delta << shift)
        require(mask(t) == 1 << i, f"{suite} omitted probe {i}")
        yield from ((t, q) for q in queries)
    if not shared:
        # These two single-bit edits are invisible individually. Their
        # composition changes exactly the first reply of the trig suite.
        require(mask(table ^ (1 << 71)) == mask(table ^ (1 << 72)) == 0, "single edits")
        combined = table ^ (3 << 71)
        require(mask(combined) == 1, "combined edit")
        yield from ((combined, q) for q in queries)
    for bit in range(320):
        t = table ^ (1 << bit)
        delta = ((t >> shift) % (1 << width)) - view
        require((mask(t) == 0) == (lo <= delta <= hi), f"{suite} bit {bit}")
        yield from ((t, q) for q in queries)


def inputs(rows):
    table = int(model.table_bits(), 2)
    for suite in SUITES:
        yield from changes(table, suite)
    for w in rows:
        for m in (model.FIRST, model.FIRST + 1, model.STOP - 1):
            yield table, (w.width, w.exponent, m)
        for edge, m, direction in (
            (w.lower, w.first_lower, -1),
            (w.upper, w.first_upper, 1),
        ):
            q = w.width, w.exponent, m
            yield table, q
            for step in (0, 1):
                delta = direction * (edge + step)
                require(0 <= w.value + delta < 1 << w.width, "edge outside window")
                other = table + (delta << (440 - w.width - w.exponent))
                require(
                    (answer(other, q) != answer(table, q)) == bool(step),
                    f"boundary {q}",
                )
                yield other, q


def packet(t, q):
    return struct.pack("<3I", *q) + b"".join(
        struct.pack("<I", (t >> i) % (1 << 32)) for i in range(288, -1, -32)
    )


def fixtures(rows):
    # Zero-width margins can regenerate a literal-table query.
    cases = list(dict.fromkeys(inputs(rows)))
    data = b"".join(packet(t, q) for t, q in cases)
    reply = "".join(f"{answer(t, q):032x}\n" for t, q in cases).encode()
    return data, reply


def expected(rows):
    """Predict the *complete* C output, including both halves and first failures."""
    return "".join(
        f"{w.width} {w.exponent} {w.value >> w.shift:032x} "
        f"{w.value % (1 << w.shift):016x} {w.lower} {w.upper} "
        f"{w.first_lower} {w.first_upper} {w.count_lower} {w.count_upper} "
        f"{w.shift} {model.STOP - model.FIRST}\n"
        for w in rows
    ).encode()


def run(exe, mode, request=b"", error=False):
    result = subprocess.run(
        [exe, mode], input=request, capture_output=True, check=False
    )
    require(
        result.returncode == int(error) and not result.stderr,
        f"{exe.name} {mode}: {result.stderr[-500:]}",
    )
    return result.stdout


def sample(exe, data, reply):
    require(run(exe, "--probe", data) == reply, f"{exe.name} wrong probe stream")
    m = model.FIRST
    malformed = [
        (129, 254, m),
        (128, 141, m),
        (160, 129, m),
        (160, 255, m),
        (160, 130, m - 1),
        (160, 130, model.STOP),
    ]
    for bad in (b"", data[:51], data[:52] + b"!", *(packet(0, q) for q in malformed)):
        run(exe, "--probe", bad, error=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def execute(output):
    started = now()
    pins = sources()
    revision = ""
    if output:
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True
        ).strip()
        check_revision(revision, pins)
    rows = model.rows()
    data, reply = fixtures(rows)
    paths = {}
    stream = b""
    with tempfile.TemporaryDirectory(dir="build") as temp:
        directory = Path(temp).resolve()
        schemas = source.schemas(directory)
        header = directory / "reduction-steps.h"
        header.write_text(source.build(source.HEADER, schemas, compare=True))
        controls = source.controls(directory, schemas)
        generated = sha(header)
        for name in BUILDS:
            subprocess.run(
                [
                    x.replace("@", str(directory))
                    for x in shlex.split(compile_command(name))
                ],
                check=True,
            )
            exe = directory / name
            binary = sha(exe)
            sample(exe, data, reply)
            paths[name] = {
                "command": compile_command(name),
                "binary": binary,
                "replies": digest(reply),
            }
            if output:
                stream = run(exe, "--all")
                require(stream == expected(rows), f"{name} full prefix comparison")
                paths[name]["rows"] = digest(stream)
            require(sha(header) == generated and sha(exe) == binary, "changed build")
    require(sources() == pins, "changed input")
    print(
        f"Reduction probes checked {len(reply.splitlines())} replies per build with {len(paths)} builds and {controls} typed source controls"
    )
    if output:
        cpu = re.findall(
            r"^model name\s*: (.*)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE
        )
        require(len(set(cpu)) == 1, "need one CPU model")
        archive = {
            "started": started,
            "finished": now(),
            "revision": revision,
            "platform": platform.platform(),
            "cpu": cpu[0],
            "python": platform.python_version(),
            "compiler": subprocess.check_output(
                ["clang", "--version"], text=True
            ).splitlines()[0],
            "sources": pins,
            "generated": generated,
            "request": digest(data),
            "controls": controls,
            "builds": paths,
            "run": "python3 -BO tests/oracle/reduction_run.py --output build/reduction-windows.json",
            "commands": ["--probe", "--all"],
            "rows": stream.decode().splitlines(),
        }
        output.write_text(json.dumps(archive, indent=2, sort_keys=True) + "\n")
        print(f"Both builds matched all {len(rows) * model.FIRST} observations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    execute(args.output)


if __name__ == "__main__":
    main()
