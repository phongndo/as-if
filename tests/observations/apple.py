"""Compare direct and reciprocal softmax on Apple silicon, then replay the saved rows.

Run from the root of a source checkout. --oracle and --check require only Python.
The device emits complete small traces and a temporary 128 MiB file per sweep.
The archive keeps each sweep's digest, exact counts and first adverse witnesses.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import platform
import re
import struct
import subprocess
import sys
import tempfile
import zlib
from collections import Counter
from datetime import UTC, datetime
from pathlib import Path

ROOT = Path.cwd().resolve()
HERE = Path(__file__).resolve().parent.relative_to(ROOT)
sys.path.insert(0, str(ROOT))
from tests.cross import binary32 as fp
from tests.observations import softmax as exact

ROWS = ("neon", "metal", "builtin")
PORTS = ("neon", "metal")
ROW = struct.Struct("<70I")
INPUT = struct.Struct("<16I")
DIV = struct.Struct("<4I")
UNIT = 1 << 23
PREV = fp.ONE - 1
TIES = 2_574_030
REFERENCE = "0d1f394c8e5686b0174286d652d38f743a7e9ddbda31eba935a71910a6eb4f07"
EDGES = (
    fp.ONE,
    0x3FBFFFFE,
    0x3FBFFFFF,
    0x3FFFFFFF,
    0x7E7FFFFE,
    0x7E7FFFFF,
    0x7E800000,
    0x7E800001,
    0x7EFFFFFF,
    0x7F000000,
    0x7F000001,
    0x7F7FFFFF,
    *range(0x7F7FFFF5, 0x7F7FFFFD),
)
SOURCES = (
    "tests/observations/softmax.py",
    "tests/cross/binary32.py",
    "kernels/aarch64/math_core_neon.h",
    "kernels/x86_64/math_core_cr.h",
    "kernels/metal/asif_math_core_cr.metal",
    "kernels/metal/asif_llm.metal",
    *(str(HERE / name) for name in ("apple.m", "apple.metal", "apple.py")),
)
COMMANDS = [
    [
        "xcrun",
        "clang",
        "-arch",
        "arm64",
        "-mmacosx-version-min=15.0",
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fobjc-arc",
        "-fno-fast-math",
        "-ffp-contract=off",
        "-fno-lto",
        "-I.",
        str(HERE / "apple.m"),
        "-framework",
        "Foundation",
        "-framework",
        "Metal",
        "-o",
        "$run/apple-softmax",
    ],
    ["$run/apple-softmax", str(HERE / "apple.metal"), "$run"],
]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources():
    return {p: sha(Path(p)) for p in SOURCES}


def stimuli():
    """Pad active logits with -128. Vary the actual tree pairings and lanes."""
    rows = {}

    def add(name, active, filler=0xC3000000):
        v = tuple(active.get(i, filler) for i in range(16))
        require(name not in rows and all(w & fp.MASK < fp.INF for w in v), name)
        rows[name] = v

    add("uniform", {}, 0)
    for i in range(16):
        add(f"one-hot-{i}", {i: 0})
    for name, z in (("tie", 0xB5000000), ("strict", 0xB4800000), ("left", 0xB5900000)):
        add(name, {0: 0xB3800000, 8: 0, 4: z})
    add("right", {0: 0xB3800000, 1: 0, 9: 0xB5900000})
    for i, (x, y) in enumerate(
        (
            (0, fp.SIGN),
            (fp.SIGN, 0),
            (0x80000001, 1),
            (0x007FFFFF, 0x00800000),
            (0x80800000, 0x807FFFFF),
            (0xA7000000, exact.G0),
            (0xA7000001, exact.G0),
            (0xFF7FFFFF, 0x7F7FFFFF),
            (0xF3000000, 0x7F7FFFFF),
            (0xF2FFFFFF, 0x7F7FFFFF),
        )
    ):
        for j, pair in enumerate(((x, y), (y, x))):
            add(f"subtract-{i}-{j}", dict(enumerate(pair)))
    for x in (0x3F000000, 0x3F800000, 0xBF000000, 0xBF800000):
        for j in (-1, 0, 1):
            peak = x + j
            add(f"spacing-{peak:08x}", {0: peak + (1 if peak >> 31 else -1), 1: peak})
    for k, cut in enumerate(exact.CUTS):
        radius = 64 if k < 2 else 1
        for i in range(-radius, radius + 1):
            gap = cut + i
            for j, z in enumerate(exact.TAILS):
                add(f"cut-{gap:08x}-{j}", {0: fp.SIGN | gap, 8: 0, 4: fp.SIGN | z})
    for i in range(16):
        add(f"rotate-{i}", {i: 0xB3800000, i ^ 8: 0, i ^ 4: 0xB5000000})
    # Both exp underflow boundaries and scalar-fallback inputs in a mixed vector.
    for center in (0xC2AEAC50, 0xC2CFF1B5, 0xC2B27DD9, 0xC2B2E798):
        add(f"exp-{center:08x}", {0: 0, **{i: center + i - 8 for i in range(1, 16)}})
    return rows


def winner(values):
    return max(range(16), key=lambda i: fp.units(values[i]))


def tree(weights):
    v = list(weights)
    for n in (8, 4, 2, 1):
        v = [fp.add(v[i], v[i + n]) for i in range(n)]
    return v[0]


def oracle(index, x):
    peak = x[winner(x)]
    shifted = tuple(fp.sub(a, peak) for a in x)
    gaps = tuple(z & fp.MASK for z in shifted)
    w = tuple(map(exact.weight, gaps))
    d = tree(w)
    inv = fp.divide(fp.ONE, d)
    p = tuple(fp.divide(a, d) for a in w)
    q = tuple(fp.mul(a, inv) for a in w)
    require(fp.ONE <= d <= 0x41800000, "tree denominator")
    cut = exact.G1 if fp.divide(PREV, d) == inv else exact.G0
    require(
        winner(p) == exact.first(gaps, cut)
        and winner(q) == exact.first(gaps, exact.G0),
        "rounded-normalization index criterion",
    )
    return (index, peak, *shifted, *w, d, inv, *p, *q, winner(p), winner(q))


def edges(d):
    r = fp.divide(fp.ONE, d)
    return (d, r, fp.divide(PREV, d), fp.mul(PREV, r))


def quotient(n, m):
    q, r = divmod(n, m)
    return q + int(2 * r > m or (2 * r == m and q & 1))


def ideal(d):
    # m/2^23 in [1,2), both direct results live on the 2^-24 grid.
    # The peak code q satisfies 2^23 < q <= 2^24, so subtracting
    # q/2^24 of one output grid step rounds to the immediate predecessor.
    m = d - 0x3F000000
    r = 0x3E800000 + quotient(1 << 47, m)
    p = 0x3E800000 + quotient((1 << 47) - UNIT, m)
    return (d, r, p, r - 1)


def regenerate():
    h = hashlib.sha256()
    ties = scaled = 0
    block = bytearray(65536 * DIV.size)
    for start in range(fp.ONE, fp.ONE + UNIT, 65536):
        for i in range(65536):
            d = start + i
            result = ideal(d)
            require(result[2] in (result[1], result[1] - 1), "direct outside pair")
            peak_code = result[1] - 0x3E800000
            product = quotient(peak_code * ((1 << 24) - 1), 1 << 24)
            require(
                UNIT <= product < 2 * UNIT and 0x3E800000 + product == result[3],
                "scaled result",
            )
            ties += int(result[2] == result[1])
            scaled += int(product == peak_code)
            DIV.pack_into(block, i * DIV.size, *result)
        h.update(block)
    require(
        h.hexdigest() == REFERENCE and ties == TIES and scaled == 0,
        "integer partition changed",
    )
    print(
        f"RN denominators={UNIT} direct_ties={ties} scaled_ties={scaled} sha256={REFERENCE}"
    )


def controls(rows, refs):
    require(
        [refs[n][68:] for n in ("tie", "strict", "left", "right")]
        == [(0, 8), (8, 8), (0, 8), (1, 1)],
        "tree or reciprocal witnesses",
    )
    require(
        [refs[n][34] for n in ("tie", "strict", "left", "right")]
        == [0x403FFFFE, 0x403FFFFF, 0x403FFFFC, 0x403FFFFB],
        "association witness",
    )
    require(
        edges(0x7E800000) == (0x7E800000, 0x00800000, 0x00800000, 0x00800000),
        "strictness fails at the smallest normal",
    )
    for offset in (0, 1, 2, 7, 1234, UNIT // 2, *range(UNIT - 128, UNIT)):
        d = fp.ONE + offset
        require(ideal(d) == edges(d), "normalizer formula")
    wrong = Counter()
    for name, t in refs.items():
        x = rows[name]
        gaps = tuple(g & fp.MASK for g in t[2:18])
        p = t[36:52]
        serial = exact.evaluate(x)
        bad = {
            "take-logit": winner(x),
            "last-tie": 15 - p[::-1].index(max(p)),
            "use-reciprocal": t[69],
            "use-serial-sum": serial.winner,
        }
        for kind, i in bad.items():
            wrong[kind] += i != t[68]
        for error in (-1, 1):
            wrong[f"move-G0{error:+d}"] += exact.first(gaps, exact.G0 + error) != t[69]
            if fp.divide(PREV, t[34]) == t[35]:
                wrong[f"move-G1{error:+d}"] += (
                    exact.first(gaps, exact.G1 + error) != t[68]
                )
    require(len(wrong) == 8 and min(wrong.values()) > 0, "undetected decision mutant")
    return dict(wrong)


def same(a, b):
    # Do not compare a Boolean equal to the integer 1 in a receipt.
    return json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(
        b, sort_keys=True, allow_nan=False
    )


def raw_rows(rows):
    return b"".join(INPUT.pack(*x) for x in rows.values())


def references(rows):
    return {name: oracle(i, x) for i, (name, x) in enumerate(rows.items())}


def bytes_for(refs):
    return b"".join(ROW.pack(*t) for t in refs.values())


def unpack_rows(raw, n):
    require(
        set(raw)
        == {*(f"{k}.rows" for k in (*ROWS, "flash")), *(f"{k}.edges" for k in PORTS)},
        "trace names",
    )
    views = {}
    for name, data in raw.items():
        layout, amount = (
            (DIV, len(EDGES))
            if name.endswith(".edges")
            else (INPUT if name == "flash.rows" else ROW, n)
        )
        require(len(data) == layout.size * amount, f"{name} extent")
        views[name] = list(layout.iter_unpack(data))
    return views


def analyze(rows, refs, raw):
    views = unpack_rows(raw, len(rows))
    counts = Counter()
    first = {}

    def compare(key, got, want, label):
        wrong = sum(a != b for a, b in zip(got, want, strict=True))
        counts[key] += wrong
        if wrong:
            first.setdefault(key, label)

    for name, ref in refs.items():
        i = ref[0]
        for port in ROWS:
            t = views[f"{port}.rows"][i]
            require(
                t[0] == i and all(v != 0xFFFFFFFF for v in t),
                f"{port} row index or output",
            )
            d, r = t[34:36]
            z, w, p, q = t[2:18], t[18:34], t[36:52], t[52:68]
            require(
                all(a == 0 or fp.SIGN <= a <= fp.SIGN | fp.INF for a in z),
                f"{name} {port} invalid shifted logit",
            )
            require(
                all(v <= fp.ONE for v in (*w, *p, *q, r)) and 0 < d < fp.INF,
                f"{name} {port} non-probability",
            )
            require(
                (winner(p), winner(q)) == t[68:], f"{port} inconsistent first indices"
            )
            if name == "uniform" or name.startswith("one-hot-"):
                require(t[36:] == ref[36:], f"{port} fixed winner control")
            for part, begin, end in (
                ("peak", 1, 2),
                ("shift", 2, 18),
                ("exp", 18, 34),
                ("sum", 34, 35),
                ("reciprocal", 35, 36),
                ("direct", 36, 52),
                ("scaled", 52, 68),
                ("direct_index", 68, 69),
                ("scaled_index", 69, 70),
            ):
                compare(f"{port}.{part}", t[begin:end], ref[begin:end], name)
            # Hold each preceding operation's ACTUAL inputs fixed while
            # checking arithmetic. This distinguishes propagation from a new error.
            compare(f"{port}.own_exp", w, [exact.weight(a & fp.MASK) for a in z], name)
            compare(f"{port}.own_sum", [d], [tree(w)], name)
            compare(f"{port}.own_reciprocal", [r], [fp.divide(fp.ONE, d)], name)
            compare(f"{port}.own_direct", p, [fp.divide(a, d) for a in w], name)
            compare(f"{port}.own_scaled", q, [fp.mul(a, r) for a in w], name)
            compare(f"{port}.index_switch", t[68:69], t[69:70], name)
        flash = views["flash.rows"][i]
        require(all(a <= fp.ONE for a in flash), f"flash non-probability {name}")
        if name == "uniform" or name.startswith("one-hot-"):
            require(flash == ref[52:68], "flash fixed winner control")
        b = views["builtin.rows"][i]
        for kind, want in (
            ("direct", ref[36:52]),
            ("scaled", ref[52:68]),
            ("builtin_scaled", b[52:68]),
        ):
            compare(f"flash.{kind}", flash, want, name)
            compare(f"flash.{kind}_index", [winner(flash)], [winner(want)], name)

    edge_summary = {}
    for port in PORTS:
        observed = views[f"{port}.edges"]
        for j, (d, *got) in enumerate(observed):
            require(
                d == EDGES[j] and all(a <= fp.ONE for a in got),
                "unexpected edge input or output",
            )
            compare(f"{port}.edges", got, edges(d)[1:], f"{d:08x}")
        require(observed[0] == edges(fp.ONE), f"{port} division by one control")
        edge_summary[port] = [[f"{v:08x}" for v in row] for row in observed]
    # Do not precondition the archive on agreement in the disputed cases.
    panel = {}
    for label in ("uniform", "one-hot-8", "tie", "strict", "left", "right"):
        t = refs[label]
        i = t[0]
        panel[label] = {
            "rn": t[68:],
            **{p: views[f"{p}.rows"][i][68:] for p in ROWS},
            "flash": winner(views["flash.rows"][i]),
        }
    return {
        "differences": dict(counts),
        "first": first,
        "edges": edge_summary,
        "winners": panel,
    }


ERRORS = (
    "peak",
    "direct",
    "scaled",
    "direct_tie",
    "scaled_tie",
    "direct_above",
    "scaled_above",
)


def faults(t):
    d, r, p, q = t
    _, a, b, c = ideal(d)
    return (r != a, p != b, q != c, (p == r) != (b == a), q == r, p > r, q > r)


def clean_sweep():
    return {
        "sha256": REFERENCE,
        "count": UNIT,
        "direct_ties": TIES,
        "scaled_ties": 0,
        "errors": dict.fromkeys(ERRORS, 0),
        "first": {},
    }


def read_sweep(path):
    require(
        path.stat().st_size == DIV.size * UNIT, "short or oversized normalizer sweep"
    )
    got = sha(path)
    if got == REFERENCE:
        return clean_sweep()
    bad = Counter()
    found = {}
    n = direct = scaled = 0
    h = hashlib.sha256()
    with path.open("rb") as f:
        while block := f.read(65536 * DIV.size):
            h.update(block)
            for t in DIV.iter_unpack(block):
                d, r, p, q = t
                require(
                    d == fp.ONE + n and 0 < min(r, p, q) and max(r, p, q) <= fp.ONE,
                    f"missing, duplicate or malformed denominator {n}",
                )
                direct += p == r
                scaled += q == r
                for key, err in zip(ERRORS, faults(t), strict=True):
                    bad[key] += err
                    if err and key not in found:
                        found[key] = list(t)
                n += 1
    require(got == h.hexdigest() and n == UNIT, "normalizer sweep changed")
    return {
        "sha256": got,
        "count": n,
        "direct_ties": direct,
        "scaled_ties": scaled,
        "errors": dict(bad),
        "first": found,
    }


def check_sweep(data):
    require(
        data.keys() == clean_sweep().keys()
        and type(data["count"]) is int
        and data["count"] == UNIT
        and re.fullmatch("[0-9a-f]{64}", data["sha256"]),
        "sweep fields",
    )
    if data["sha256"] == REFERENCE:
        require(same(data, clean_sweep()), "inconsistent exact sweep")
        return
    # If devices disagree, the raw 128 MiB stream is absent. The counts
    # are reported observations. Recheck constraints and actual witnesses.
    bad = data["errors"]
    keys = {k for k in ERRORS if bad[k]}
    require(
        bad.keys() == set(ERRORS)
        and data["first"].keys() == keys
        and keys & {"peak", "direct", "scaled"},
        "missing sweep differences",
    )
    ties = data["direct_ties"]
    require(
        all(
            type(v) is int and 0 <= v <= UNIT
            for v in (ties, data["scaled_ties"], *bad.values())
        ),
        "sweep counts",
    )
    direct = bad["direct_tie"]
    require(
        abs(ties - TIES) <= direct <= min(ties + TIES, 2 * UNIT - ties - TIES)
        and (ties - TIES - direct) % 2 == 0
        and direct <= bad["peak"] + bad["direct"]
        and data["scaled_ties"] == bad["scaled_tie"]
        and bad["scaled_tie"] + bad["scaled_above"]
        <= min(UNIT, bad["peak"] + bad["scaled"])
        and bad["direct_above"] <= min(UNIT - ties, bad["peak"] + bad["direct"]),
        "inconsistent sweep counts",
    )
    for i, k in enumerate(ERRORS):
        if k not in keys:
            continue
        t = data["first"][k]
        require(
            len(t) == 4
            and all(type(a) is int for a in t)
            and fp.ONE <= t[0] < fp.ONE + UNIT
            and 0 < min(t[1:])
            and max(t[1:]) <= fp.ONE
            and faults(t)[i],
            "incorrect sweep mismatch witness",
        )
        require(t[0] + bad[k] <= fp.ONE + UNIT, "more mismatches than available inputs")
        for other, fails in zip(ERRORS, faults(t), strict=True):
            if fails:
                require(other in keys, "missing simultaneous sweep mismatch")
                witness = data["first"][other]
                require(
                    witness[0] < t[0] or witness == t,
                    "inconsistent sweep witness order",
                )


def encode(data):
    return base64.b64encode(zlib.compress(data, 9)).decode("ascii")


def decode(data, n):
    reader = zlib.decompressobj()
    raw = reader.decompress(base64.b64decode(data, validate=True), n * ROW.size + 1)
    require(
        reader.eof and not reader.unused_data and not reader.unconsumed_tail,
        "bad trace encoding",
    )
    return raw


def read_json(data):
    def unique(items):
        require(len(dict(items)) == len(items), "duplicate record key")
        return dict(items)

    return json.loads(data, object_pairs_hook=unique)


def summary(rows, refs, raw):
    return {
        "rows": len(rows),
        "input_sha256": digest(raw_rows(rows)),
        "oracle_sha256": digest(bytes_for(refs)),
        "controls": controls(rows, refs),
        "traces": {k: digest(v) for k, v in raw.items()},
        "results": analyze(rows, refs, raw),
    }


def check(record):
    require(
        record.keys()
        == {
            "schema",
            "revision",
            "utc",
            "sources",
            "commands",
            "executable_sha256",
            "environment",
            "device",
            "sweeps",
            "summary",
            "data",
        }
        and record["schema"] == "apple-softmax-1",
        "archive schema",
    )
    require(
        record["sources"] == sources() and record["commands"] == COMMANDS,
        "study sources or commands",
    )
    require(
        re.fullmatch("[0-9a-f]{40}", record["revision"])
        and re.fullmatch("[0-9a-f]{64}", record["executable_sha256"]),
        "archive identity",
    )
    datetime.strptime(record["utc"], "%Y-%m-%dT%H:%M:%SZ")
    env = record["environment"]
    require(
        env.keys()
        == {"cpu", "arch", "compiler", "sdk", "macos", "build", "kernel", "python"}
        and all(type(v) is str and v for v in env.values())
        and env["arch"] == "arm64"
        and "Apple" in env["cpu"]
        and "clang" in env["compiler"],
        "host identity",
    )
    rows = stimuli()
    dev = record["device"]
    require(
        dev.keys()
        == {
            "gpu",
            "fpcr_before",
            "fpcr_after",
            "fpsr_before",
            "fpsr_after",
            "math_safe",
            "functions_precise",
            "language_version",
            "widths",
            "rows",
            "batch",
            "denominators",
        }
        and all(
            type(dev[k]) is int and 0 <= dev[k] < 2**32
            for k in (
                "fpcr_before",
                "fpcr_after",
                "fpsr_before",
                "fpsr_after",
                "language_version",
                "rows",
                "batch",
                "denominators",
            )
        )
        and (dev["rows"], dev["batch"], dev["denominators"])
        == (len(rows), 1 << 18, UNIT)
        and dev["fpcr_before"] == dev["fpcr_after"]
        and not dev["fpcr_before"] & 0x01C09F03
        and dev["math_safe"] is True
        and dev["functions_precise"] is True
        and dev["language_version"] == 0x30002
        and isinstance(dev["gpu"], str)
        and "Apple" in dev["gpu"]
        and len(dev["widths"]) == 3
        and all(type(v) is int and v > 0 for v in dev["widths"]),
        "device or arithmetic mode",
    )
    require(record["sweeps"].keys() == set(PORTS), "missing sweep")
    for data in record["sweeps"].values():
        check_sweep(data)
    raw = {k: decode(v, len(rows)) for k, v in record["data"].items()}
    refs = references(rows)
    calculated = summary(rows, refs, raw)
    require(same(calculated, record["summary"]), "trace or summary mismatch")
    return rows, refs, raw


def command(*args):
    return subprocess.check_output(args, text=True).strip().splitlines()[0]


def acquire(path, revision):
    require(
        platform.system() == "Darwin" and platform.machine() == "arm64",
        "needs native Apple silicon",
    )
    require(
        re.fullmatch("[0-9a-f]{40}", revision), "need full lowercase workspace commit"
    )
    require(not path.exists(), "refusing to overwrite an existing record")
    snapshot = sources()
    rows = stimuli()
    refs = references(rows)
    controls(rows, refs)
    env = {
        "cpu": command("sysctl", "-n", "machdep.cpu.brand_string"),
        "arch": platform.machine(),
        "kernel": platform.release(),
        "compiler": command("xcrun", "clang", "--version"),
        "macos": command("sw_vers", "-productVersion"),
        "build": command("sw_vers", "-buildVersion"),
        "sdk": command("xcrun", "--sdk", "macosx", "--show-sdk-version"),
        "python": platform.python_version(),
    }
    path.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=path.parent.resolve()) as name:
        work = Path(name)

        def run(args):
            subprocess.run([s.replace("$run", name) for s in args], check=True)

        (work / "rows.bin").write_bytes(raw_rows(rows))
        edge_input = struct.pack(f"<{len(EDGES)}I", *EDGES)
        (work / "edges.bin").write_bytes(edge_input)
        run(COMMANDS[0])
        exe = work / "apple-softmax"
        binary = sha(exe)
        utc = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
        run(COMMANDS[1])
        raw = {
            p.name: p.read_bytes()
            for p in work.iterdir()
            if p.suffix in (".rows", ".edges")
        }
        record = {
            "schema": "apple-softmax-1",
            "revision": revision,
            "utc": utc,
            "sources": snapshot,
            "commands": COMMANDS,
            "executable_sha256": binary,
            "environment": env,
            "device": read_json((work / "device.json").read_bytes()),
            "sweeps": {port: read_sweep(work / f"{port}.raw") for port in PORTS},
            "summary": summary(rows, refs, raw),
            "data": {k: encode(v) for k, v in raw.items()},
        }
        require(
            sources() == snapshot
            and sha(exe) == binary
            and (work / "rows.bin").read_bytes() == raw_rows(rows)
            and (work / "edges.bin").read_bytes() == edge_input,
            "source, executable or inputs changed during acquisition",
        )
        candidate = work / "record.json"
        candidate.write_text(
            json.dumps(record, indent=1, sort_keys=True, allow_nan=False) + "\n"
        )
        check(read_json(candidate.read_bytes()))
        os.link(candidate, path)


def self_test():
    rows = stimuli()
    refs = references(rows)
    data = bytes_for(refs)
    raw = {f"{k}.rows": data for k in ROWS}
    raw["flash.rows"] = b"".join(INPUT.pack(*t[52:68]) for t in refs.values())
    raw.update(
        {f"{k}.edges": b"".join(DIV.pack(*edges(d)) for d in EDGES) for k in PORTS}
    )
    metrics = summary(rows, refs, raw)
    counts = metrics["results"]["differences"]
    require(
        {k: v for k, v in counts.items() if v}
        == {
            **{f"{k}.index_switch": 139 for k in ROWS},
            "flash.direct": 244,
            "flash.direct_index": 139,
        },
        "ideal trace mismatches",
    )
    require(
        len(rows) == 625
        and metrics["oracle_sha256"]
        == "15c48c539c688ed0245ef4a785f155bd0ff54c414038489bd7f65aeece8bf2ac",
        "changed reference trace",
    )

    def reject(fn, why):
        try:
            fn()
        except ValueError as e:
            require(why in str(e), f"wrong fault rejection {e}")
            return
        raise ValueError(f"undetected fault {why}")

    def corrupt(row, field, value, expected):
        altered = bytearray(data)
        struct.pack_into("<I", altered, row * ROW.size + 4 * field, value)
        reject(lambda: analyze(rows, refs, raw | {"neon.rows": altered}), expected)

    corrupt(1, 0, 0, "index")
    corrupt(1, 68, 2, "first indices")
    corrupt(refs["tie"][0], 68, 8, "first indices")
    corrupt(0, 36, 0x3D800001, "fixed winner")
    reject(lambda: analyze(rows, refs, raw | {"metal.rows": data[:-4]}), "extent")
    swapped = bytearray(data)
    offset = refs["tie"][0] * ROW.size
    swapped[offset + 36 * 4 : offset + 52 * 4] = swapped[
        offset + 52 * 4 : offset + 68 * 4
    ]
    struct.pack_into("<I", swapped, offset + 68 * 4, 8)
    changed = analyze(rows, refs, raw | {"metal.rows": swapped})
    require(
        changed["differences"]["metal.direct_index"] == 1
        and changed["first"]["metal.own_direct"] == "tie",
        "failed reciprocal substitution control",
    )
    reject(lambda: check_sweep(clean_sweep() | {"direct_ties": 0}), "exact sweep")
    # One real ambiguity replayed as if a direct divide used the reciprocal.
    d, r, _, q = ideal(0x3FBFFFFE)
    defects = {"direct": [d, r, q, q], "direct_tie": [d, r, q, q]}
    altered = clean_sweep() | {
        "direct_ties": TIES - 1,
        "sha256": "0" * 64,
        "first": defects,
        "errors": {k: int(k in defects) for k in ERRORS},
    }
    check_sweep(altered)
    reject(
        lambda: check_sweep(altered | {"direct_ties": TIES}),
        "inconsistent sweep counts",
    )
    reject(
        lambda: check_sweep(altered | {"first": {k: list(ideal(d)) for k in defects}}),
        "incorrect sweep mismatch witness",
    )
    require(decode(encode(data), len(rows)) == data, "trace compression")
    joined = base64.b64encode(zlib.compress(data) + b"excess").decode("ascii")
    reject(lambda: decode(joined, len(rows)), "bad trace encoding")
    print(f"Reference rows={len(rows)} switches=139 sha256={metrics['oracle_sha256']}")
    print(json.dumps(metrics["controls"], sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--acquire", type=Path)
    mode.add_argument("--check", type=Path)
    mode.add_argument("--oracle", action="store_true")
    mode.add_argument("--self-test", action="store_true")
    p.add_argument("--revision")
    p.add_argument("--show", help="name of one retained row")
    args = p.parse_args()
    if bool(args.revision) != bool(args.acquire) or (args.show and not args.check):
        p.error("--revision only with --acquire, --show only with --check")
    if args.self_test or args.oracle:
        self_test()
        if args.oracle:
            regenerate()
        return
    if args.acquire:
        acquire(args.acquire, args.revision)
    record = read_json((args.check or args.acquire).read_bytes())
    rows, refs, raw = check(record)
    if args.show:
        name = args.show
        require(name in rows, "unknown row")
        v = unpack_rows(raw, len(rows))
        print(name, "logits", *(f"{w:08x}" for w in rows[name]))
        ref = refs[name]
        for k, t in [
            ("RN", ref),
            *((port, v[f"{port}.rows"][ref[0]]) for port in ROWS),
        ]:
            print(k, " ".join(f"{w:08x}" for w in t[1:68]), "winners", *t[68:])
        flash = v["flash.rows"][ref[0]]
        print("flash", *(f"{w:08x}" for w in flash), "winner", winner(flash))
        return
    print(
        f"Apple softmax {record['revision']} {record['device']['gpu']} rows={len(rows)}"
    )
    for port in PORTS:
        print(port, json.dumps(record["sweeps"][port], sort_keys=True))
    print(
        "Observed row differences",
        json.dumps(record["summary"]["results"]["differences"], sort_keys=True),
    )
    print(
        "First adverse examples",
        json.dumps(record["summary"]["results"]["first"], sort_keys=True),
    )
    print(
        "Selected winners (direct, scaled)",
        json.dumps(record["summary"]["results"]["winners"], sort_keys=True),
    )
    print("Validated record integrity. Arithmetic differences are reported outcomes.")


if __name__ == "__main__":
    main()
