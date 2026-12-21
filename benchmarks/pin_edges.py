"""Identify the roles of the two VPINSRW reads by isolated source edits."""

import json
import sys
from pathlib import Path

import nv_q8 as q
import pin_merge
from nv_q8 import require
from pin_merge import pin
from trial import digest

SOURCES = {
    "row": (0, 0),
    "first2": (2, 0),
    "second2": (0, 2),
    "merge": (2, 2),
    "factor3": (3, 3),
    "zero13": (13, 13),
}
WIDTHS = (64, 128, 256, 512, 1024, 2304)
ARMS = ("ggml", "pack", *SOURCES)
LIBRARIES = {k: Path(f"build/{k}.so") for k in ("nvpe", "nvpe-alt")}


def emit(path):
    key = path.stem.removeprefix("pin-")
    require(
        key not in ("row", "merge") and path == Path(f"build/pin-{key}.mir"),
        "control MIR destination",
    )
    left, right = SOURCES[key]
    pre, mid, end = Path("build/pin-row.mir").read_text().split(pin.MERGE)

    def merge(register):
        return f"VPINSRWrmi $xmm{register}" if register else pin.MERGE

    path.write_text(pre + merge(left) + mid + merge(right) + end)


def objects():
    (stock, _), (text, _) = pin.objects()
    codes = []
    for name, regs in SOURCES.items():
        changed = bytearray(text)
        for k, reg in zip(pin.SITES, regs, strict=True):
            changed[k] ^= reg << 3
        obj = Path(f"build/pin-{name}.o")
        require(
            stock.read_bytes().replace(text, changed) == obj.read_bytes(),
            ("object differs beyond the two input fields", name),
        )
        codes.append(bytes(changed))
    for path in LIBRARIES.values():
        pin_merge.linked(path, SOURCES, codes)


def prefixes(truth, backend=None):
    partial = {}
    for seed in q.SEEDS:
        w, x, answers = truth[seed, "up"]
        stride = 36 * 36
        require(len(w) == q.ROWS * stride and len(x) == 36 * 68, "gate/up dimensions")
        for width in WIDTHS:
            k = width // 64
            a = b"".join(w[j : j + 36 * k] for j in range(0, len(w), stride))
            b = x[: 68 * k]
            if width == 2304:
                require(a == w and b == x, "full matrix")
                ref = answers
            else:
                both = q.q8_ref.reference(a, b)
                ref = (both[: 4 * q.ROWS], both[4 * q.ROWS :])
            if backend:
                require(backend.project(a, b) == ref[1], ("ggml prefix", seed, width))
            partial[seed, str(width)] = a, b, ref
    if backend:
        expected = json.loads(Path("benchmarks/pin-edges-reference.json").read_bytes())
        require(hashes(partial) == expected, "input or answer identity")
    return partial


def hashes(partial):
    return {
        f"{seed}-{width}": [q.fingerprint(w, x), digest(ref[1])]
        for (seed, width), (w, x, ref) in partial.items()
    }


def schedule():
    for seed in q.SEEDS:
        for width in WIDTHS:
            for name in SOURCES:
                if name != "row":
                    yield seed, str(width), "hot", 1, "row", name


def provenance():
    objects()
    files = (
        "benchmarks/pin_edges.py",
        "benchmarks/pin-edges-reference.json",
        "benchmarks/pin-edges-plan.md",
        "build/prefix-timer.o",
        *(f"build/pin-{name}{suffix}" for name in SOURCES for suffix in (".mir", ".o")),
        *(f"build/pin-aligned-{name}.o" for name in SOURCES),
    )
    return pin_merge.build_info(("ggml", "pack")) | {
        p: digest(Path(p).read_bytes()) for p in files
    }


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["--objects"]:
        objects()
        print("Verified six ELF variants, alignments, constants and VEX fields")
    elif len(args) == 2 and args[0] == "--emit":
        emit(Path(args[1]))
    elif len(args) == 2 and args[0] == "--hashes":
        print(
            json.dumps(
                hashes(prefixes(q.fixtures(Path(args[1])))), indent=2, sort_keys=True
            )
        )
    else:
        q.main(__doc__, LIBRARIES, ARMS, schedule, provenance, prepare=prefixes)
