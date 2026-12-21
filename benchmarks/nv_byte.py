"""Check both study binaries or time one preregistered Zen 5 layout."""

import argparse
import re
import sys
from pathlib import Path

import nv_probe
import nv_q8 as q
import nv_q8_scale as scale
import pin_merge
from nv_q8 import require
from nv_q8_direct import compiler
from trial import command, digest

ORDINARY = ("g_grouped", "c_grouped", "g_interleave")
HINTED = ("g_stream", "c_stream", "g_single", "g_three", "g_cover", "g_auto")
BASE = ("ggml", "pack")
STUDIES = {
    "nvb": (*BASE, *q.BYTE_X86, *q.BYTE_ARM),
    "nvh": (*BASE, *ORDINARY, *HINTED, *nv_probe.EDITS, "c_auto8"),
}


def comparisons(key, projection, case):
    if key == "nvb":
        for n in (8, 4):
            yield f"c_stock{n}", f"c_auto{n}"
            yield f"g_stock{n}", f"g_manual{n}"
            if case == "hot":
                yield f"c_manual{n}", f"c_auto{n}"
                yield f"g_manual{n}", f"c_auto{n}"
        return
    require(key == "nvh", "study")
    for base in (
        "g_grouped",
        "g_single",
        "g_interleave",
        "ggml",
        "g_nop",
        "g_here",
        "g_auto",
    ):
        yield base, "g_stream"
    yield "c_grouped", "c_stream"
    for candidate in ("g_three", "g_cover", "c_auto8"):
        yield "g_stream", candidate
    if projection == "up" and case == "stream":
        for base in ("g_first", *(f"g_d{k}" for k in nv_probe.DELTAS)):
            yield base, "g_stream"


def schedule(key):
    for seed in q.SEEDS:
        for projection in ("up", "down"):
            for case, n in (("hot", 1), ("stream", 64)):
                for src, dst in comparisons(key, projection, case):
                    yield seed, projection, case, n, src, dst


def libraries(key):
    return {name: Path(f"build/{name}.so") for name in (key, key + "-alt")}


def inspect_packed(bodies, labels, name):
    (addr,) = [a for a, n in labels.items() if n == name]
    ops = ("vpand", "vpshufb", "vpermb", "vpdpbusd", "vfmadd")
    actual = tuple(sum(i.startswith(op) for i in bodies[addr]) for op in ops)
    expected = (16, 16, 0) if "stock" in name else (0, 0, 16)
    require(
        addr % 64 == 0 and actual == (*expected, 16, 16 if name.endswith("8") else 4),
        ("packed loop", name, actual),
    )


def inspect_raw(bodies, labels, name):
    (addr,) = [a for a, n in labels.items() if n == name]
    require(addr % 64 == 0, ("alignment", name))
    body = bodies[addr]
    if name.startswith("g_"):
        (dest,) = [
            m
            for i in body
            if (
                m := re.fullmatch(
                    r"call\s+([a-f0-9]+) <(asif_nv_\w+\.constprop\.0)>", i
                )
            )
        ]
        target = int(dest[1], 16)
        require(target % 64 == 0 and labels[target] == dest[2], ("helper", name))
        body = bodies[target]
    writes = sum(i.startswith("prefetchw ") for i in body)
    require(writes == int(name == "g_auto"), ("automatic prefetch", name, writes))
    ops = ("prefetcht0", "vpermb", "vpdpbusd", "vfmadd")
    actual = tuple(sum(i.startswith(op) for i in body) for op in ops)
    hints = {"g_stream": 2, "c_stream": 2, "g_cover": 4, "g_three": 3}.get(name, 0)
    rest = (
        (1, 2, 2) if name == "g_single" else (4, 9 if name.startswith("c_") else 5, 8)
    )
    require(actual == (hints, *rest), ("raw loop", name, actual))


def objects(key):
    arms = STUDIES[key]
    for path in libraries(key).values():
        asm = command("objdump", "-d", "-Mintel", "--no-show-raw-insn", str(path))
        bodies, labels = scale.scale_scope.disassembled(asm)
        for name in arms:
            if name in (*q.BYTE_X86, *q.BYTE_ARM):
                inspect_packed(bodies, labels, name)
            elif name in (*HINTED, "c_grouped", "g_grouped"):
                inspect_raw(bodies, labels, name)
        if key == "nvh":
            nv_probe.linked(path)
    if key == "nvh":
        nv_probe.faults()
    else:
        for n in (4, 8):
            for section in (
                ".text",
                ".rela.text",
                ".rodata",
                ".rodata.cst4",
                ".rodata.cst16",
            ):
                a, b = [
                    pin_merge.data(Path(f"build/nvb-c_{kind}{n}.o"), section)
                    for kind in ("manual", "auto")
                ]
                require(a and a == b, ("manual versus auto", n, section))


def controls(key):
    """Call each linked entry with synthetic raw and packed weights.
    The control matrices have distinct raw and packed addresses."""
    objects(key)
    tests = []
    for tag, w, x in q.test_q8.synthetic():
        ans = q.q8_ref.reference(w, x)
        rows = len(ans) // 8
        require(q.ROWS % rows == 0, "rows")
        tests.append(
            (
                tag,
                w * (q.ROWS // rows),
                x,
                (
                    ans[: 4 * rows] * (q.ROWS // rows),
                    ans[4 * rows :] * (q.ROWS // rows),
                ),
            )
        )
    selected = set()
    for case, _, w, x, y in scale.test_fusion.cases():
        if case[:2] in ((0, 0), (7, 6), (29, 14)):
            require(q.q8_ref.reference(w, x) == y, case)
            tests.append((str(case), w * q.ROWS, x, (y[:4] * q.ROWS, y[4:] * q.ROWS)))
            selected.add(case)
    require(len(selected) == 12 and len(tests) == 24, "controls")
    names = STUDIES[key]
    require(
        {n for seed, _, _, _, a, b in schedule(key) for n in (a, b)}
        == set(names) - ({"pack", "ggml"} if key == "nvb" else {"pack"}),
        "schedule",
    )
    for tag, path in libraries(key).items():
        lib = q.load(path, names)
        for name, w, x, expected in tests:
            matrix = q.Matrix(lib, w, len(x) // 17, 1)
            active, out = q.Buffer(len(x), 1), q.Buffer(4 * q.ROWS, 4)
            active.view[:] = x
            for arm in names:
                if arm in BASE:
                    continue
                raw, tile = matrix.raw.ptr, matrix.packed.ptr
                answer = expected[q.order((arm,))]
                out.view[:] = answer.translate(bytes(reversed(range(256))))
                count = getattr(lib, arm)(
                    None,
                    raw if q.ROLES[arm][0] == 2 else None,
                    tile if q.ROLES[arm][0] == 1 else None,
                    active.ptr,
                    out.ptr,
                    len(x) // 17,
                    1,
                )
                require(
                    count == q.ROWS and out.view == answer and active.view == x,
                    (tag, name, arm),
                )
            require(matrix.hashes() == matrix.identity, "weight write")
        print("NV linked variants, loops and 24 controls verified", tag)


def provenance(key):
    objects(key)
    tools = {
        "gcc-wrapper": q.executable("gcc"),
        "gcc-cc1": Path(command("gcc", "-print-prog-name=cc1")),
        "as": q.executable("as"),
        "ld": q.executable("ld"),
        "llvm-objcopy": q.executable("llvm-objcopy"),
        "objdump": q.executable("objdump"),
    }
    shared = [
        "Makefile",
        "benchmarks/clock.h",
        "benchmarks/paired_evidence.py",
        "benchmarks/pairs.py",
        "benchmarks/record.py",
        "benchmarks/nv_q8_direct.py",
        "benchmarks/nv_q8_scale.py",
        "benchmarks/pin_merge.py",
        "benchmarks/nv_probe.py",
        "benchmarks/byte-plan.md",
        "benchmarks/nv_byte.mk",
        "benchmarks/nv_byte.py",
        "tests/llvm/pin.py",
        "tests/inference/inkling/test_fusion.py",
        "tests/inference/inkling/scale_scope.py",
        "tests/llvm/byte_lookup.py",
        "llvm/ByteLookup.cpp",
        "llvm/byte_lookup.mk",
        "llvm/targets.mk",
        "build/ByteLookup.so",
    ]
    if key == "nvh":
        extra = [
            "benchmarks/nv_q8_scale.c",
            "benchmarks/nv_q8_scale.mk",
            "benchmarks/nv_single.h",
            "kernels/x86_64/nv_q8_direct.h",
            "kernels/x86_64/nv_q8_scale.h",
            "kernels/x86_64/nv_q8_stream.h",
            *(f"build/nvqs-{a}.o" for a in ORDINARY),
            *(f"build/nvh-{a}.o" for a in (*HINTED, *nv_probe.EDITS)),
            "build/nvb-c_auto8.o",
        ]
    else:
        extra = [
            "build/manual/x86_64/nv_q8.h",
            *(f"build/nvb-{a}.o" for a in (*q.BYTE_ARM, *q.BYTE_X86)),
        ]
    return (
        compiler()
        | q.artifacts(("timer", "ggml", "pack"), shared + extra)
        | {k: digest(p.read_bytes()) for k, p in tools.items()}
    )


def main():
    if sys.argv[1:] == ["--objects"]:
        for key in STUDIES:
            objects(key)
        print(
            "NV Q8 byte and prefetch objects, both layouts and displacement faults checked"
        )
        return
    if sys.argv[1:] == ["--controls"]:
        for key in STUDIES:
            controls(key)
        return
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--layout", choices=[n for k in STUDIES for n in libraries(k)])
    args, _ = parser.parse_known_args()
    for key, arms in STUDIES.items():
        if not args.layout or args.layout in libraries(key):
            q.main(
                __doc__,
                libraries(key),
                arms,
                lambda key=key: schedule(key),
                lambda key=key: provenance(key),
                gcc=True,
            )


if __name__ == "__main__":
    main()
