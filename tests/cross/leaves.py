"""Run every RVV and NEON leaf under QEMU against scalar C references.

Run from the repository root in the cross shell (nix develop .#cross).
Each leaf is then rebuilt with one arithmetic instruction changed. The
driver must blame that leaf and no other.
"""

import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OUT = Path("build/cross/leaves")
LEAVES = 41
COMMON = [
    "-O2",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DASIF_FREESTANDING",
    "-ffreestanding",
    "-fno-builtin-memset",
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fno-stack-protector",
    "-fno-vectorize",
    "-fno-slp-vectorize",
]
TARGETS = {
    "riscv64": {
        "flags": "--target=riscv64-linux-gnu -march=rv64gcv -mabi=lp64d -msmall-data-limit=0 -mno-relax",
        "sources": [
            *sorted(Path("kernels/riscv").glob("*.S")),
            Path("kernels/riscv64/hypot_lt.S"),
        ],
        "cpus": [
            f"rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0,rvv_vl_half_avl={half}"
            for vlen in (128, 256, 512)
            for half in ("false", "true")
        ],
        # Opcode exchanges that keep the operand list valid.
        "swap": {
            "vfadd.vv": "vfsub.vv",
            "vfsub.vv": "vfadd.vv",
            "vfmul.vv": "vfadd.vv",
            "vfmacc.vv": "vfnmsac.vv",
            "vfdiv.vv": "vfmul.vv",
            "vwmul.vv": "vwmulu.vv",
            "vmflt.vf": "vmfgt.vf",
            "vmfle.vf": "vmflt.vf",
        },
    },
    "aarch64": {
        "flags": "--target=aarch64-linux-gnu -march=armv8.2-a+dotprod",
        "sources": sorted(
            # make cpu-all on Arm enumerates the scalar BF16 leaf.
            p
            for p in Path("kernels/aarch64").glob("*.S")
            if p.stem != "bf16"
        ),
        "cpus": ["max"],
        "swap": {
            "fadd": "fsub",
            "fsub": "fadd",
            "fmul": "fadd",
            "fmla": "fmls",
            "fdiv": "fmul",
            "sdot": "udot",
            "fcmgt": "fcmge",
        },
    },
}
CC = subprocess.check_output(["clang", "-print-prog-name=clang"], text=True).strip()


def run(*args):
    subprocess.run([str(a) for a in args], check=True)


def link(arch, name, objects):
    exe = OUT / f"{arch}-{name}"
    run(
        "ld.lld", "--no-relax", "-static", "-o", exe, OUT / f"{arch}-driver.o", *objects
    )
    return exe


def execute(arch, cpu, exe):
    done = subprocess.run(
        [f"qemu-{arch}", "-cpu", cpu, exe], capture_output=True, text=True, check=False
    )
    rows = [line.split() for line in done.stdout.splitlines()]
    result = {name: int(count, 16) for name, count in rows}
    if (
        len(rows) != LEAVES
        or len(result) != LEAVES
        or done.returncode != any(result.values())
    ):
        raise ValueError(
            f"incomplete {arch} run: {done.returncode} {done.stdout} {done.stderr}"
        )
    return {name for name, count in result.items() if count}


def mutants(source, swap):
    lines = source.read_text().splitlines(keepends=True)
    for i, line in enumerate(lines):
        match = re.match(r"\s*([\w.]+)\s", line)
        if match and match[1] in swap:
            changed = line.replace(match[1], swap[match[1]], 1)
            yield i + 1, match[1], "".join([*lines[:i], changed, *lines[i + 1 :]])


def check(arch, plan):
    flags = plan["flags"].split()
    run(
        CC,
        *flags,
        *COMMON,
        "-c",
        "tests/cross/leaves.c",
        "-o",
        OUT / f"{arch}-driver.o",
    )
    objects = {}
    for source in plan["sources"]:
        objects[source] = OUT / f"{arch}-{source.stem}.o"
        run(CC, *flags, "-c", source, "-o", objects[source])
    exe = link(arch, "leaves", objects.values())
    for cpu in plan["cpus"]:
        if bad := execute(arch, cpu, exe):
            raise ValueError(f"{arch} {cpu} differs from scalar C: {sorted(bad)}")

    def mutate(job):
        source, (line, op, text) = job
        name = f"{source.stem}-{line}"
        path = OUT / f"{arch}-{name}.S"
        path.write_text(text)
        run(CC, *flags, "-c", path, "-o", path.with_suffix(".o"))
        others = [o for s, o in objects.items() if s != source]
        found = execute(
            arch, plan["cpus"][0], link(arch, name, [*others, path.with_suffix(".o")])
        )
        return f"{source}:{line} {op}", found

    jobs = [(s, m) for s in plan["sources"] for m in mutants(s, plan["swap"])]
    if {s for s, _ in jobs} != set(plan["sources"]):
        raise ValueError("a leaf has no mutant")
    with ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as pool:
        for where, found in pool.map(mutate, jobs):
            if len(found) != 1:
                raise ValueError(f"mutation at {where} blamed {sorted(found)}")
    print(
        f"{arch}: {LEAVES} leaves match scalar C on {len(plan['cpus'])} CPU models, {len(jobs)} mutants rejected"
    )


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for arch in sys.argv[1:] or TARGETS:
        check(arch, TARGETS[arch])


if __name__ == "__main__":
    main()
