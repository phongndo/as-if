"""Run every RVV and NEON leaf under QEMU against scalar C references.

Run from the repository root in the cross shell (nix develop .#cross).
Each leaf is then rebuilt with one arithmetic instruction changed. The
driver must blame that leaf and no other. Use --test to check the result
reader and both mutation plans without a cross compiler or QEMU.
"""

import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OUT = Path("build/cross/leaves")
# The C driver's LEAVES(X) table, then its three specialized probes.
LEAVES = set(
    re.findall(r"\bX\((\w+), \d+, [01]\)", Path("tests/cross/leaves.c").read_text())
)
LEAVES.update({"quantdot", "packed_gemm", "hypot_lt"})
if len(LEAVES) != 41:
    raise ValueError("unexpected leaf inventory in tests/cross/leaves.c")

# The remaining ELF symbols are as_if_NAME_neon_loop or as_if_NAME_rvv_step.
ALIASES = {
    "rvv_dot2_step": "dot2",
    "arm64_sdot_block32": "quantdot",
    "rvv_quantdot_block32": "quantdot",
    "arm64_sdot_gemm_2x2_block32": "packed_gemm",
    "rvv_gemm_2x2_block32": "packed_gemm",
    "hypotf_lt_block4": "hypot_lt",
    "hypotf_lt_rvv": "hypot_lt",
}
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


def run(*args):
    subprocess.run([str(a) for a in args], check=True)


def link(arch, name, objects):
    exe = OUT / f"{arch}-{name}"
    run(
        "ld.lld", "--no-relax", "-static", "-o", exe, OUT / f"{arch}-driver.o", *objects
    )
    return exe


def report(where, output, status, expected=None):
    """Require every driver label exactly once, and only the expected failure."""
    seen, bad = set(), set()
    for line in output.splitlines():
        match = re.fullmatch(r"(\w+) ([0-9a-f]{8})", line)
        if not match or match[1] in seen or match[1] not in LEAVES:
            raise ValueError(f"{where}: invalid or repeated row: {line!r}")
        seen.add(match[1])
        if int(match[2], 16):
            bad.add(match[1])
    if seen != LEAVES:
        raise ValueError(f"{where}: missing rows: {sorted(LEAVES - seen)}")
    if status != int(bool(bad)):
        raise ValueError(f"{where}: exit status {status} disagrees with {sorted(bad)}")
    wanted = {expected} if expected else set()
    if bad != wanted:
        raise ValueError(f"{where}: blamed {sorted(bad)}, expected {sorted(wanted)}")


def check_reports():
    """Negative controls need no cross compiler or emulator."""
    clean = "".join(f"{name} 00000000\n" for name in sorted(LEAVES))
    changed = clean.replace("rmsnorm_sq 00000000", "rmsnorm_sq 00000001")
    expected = "rmsnorm_sq"
    report("clean", clean, 0)
    report("mutant", changed, 1, expected)
    for what, rows, status in (
        ("unknown label", changed.replace("dot2 ", "other "), 1),
        ("duplicate", changed.replace("dot2 ", "quantdot "), 1),
        ("missing", changed.replace("dot2 00000000\n", ""), 1),
        ("wrong status", changed, 0),
        ("no mismatch", clean, 0),
        (
            "other leaf in the same file",
            clean.replace("rmsnorm_scale 00000000", "rmsnorm_scale 00000001"),
            1,
        ),
        ("two mismatches", changed.replace("dot2 00000000", "dot2 00000001"), 1),
    ):
        try:
            report(what, rows, status, expected)
        except ValueError:
            continue
        raise ValueError(f"accepted a bad report: {what}")


def execute(arch, cpu, exe, expected=None):
    done = subprocess.run(
        [f"qemu-{arch}", "-cpu", cpu, exe], capture_output=True, text=True, check=False
    )
    try:
        report(f"{exe} ({cpu})", done.stdout, done.returncode, expected)
    except ValueError as error:
        if done.stderr:
            error.add_note(done.stderr)
        raise


def mutants(source, swap):
    # One file may hold two leaves. Follow the ELF labels of the Linux
    # build, ignoring local branches and the alternate Darwin spellings.
    lines = source.read_text().splitlines(keepends=True)
    label = None
    for i, line in enumerate(lines):
        if entry := re.match(r"^as_if_(\w+):", line):
            name = entry[1]
            label = ALIASES.get(name, re.sub(r"_(neon_loop|rvv_step)$", "", name))
        match = re.match(r"\s*([\w.]+)\s", line)
        if match and match[1] in swap:
            if label not in LEAVES:
                raise ValueError(f"{source}:{i + 1}: no driver for {label}")
            changed = line.replace(match[1], swap[match[1]], 1)
            yield i + 1, label, "".join([*lines[:i], changed, *lines[i + 1 :]])


def mutations(plan):
    jobs = [(s, m) for s in plan["sources"] for m in mutants(s, plan["swap"])]
    covered = {name for _, (_, name, _) in jobs}
    if covered != LEAVES:
        raise ValueError(f"leaves with no mutant: {sorted(LEAVES - covered)}")
    return jobs


def check(arch, plan):
    jobs = mutations(plan)
    cc = subprocess.check_output(["clang", "-print-prog-name=clang"], text=True).strip()
    flags = plan["flags"].split()
    run(
        cc,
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
        run(cc, *flags, "-c", source, "-o", objects[source])
    exe = link(arch, "leaves", objects.values())
    for cpu in plan["cpus"]:
        execute(arch, cpu, exe)

    def mutate(job):
        source, (line, label, text) = job
        name = f"{source.stem}-{line}"
        path = OUT / f"{arch}-{name}.S"
        path.write_text(text)
        run(cc, *flags, "-c", path, "-o", path.with_suffix(".o"))
        others = [o for s, o in objects.items() if s != source]
        changed = link(arch, name, [*others, path.with_suffix(".o")])
        execute(arch, plan["cpus"][0], changed, label)

    with ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as pool:
        list(pool.map(mutate, jobs))
    print(
        f"{arch}: {len(LEAVES)} leaves match scalar C on {len(plan['cpus'])} CPU models, {len(jobs)} mutants rejected"
    )


def main():
    check_reports()
    if sys.argv[1:] == ["--test"]:
        for arch, plan in TARGETS.items():
            print(
                f"{arch}: {len(LEAVES)} leaves, {len(mutations(plan))} mutations planned"
            )
        return
    OUT.mkdir(parents=True, exist_ok=True)
    for arch in sys.argv[1:] or TARGETS:
        check(arch, TARGETS[arch])


if __name__ == "__main__":
    main()
