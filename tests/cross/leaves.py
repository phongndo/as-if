"""Run every RVV and NEON leaf under QEMU against scalar C references.

Run from the repository root in the cross shell (nix develop .#cross).
Each leaf is then rebuilt with one arithmetic instruction changed. The
driver must blame that leaf and no other. Use --test to check the result
reader and both mutation plans without a cross compiler or QEMU. See
leaf_run.py to retain the complete transcripts and repeat the controls
with the original driver.
"""

import argparse
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from typing import NamedTuple, TypedDict

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.cross import leaf_images, vl_policy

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


class Target(TypedDict):
    flags: str
    sources: list[Path]
    cpus: list[str]
    swap: dict[str, str]
    edits: int


TARGETS: dict[str, Target] = {
    "riscv64": {
        "edits": 180,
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
        "edits": 183,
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
    if set(TARGETS) != {"riscv64", "aarch64"}:
        raise ValueError("incomplete cross-target matrix")
    if {
        k: [(row[0], row[1]) for row in rows] for k, rows in WIDTH_CONTROLS.items()
    } != {
        "riscv64": [("axpby", 1), ("rmsnorm_sq", 2)],
        "aarch64": [("rmsnorm_sq", 0)],
    }:
        raise ValueError("unexpected strip controls")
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


def execute(arch, cpu, exe, expected=None, *, truncated=None):
    done = subprocess.run(
        [f"qemu-{arch}", "-cpu", cpu, exe], capture_output=True, text=True, check=False
    )
    if done.stderr:
        raise ValueError(f"{exe} ({cpu}): {done.stderr}")
    rows = done.stdout
    if arch == "riscv64":
        rows = vl_policy.observe(cpu, rows, truncated)
    report(f"{exe} ({cpu})", rows, done.returncode, expected)
    return {
        "cpu": cpu,
        "image": exe.name,
        "sha256": sha256(exe.read_bytes()).hexdigest(),
        "stdout": done.stdout,
        "status": done.returncode,
    }


def rebuild(arch, name, source, before, after, cc, flags, objects):
    original = source.read_text()
    if original.count(before) != 1:
        raise ValueError(f"{source}: stale control {name}")
    altered = OUT / f"{arch}-{name}.S"
    altered.write_text(original.replace(before, after))
    obj = altered.with_suffix(".o")
    run(cc, *flags, "-c", altered, "-o", obj)
    return link(arch, name, [obj if p == source else o for p, o in objects.items()])


def check_truncated(cc, flags, objects, exe, clean, source):
    # Keep both images the same size. A longer routine can move globals
    # and change the code of the driver through address fixups.
    def build(name, instruction):
        return rebuild(
            "riscv64",
            name,
            source,
            "    ret\n",
            f"    .option push\n    .option norvc\n    {instruction}\n    .option pop\n    ret\n",
            cc,
            flags,
            objects,
        )

    same = build("identity", "addi a0, a0, 0")
    cut = build("truncate", "snez a0, a0")
    leaf_images.check_truncated(exe, same, cut)
    runs = []
    for item in clean:
        cpu, output = item["cpu"], item["stdout"]
        identity = execute("riscv64", cpu, same)
        if identity["stdout"] != output:
            raise ValueError("identity instruction changed output")
        runs.append(identity)
        runs.append(execute("riscv64", cpu, cut, truncated=output))
    print(
        f"riscv64: checked {vl_policy.NORM_ROWS} norm returns per CPU, rejected {len(clean)} truncated returns with unchanged mask reports"
    )
    return runs


WIDTH_CONTROLS = {
    # A wrong extra write in lane 3 is overwritten by the next strip.
    "riscv64": (
        (
            "axpby",
            1,
            "as_if_axpby_rvv_step",
            "    vsetvli  t0, a3, e32, m1, ta, ma",
            "    li t1, 4\n    bgeu t1, a3, 1f\n    mv a3, t1\n1:  vsetvli t0, a3, e32, m1, ta, ma",
        ),
        (
            "rmsnorm_sq",
            2,
            "as_if_rmsnorm_sq_rvv_step",
            "vsetvli t0, a2, e32, m1",
            "vsetvli t0, a2, e32, mf2",
        ),
    ),
    "aarch64": (
        ("rmsnorm_sq", 0, "as_if_rmsnorm_sq_neon_loop", "b.ne .Lsq_loop", "nop"),
    ),
}


class Mutation(NamedTuple):
    source: Path
    line: int
    symbol: str
    label: str
    opcode: str
    assembly: str


def mutants(source, swap):
    # One file may hold two leaves. Follow the ELF labels of the Linux
    # build, ignoring local branches and the alternate Darwin spellings.
    lines = source.read_text().splitlines(keepends=True)
    label = None
    symbol = None
    for i, line in enumerate(lines):
        if entry := re.match(r"^as_if_(\w+):", line):
            name = entry[1]
            symbol = "as_if_" + name
            label = ALIASES.get(name, re.sub(r"_(neon_loop|rvv_step)$", "", name))
        match = re.match(r"\s*([\w.]+)\s", line)
        if match and match[1] in swap:
            if label is None or symbol is None or label not in LEAVES:
                raise ValueError(f"{source}:{i + 1}: no driver for {label}")
            changed = line.replace(match[1], swap[match[1]], 1)
            yield Mutation(
                source,
                i + 1,
                symbol,
                label,
                match[1],
                "".join([*lines[:i], changed, *lines[i + 1 :]]),
            )


def mutations(arch, plan):
    if arch == "riscv64":
        vl_policy.check_matrix(plan["cpus"])
    elif plan["cpus"] != ["max"]:
        raise ValueError("wrong AArch64 configuration")
    jobs = [m for s in plan["sources"] for m in mutants(s, plan["swap"])]
    labels = {job.label: job.symbol for job in jobs}
    if set(labels) != LEAVES or len(jobs) != plan["edits"]:
        raise ValueError(f"{arch}: mutation coverage changed")
    rows = leaf_images.planned(arch, plan["sources"], labels.values())
    return rows, jobs


def check(arch, plan):
    rows, jobs = mutations(arch, plan)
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
    image, sites = leaf_images.locate(exe, objects, rows, jobs, plan["swap"])
    runs = [execute(arch, cpu, exe) for cpu in plan["cpus"]]
    if arch == "riscv64":
        runs.extend(
            check_truncated(
                cc, flags, objects, exe, runs, rows["as_if_hypotf_lt_rvv"].source
            )
        )

    for label, index, symbol, old, new in WIDTH_CONTROLS[arch]:
        altered = rebuild(
            arch, "width-" + label, rows[symbol].source, old, new, cc, flags, objects
        )
        runs.append(execute(arch, plan["cpus"][index], altered, label))

    def mutate(pair):
        job, site = pair
        name = f"{job.source.stem}-{job.line}"
        path = OUT / f"{arch}-{name}.S"
        path.write_text(job.assembly)
        run(cc, *flags, "-c", path, "-o", path.with_suffix(".o"))
        ordered = [
            path.with_suffix(".o") if s == job.source else o for s, o in objects.items()
        ]
        changed = link(arch, name, ordered)
        leaf_images.check_edit(image, changed, site)
        trial = execute(arch, plan["cpus"][0], changed, job.label)
        offset = site.offset
        trial["change"] = {
            "symbol": job.symbol,
            "source": str(job.source),
            "line": job.line,
            "from": job.opcode,
            "to": site.opcode,
            "address": site.address,
            "offset": offset,
            "before": image[offset : offset + 4].hex(),
            "after": changed.read_bytes()[offset : offset + 4].hex(),
        }
        return trial

    with ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as pool:
        runs.extend(pool.map(mutate, sites))
    print(
        f"{arch}: {len(rows)} linked leaves match object bytes and scalar C on {len(plan['cpus'])} CPU models, {len(sites)} single-instruction mutants rejected, {len(WIDTH_CONTROLS[arch])} width controls rejected"
    )
    return runs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", nargs="*")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.arch and (args.test or not set(args.arch) <= TARGETS.keys()):
        parser.error("choose target architectures for a live run, or use --test alone")

    check_reports()
    if args.test:
        for arch, plan in TARGETS.items():
            rows, jobs = mutations(arch, plan)
            print(f"{arch}: {len(rows)} leaves, {len(jobs)} mutations planned")
        return
    OUT.mkdir(parents=True, exist_ok=True)
    for arch in args.arch or TARGETS:
        check(arch, TARGETS[arch])


if __name__ == "__main__":
    main()
