"""Retain the exact QEMU output, build inputs and one image ID per run."""

import gzip
import json
import platform
import subprocess
import sys
from datetime import UTC, datetime
from hashlib import sha256
from pathlib import Path

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.cross import leaf_images, leaves

OUTPUT = Path("build/cross/leaves.json.gz")
COMMAND = "nix develop .#cross --command python3 -B tests/cross/leaf_run.py"
TOOLS = (
    "clang",
    "ld.lld",
    "llvm-objdump",
    "llvm-readobj",
    "qemu-aarch64",
    "qemu-riscv64",
)


def sources(targets):
    files = {
        "flake.lock",
        "flake.nix",
        "tools/check_text.py",
        "tools/leaf_contracts.py",
        "tools/leaf-contracts.txt",
        "tests/cross/leaves.c",
        "tests/cross/report.h",
        "tests/cross/leaves.py",
        "tests/cross/vl_policy.py",
        "tests/cross/leaf_images.py",
        "tests/cross/leaf_run.py",
    }
    for plan in targets.values():
        files.update(map(str, plan["sources"]))
    return {name: sha256(Path(name).read_bytes()).hexdigest() for name in sorted(files)}


def command(*args):
    return subprocess.check_output(args, text=True).strip()


BASELINE = "08753d34dac39933e0bb735ae697d947d4f6cb15"
ORIGINAL = "bde4e9643185df65dfbee06f807bc7e3c67ad244d84528b9b3738aef7dd10264"


def previous_driver():
    """Only this comparison needs the historical Git object."""
    data = subprocess.check_output(["git", "show", f"{BASELINE}:tests/cross/leaves.c"])
    if sha256(data).hexdigest() != ORIGINAL:
        raise ValueError("unexpected prior driver")
    source = leaves.OUT / "previous.c"
    source.write_bytes(data)
    return source


def contrast(arch, plan, source):
    """Link the same assembly and the same faults to the previous driver."""
    cc = command("clang", "-print-prog-name=clang")
    driver = leaves.OUT / f"{arch}-previous.o"
    leaves.run(
        cc,
        *plan["flags"].split(),
        *leaves.COMMON,
        "-Itests/cross",
        "-c",
        source,
        "-o",
        driver,
    )
    objects = {s: leaves.OUT / f"{arch}-{s.stem}.o" for s in plan["sources"]}
    rows, _ = leaves.mutations(arch, plan)
    samples = []

    def link(case, cpus, symbol=None):
        exe = leaves.OUT / f"{arch}-previous-{case}"
        replacement = rows[symbol].source if symbol else None
        inputs = [
            leaves.OUT / f"{arch}-{case}.o" if path == replacement else obj
            for path, obj in objects.items()
        ]
        leaves.run("ld.lld", "--no-relax", "-static", "-o", exe, driver, *inputs)
        for cpu in cpus:
            done = subprocess.run(
                [f"qemu-{arch}", "-cpu", cpu, exe],
                capture_output=True,
                text=True,
                check=True,
            )
            leaves.report(exe, done.stdout, done.returncode)
            if done.stderr or (samples and samples[0]["stdout"] != done.stdout):
                raise ValueError(f"the original detector distinguished {exe}")
            samples.append(
                {
                    "cpu": cpu,
                    "image": exe.name,
                    "sha256": sha256(exe.read_bytes()).hexdigest(),
                    "status": done.returncode,
                    "stdout": done.stdout,
                }
            )
        return exe

    base = link("leaves", plan["cpus"])
    if arch == "riscv64":
        same = link("identity", plan["cpus"], "as_if_hypotf_lt_rvv")
        cut = link("truncate", plan["cpus"], "as_if_hypotf_lt_rvv")
        leaf_images.check_truncated(base, same, cut)
    for label, i, symbol, _, _ in leaves.WIDTH_CONTROLS[arch]:
        link("width-" + label, [plan["cpus"][i]], symbol)
    return samples


def acquire():
    if OUTPUT.exists():
        raise ValueError(f"choose an empty build tree or move {OUTPUT} first")
    leaves.check_reports()
    leaves.OUT.mkdir(parents=True, exist_ok=True)
    targets = leaves.TARGETS
    pins = sources(targets)
    revision = command("git", "rev-parse", "HEAD")
    if command("git", "status", "--porcelain", "--", *pins):
        raise ValueError("record only committed assembly, tools and driver sources")
    record = {
        "command": COMMAND,
        "revision": revision,
        "flags": {
            arch: plan["flags"].split() + leaves.COMMON
            for arch, plan in targets.items()
        },
        "link": ["ld.lld", "--no-relax", "-static"],
        "sources": pins,
        "system": platform.system(),
        "architecture": platform.machine(),
        "cpu": next(
            line.split(":", 1)[1].strip()
            for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("model name")
        ),
        "python": platform.python_version(),
        "versions": {exe: command(exe, "--version").splitlines()[:2] for exe in TOOLS},
        "started": datetime.now(UTC).isoformat(timespec="microseconds"),
    }
    source = previous_driver()
    record["baseline"] = {"revision": BASELINE, "source": source.read_text()}
    runs = []
    for arch, plan in targets.items():
        runs.extend(leaves.check(arch, plan))
        runs.extend(contrast(arch, plan, source))
    record["runs"] = runs
    # One-word mutants are losslessly represented as an edit of the base image.
    images = {item["image"] for item in runs if "change" not in item}
    record["images"] = {name: (leaves.OUT / name).read_bytes().hex() for name in images}
    record["finished"] = datetime.now(UTC).isoformat(timespec="microseconds")
    if pins != sources(targets) or command("git", "rev-parse", "HEAD") != revision:
        raise ValueError("inputs changed during emulation")
    raw = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
    with OUTPUT.open("xb") as out:
        out.write(gzip.compress(raw, mtime=0))
    print(f"{sha256(OUTPUT.read_bytes()).hexdigest()}  {OUTPUT}")


if __name__ == "__main__":
    acquire()
