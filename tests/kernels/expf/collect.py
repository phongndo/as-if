"""Run both x86 compilers and glibc selections. Results still require review."""

import argparse
import hashlib
import json
import os
import subprocess as sp
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import generate

HERE = Path("tests/kernels/expf")
TRUTH = HERE / "mpfr.sha256"
MASKS = Path("build/expf-contractions")
LIB = Path("build/expf-lib")
BIN = {cc: Path(f"build/expf-compare-{cc}") for cc in ("clang", "gcc")}
TUNABLE = "glibc.cpu.hwcaps=-FMA,-FMA4"
SOURCES = (
    *(
        HERE / f
        for f in (
            "collect.py",
            "contractions.c",
            "compare.c",
            "methods.h",
            "methods.c",
            "targets.mk",
            "oracle.c",
            "lib.c",
            "generate.py",
            "mpfr.sha256",
        )
    ),
    *(
        Path("kernels/x86_64") / f
        for f in (
            "expf_fma.h",
            "expf_x86.h",
            "expf_round.h",
            "expf_round.inc",
            "math_core_avx512.h",
            "math_core_cr.h",
        )
    ),
)


def run(args, **kwargs):
    p = sp.run(args, capture_output=True, check=True, **kwargs)
    if p.stderr:
        raise ValueError((args, p.stderr))
    return p.stdout


def sources():
    return {str(p): generate.digest(p) for p in SOURCES}


def identity():
    if any(os.environ.get(v) for v in ("LD_PRELOAD", "LD_AUDIT", "GLIBC_TUNABLES")):
        raise ValueError("unexpected library override")
    cpu = {}
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        key, _, value = line.partition(":")
        key = key.strip()
        if (
            key in ("cpu family", "model", "model name", "stepping", "microcode")
            and cpu.setdefault(key, value.strip()) != value.strip()
        ):
            raise ValueError("different CPUs")
    if len(cpu) != 5:
        raise ValueError("missing CPU identity")
    binaries = [LIB, MASKS, *BIN.values()]
    libraries = {}
    for binary in binaries:
        rows = run(["ldd", binary]).decode().splitlines()
        for lib in (
            ["libm.so.6"] if binary in (LIB, MASKS) else ["libm.so.6", "libmvec.so.1"]
        ):
            (path,) = [Path(r.split()[2]) for r in rows if r.split()[:2] == [lib, "=>"]]
            h = generate.digest(path)
            if libraries.setdefault(lib, h) != h:
                raise ValueError("inconsistent library")
    address = []
    for tune in (TUNABLE, ""):
        path, offset = (
            run([LIB], env={**os.environ, "GLIBC_TUNABLES": tune}).decode().split()
        )
        if generate.digest(Path(path)) != libraries["libm.so.6"]:
            raise ValueError("unexpected scalar expf library")
        address.append(offset)
    if address[0] == address[1]:
        raise ValueError("could not select two glibc paths")
    return {
        "cpu": cpu,
        "libraries": libraries,
        "offsets": address,
        "sources": sources(),
        "programs": {str(p): generate.digest(p) for p in binaries},
        "versions": {cc: run([cc, "--version"]).decode().splitlines()[0] for cc in BIN},
    }


def direct(offsets, lo, hi):
    # A real pipe between separate processes. Verify exit status at both ends.
    with sp.Popen(
        [LIB, "send", offsets[0], lo, hi],
        stdout=sp.PIPE,
        env={**os.environ, "GLIBC_TUNABLES": TUNABLE},
    ) as proc:
        if proc.stdout is None:
            raise RuntimeError("pipe")
        try:
            data = run([LIB, "compare", offsets[1], lo, hi], stdin=proc.stdout)
        finally:
            proc.stdout.close()
        if proc.wait() != 0:
            raise RuntimeError("glibc sender failed")
    return data


def tasks():
    for lo in range(0, 2**32, 2**27):
        yield "clang", "masks", lo, lo + 2**27
    for cc in BIN:
        for order in ("ordered", "mixed"):
            for lo in range(0, 2**32, generate.STRIDE):
                yield cc, order, lo, lo + generate.STRIDE
    for lo in range(0, 2**32, 2**27):
        yield "glibc", "direct", lo, lo + 2**27


def label(task):
    cc, order, lo, hi = task
    return f"{cc}-{order}-{lo:08x}-{hi:09x}"


def signature(metadata, task, data):
    return (
        hashlib.sha256(metadata + label(task).encode() + b"\n" + data)
        .hexdigest()
        .encode()
    )


def read(path, metadata, task):
    sig, data = path.read_bytes().split(b"\n", 1)
    if not data.endswith(b"\n") or signature(metadata, task, data) != sig:
        raise ValueError(f"stale or damaged {path}")
    return data


def save(directory, name, payload):
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        out = Path(tmp) / "receipt"
        out.write_bytes(payload)
        os.link(out, directory / name)


def gather(args):
    generate.verify(args.truth, TRUTH)
    environment = identity()
    metadata = (json.dumps(environment, sort_keys=True, indent=2) + "\n").encode()
    root = args.directory
    print(metadata.decode(), flush=True)
    if args.resume:
        if (root / "environment.json").read_bytes() != metadata:
            raise ValueError("cannot resume under different conditions")
    else:
        root.mkdir(parents=True)
        save(root, "environment.json", metadata)

    def worker(task):
        target = root / label(task)
        if target.exists() and args.resume:
            read(target, metadata, task)
            return
        cc, order, a, b = task
        lo, hi = f"{a:x}", f"{b:x}"
        try:
            if order == "direct":
                data = direct(environment["offsets"], lo, hi)
            elif order == "masks":
                data = run([MASKS, lo, hi])
            else:
                data = run([BIN[cc], args.truth, order, lo, hi])
        except sp.CalledProcessError as err:
            save(
                root, target.name + ".failed", (err.stdout or b"") + (err.stderr or b"")
            )
            raise
        save(root, target.name, signature(metadata, task, data) + b"\n" + data)
        read(target, metadata, task)

    for phase in ("masks", "ordered", "mixed", "direct"):
        batch = [t for t in tasks() if t[1] == phase]
        jobs = args.jobs if phase != "direct" else max(1, args.jobs // 2)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for i, _ in enumerate(pool.map(worker, batch), 1):
                if i % 32 == 0:
                    print(phase, i, len(batch), flush=True)
    if identity() != environment:
        raise ValueError("environment changed")
    generate.verify(args.truth, TRUTH)
    marker = hashlib.sha256(metadata).hexdigest().encode() + b"\n"
    if not args.resume or not (root / "complete").is_file():
        save(root, "complete", marker)
    if (root / "complete").read_bytes() != marker:
        raise ValueError("damaged completion record")
    print("Collected exponential records for independent review")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--truth", type=Path, default=generate.HERE)
    p.add_argument("--resume", action="store_true")
    gather(p.parse_args())
