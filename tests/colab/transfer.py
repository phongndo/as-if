"""Stage exact input files or reassemble private Colab results locally."""

import argparse
import hashlib
import re
import zlib
from pathlib import Path

EXPECTED = {
    "serial": 7713888,
    "batched": 7713888,
    "values": 116686848,
    "fp1": 151936 * 4,
    "fp16": 16 * 151936 * 4,
    "fp4": 132 * 4 * 4,
    "fp8": 132 * 8 * 4,
    "times": None,
    "smol-code": None,
    "project-code": None,
}
CHUNK = 6 << 20


def validate(data, n, digest):
    if len(data) != n or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("transfer mismatch")


def stage(folder, query, model):
    inputs = query.read_bytes()
    validate(
        inputs,
        131092,
        "7d293fd0794aa39ef340e36c6468ac39dfd1c0b340cb45d009a4db7e2f7fcea9",
    )
    weights = model.read_bytes()
    validate(
        weights,
        77575872,
        "dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307",
    )
    folder.mkdir(mode=0o700)
    (folder / "asif-query.bin").write_bytes(inputs)
    for i, offset in enumerate(range(0, len(weights), CHUNK)):
        (folder / f"asif-w{i:02d}").write_bytes(weights[offset : offset + CHUNK])


def pieces(folder, lines, part):
    if part not in ("head", "smol", "host", "all", "cubic", "direct", "force"):
        raise ValueError("unknown experiment")
    sizes = (
        EXPECTED
        if part != "cubic"
        else {"scores": 3 * 17 * 151936 * 4, "cubic-code": None, "cubic-times": None}
    )
    end = "ASIF END pilot.py" if part == "cubic" else "ASIF END projection.py"
    if part in ("direct", "force"):
        sizes = {f"{part}-{name}": None for name in ("code", "check", "times")}
        if part == "force":
            sizes["force-output"] = None
        end = f"ASIF END {part}.py"
    files = {}
    shards = {}
    expected = set(sizes)
    smol = {"serial", "batched", "smol-code"}
    if part == "head":
        expected -= smol
    if part == "smol":
        expected = smol
    if part == "host":
        expected = {"values"}
    for line in lines:
        if not line.startswith(("piece ", "file ")):
            continue
        kind, name, length, digest = line.split()
        n = int(length)
        if kind == "piece":
            m = re.fullmatch(r"asif-([a-z0-9-]+)\.(\d\d)", name)
            if m is None or m[1] not in expected or not 0 < n <= CHUNK:
                raise ValueError("bad file name or piece length")
            parts = shards.setdefault(m[1], [])
            if int(m[2]) != len(parts) or m[1] in files:
                raise ValueError("wrong piece order")
            data = (folder / name).read_bytes()
            validate(data, n, digest)
            parts.append(data)
        else:
            if (
                name not in expected
                or name in files
                or name not in shards
                or not 0 < n <= 128 << 20
                or sizes[name] not in (None, n)
            ):
                raise ValueError("unexpected file")
            decoder = zlib.decompressobj()
            data = decoder.decompress(b"".join(shards.pop(name)), n + 1)
            if not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
                raise ValueError("incomplete or trailing data")
            validate(data, n, digest)
            files[name] = data
    if (
        shards
        or set(files) != expected
        or lines[-1:] != [end]
        or lines.count(end) != 1
        or any(line.startswith("failed ") for line in lines)
    ):
        raise ValueError("incomplete experiment")
    return files


def assemble(folder, log, part):
    files = pieces(folder, log.read_text().splitlines(), part)
    for name, data in files.items():
        print(name, len(data), hashlib.sha256(data).hexdigest())
        target = {
            "times": "projection.csv",
            "cubic-times": "cubic.csv",
            "direct-times": "direct-times.csv",
            "direct-check": "direct-check.csv",
            "force-times": "force-times.csv",
            "force-check": "force-check.csv",
            "force-output": "force-output.json",
        }.get(name, name + ".bin")
        with (folder / target).open("xb") as f:
            f.write(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("stage")
    a.add_argument("folder", type=Path)
    a.add_argument("query", type=Path)
    a.add_argument("model", type=Path)
    b = sub.add_parser("assemble")
    b.add_argument("folder", type=Path)
    b.add_argument("log", type=Path)
    b.add_argument(
        "--part",
        choices=["all", "head", "smol", "host", "cubic", "direct", "force"],
        default="all",
    )
    args = parser.parse_args()
    if args.cmd == "stage":
        stage(args.folder, args.query, args.model)
    else:
        assemble(args.folder, args.log, args.part)
