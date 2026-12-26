"""Mutate copies of the BF16 ELF64 fixtures. Never launch the mutated files."""

import struct
import tempfile
from pathlib import Path

import leaf_contracts
from check_text import text
from portable_bytes import bindings, receipts


def mutate(data, offset, fmt, value):
    result = bytearray(data)
    struct.pack_into("<" + fmt, result, offset, value)
    return result


def reject(path, blob, reason, linked=False):
    path.write_bytes(blob)
    try:
        text(path, "as_if_bf16", linked=linked)
    except ValueError as exc:
        if reason in str(exc):
            return
        raise
    raise ValueError(f"accepted ELF control, expected {reason}")


def headers(data, segments=False):
    offset = struct.unpack_from("<Q", data, 32 if segments else 40)[0]
    size, count = struct.unpack_from("<HH", data, 54 if segments else 58)
    return [offset + size * i for i in range(count)]


def main():
    obj = Path("build/bf16-x86_64.o")
    exe = Path("build/test-cpu")
    if text(obj, "as_if_bf16") != text(exe, "as_if_bf16", linked=True):
        raise ValueError("failed positive ELF control")
    data = obj.read_bytes()
    # This small object has a single executable section, the executable
    # a single executable load segment. A changed fixture needs review.
    [sec] = [h for h in headers(data) if struct.unpack_from("<Q", data, h + 8)[0] == 6]
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        f = Path(tmp) / "test.o"
        reject(f, mutate(data, sec + 4, "I", 8), "invalid .text symbol")
        reject(f, mutate(data, sec + 8, "Q", 7), "invalid .text symbol")
        reject(f, mutate(data, 16, "H", 2), "wrong ELF type")
        data = exe.read_bytes()
        [load] = [
            h
            for h in headers(data, True)
            if struct.unpack_from("<II", data, h) == (1, 5)
        ]
        for field, fmt, value in [(4, "I", 4), (4, "I", 7), (8, "Q", 0), (32, "Q", 0)]:
            reject(
                f, mutate(data, load + field, fmt, value), "invalid load mapping", True
            )

    source = Path("kernels/targets.mk").read_text()
    records = bindings(source)
    sites = [line for line in source.splitlines() if "tools/check_text.py" in line]
    if not sites or len(records) != len(sites):
        raise ValueError("incomplete positive binding control")
    for site in sites:
        replacements = ["", site + "\n" + site, site.replace("build/", "build/other_")]
        if len(site.split()) > 5:
            replacements.append(site.rsplit(maxsplit=1)[0])
        for replacement in replacements:
            try:
                bindings(source.replace(site, replacement, 1))
            except ValueError:
                continue
            raise ValueError(f"accepted changed binding {site!r} -> {replacement!r}")

    good = [f"'object_{s}' does not depend on any axioms\n" for _, _, s, _ in records]
    contracts = leaf_contracts.read(Path.cwd())
    good += [f"Extracted.{s} uses {contracts[s].execution}\n" for _, _, s, _ in records]
    receipts(records, contracts, "".join(good))
    for bad in (
        [],
        good[1:],
        good[:-1],
        good[:-1] + good[-2:-1],
        [*good[:-1], good[-1].replace(" uses ", " assumes ")],
        good + good[:1],
        good[1:] + good[1:2],
        [
            good[0].replace(
                "does not depend on any axioms", "depends on axioms: [propext]"
            ),
            *good[1:],
        ],
    ):
        try:
            receipts(records, contracts, "".join(bad))
        except ValueError:
            continue
        raise ValueError("accepted incomplete or unexpected Lean output")
    print("ELF extraction, recipe coverage and negative controls passed")


if __name__ == "__main__":
    main()
