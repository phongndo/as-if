"""Audit the fixed oracle corpus and generate complete 16-lane probe rows."""

import argparse
import gzip
import hashlib
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
VECTORS = "4ddb90c4930d229f5ca16451bec15c651e04915248672f44aeb97c193c63a0c5"
PANELS = "bff5aeb50d6a33d34fe0ae866227cda865541c5b626796dc2327909cad5a7805"
HISTORY = {
    "75a79f76.txt": 51,
    "tails-7804b6f1.txt": 21,
    "atanf-c0cf3c0f.txt.gz": 2,
    "cosf-4b93645a.txt.gz": 4,
    "erfcinvf-958441d8.txt.gz": 1,
    "exp2f-961119af.txt.gz": 2,
    "logf-b9a4ae7f.txt.gz": 5,
    "sinf-4b93645a.txt.gz": 2,
}


def witnesses():
    found = set()
    for filename, n in HISTORY.items():
        data = (HERE / "evidence" / filename).read_bytes()
        if filename.endswith(".gz"):
            data = gzip.decompress(data)
        cases = set(
            re.findall(rb"(\w+ [0-9a-f]{8}) got=[0-9a-f]{8} want=([0-9a-f]{8})\b", data)
        )
        if len(cases) != n:
            raise ValueError(f"changed historical coverage in {filename}")
        found.update(a + b" " + b for a, b in cases)
    if len(found) != 74:
        raise ValueError("changed historical overlap")
    return found


def check(data, required):
    records = data.splitlines()
    if not required.issubset(records):
        raise ValueError("missing historical input or changed answer")
    if hashlib.sha256(data).hexdigest() != VECTORS:
        raise ValueError("changed regression corpus")


def panels(data):
    """Each original pair in a uniform panel and in every lane of two rotations."""
    rows = data.splitlines()[:-1]
    halves = {r.split()[0]: r for r in rows if r.split()[1] == b"3f000000"}
    output = []
    for case in rows:
        name = case.split()[0]
        half = halves[name]
        output.extend([case] * 16)
        for lane in range(16):
            panel = [half] * 16
            panel[lane] = case
            output.extend(panel)
            # NaNs are a separate domain rule for all functions. Use
            # both quiet and signaling inputs and check outputs by class.
            panel[(lane + 1) % 16] = name + b" 7f800001 7fc00000"
            panel[(lane - 1) % 16] = name + b" ffc12345 7fc00000"
            output.extend(panel)
    if len(output) != 99264:
        raise ValueError("incomplete lane panels")
    encoded = b"\n".join([*output, b"end 99264\n"])
    if hashlib.sha256(encoded).hexdigest() != PANELS:
        raise ValueError("changed lane arrangement")
    return encoded


def audit():
    data = (HERE / "regression.vectors").read_bytes()
    required = witnesses()
    check(data, required)
    # Preserve record count, function sequence and valid expected values.
    # Neither historical coverage nor the fixed digest may disappear.
    for bad, cause in (
        (
            data.replace(b"j1f 00000007 00000003", b"j1f 3f000000 3e781539"),
            "historical",
        ),
        (
            data.replace(b"exp2f 3f000000 3fb504f3", b"exp2f 00000000 3f800000"),
            "corpus",
        ),
    ):
        try:
            check(bad, required)
        except ValueError as err:
            if cause not in str(err):
                raise
            continue
        raise ValueError("accepted substituted regression case")
    return data


def run(driver, width, data, count):
    result = subprocess.run([driver], input=data, stdout=subprocess.PIPE, check=False)
    expected = f"binary32 lanes={width}\nchecked={count} wrong=0 signaling_outputs=0\n"
    if result.returncode or result.stdout != expected.encode():
        sys.stderr.buffer.write(result.stdout[:4096])
        raise ValueError("incomplete or failed regression run")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", nargs="?", type=Path)
    parser.add_argument("--lanes", type=int, choices=(1, 4, 16))
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    data = audit()
    mixed = panels(data)
    if args.emit:
        sys.stdout.buffer.write(mixed)
        return
    if not args.driver or not args.lanes:
        parser.error("expected driver and --lanes")
    run(args.driver, args.lanes, data, 188)
    run(args.driver, args.lanes, mixed, 99264)
    print(f"binary32 lanes={args.lanes}")
    print("checked=188 wrong=0 signaling_outputs=0")
    print("Historical witnesses=74 panel words=99264 wrong=0 signaling_outputs=0")


if __name__ == "__main__":
    main()
