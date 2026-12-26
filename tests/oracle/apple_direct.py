"""Verify the Apple word comparisons, including all per-batch controls.

With no path require the recorded pair. With a path check a newly acquired
apple-direct.gz against the current sources and the same word predictions.
The GPU and Arm answers were compared on the device host. The cross-host
check here sees only the same scalar sums as ports_record.py.
"""

import argparse
import gzip
import hashlib
import json
import re
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path

import apple_capture as capture
import ports_record
from apple_domain import BATCH, quiet
from cases import FUNCTIONS

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.math32_history import before_shift

HERE = Path("tests/oracle")
RECORDS = HERE / "evidence"
FIRST = RECORDS / "apple-words.gz"
SECOND = RECORDS / "apple-direct.gz"
REVISIONS = (
    "2080553153f1c0927c1931bbd0eb1e16dd6a6d10",
    "57dae535a1470633fc1d41fdd409b7f3410ebb05",
)
ARCHIVES = {
    REVISIONS[0]: "87cc9db4e7138969cc6f7bf018dedf955840944757baefb66e38a576a82db8c3",
    REVISIONS[1]: "8cc074e65924d481e02829fc8f948f905553a5877d5fe350ff3c94a0541c8e29",
}
FIXED = {
    "erfinvf",
    "normcdfinvf",
    "rcbrtf",
    "erfcinvf",
    "tgammaf",
    "lgammaf",
    "j0f",
    "j1f",
    "y0f",
    "y1f",
}
MASK = (1 << 64) - 1
TILE = 4096


def require(ok, message):
    if not ok:
        raise ValueError(message)


def earlier_sources():
    """Undo the host experiment extension and two unsigned shift fixes."""
    table = {}
    for name in capture.FILES:
        data = before_shift(name, Path(name).read_bytes())
        if name == "tests/oracle/apple_direct.m":
            diff = RECORDS / "revisions/apple-direct.patch"
            data = subprocess.check_output(
                ["patch", "--batch", "--fuzz=0", "-s", "-o", "-", name],
                input=diff.read_bytes(),
            )
        table[name] = hashlib.sha256(data).hexdigest()
    return table


def utc(value):
    """Accept exactly the UTC representation apple_capture.now writes."""
    time = datetime.fromisoformat(value)
    require(
        time.tzinfo == UTC and time.isoformat(timespec="microseconds") == value,
        "noncanonical Apple timestamp",
    )
    return time


def metadata(line, expected, revision):
    m = json.loads(line)
    require(
        isinstance(m, dict) and capture.canonical(m) == line,
        "noncanonical Apple metadata",
    )
    required = {
        "schema",
        "revision",
        "commands",
        "sources",
        "compiler",
        "sdk",
        "os",
        "build",
        "cpu",
        "python",
        "start",
        "sweep",
        "end",
        "binary",
    }
    require(
        m.keys() == required and type(m["schema"]) is int and m["schema"] == 1,
        "Apple schema",
    )
    require(m["commands"] == [*capture.COMPILE, *capture.RUN], "Apple commands")
    require(m["sources"] == expected, "Apple sources")
    require(
        re.fullmatch("[0-9a-f]{40}", m["revision"])
        and (revision is None or revision == m["revision"]),
        "Apple revision",
    )
    require(re.fullmatch("[0-9a-f]{64}", m["binary"]), "Apple binary")
    require(
        m["compiler"].startswith("Apple clang version ")
        and m["cpu"].startswith("Apple M"),
        "Apple build identity",
    )
    for key in ("sdk", "os", "build", "python"):
        require(isinstance(m[key], str) and m[key].strip(), f"missing Apple {key}")
    start, sweep, end = (utc(m[k]) for k in ("start", "sweep", "end"))
    require(start < sweep < end, "Apple chronology")
    return m


def mix(z):
    """Delta of the historical scalar sum when replacing the first input."""
    z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9 & MASK
    z = (z ^ z >> 27) * 0x94D049BB133111EB & MASK
    return z ^ z >> 31


def controls(raw):
    # The first input is +0, whose sinf word and contribution are both 0.
    # Each lane compares the same corrupted scalar. An equal signaling NaN
    # fails class equality but passes an unqualified bitwise comparison.
    labels = (
        "clean",
        "zero",
        "hole",
        "scalar",
        "signal",
        "payload",
        "omit",
        "repeat",
        "input",
        "lane0",
        "lane1",
        "lane2",
        "lane3",
    )
    for label in labels:
        first = {
            "scalar": 1,
            "signal": 0x7F800001,
            "payload": 0x7FC00000,
            "input": (1 << 32) + 1,
        }.get(label, 0)
        checksum = (0x041098BBFDEF73C2 + mix(first)) & MASK
        payload = int(label == "payload")
        missing = int(label in {"omit", "repeat"})
        row = (
            f"{label} sinf 00000000 {TILE} {int(label == 'input')} {missing} "
            f"{payload} {checksum:016x}"
        )
        for j in range(5):
            checked = TILE - int(j == 4 and label == "omit")
            wrong = label in {"scalar", "signal"} or (
                label in {"hole", "zero"} if j == 4 else label == f"lane{j}"
            )
            row += f" {checked}/{int(wrong)}/{payload}"
        if raw:
            changed = label in {"zero", "hole", "scalar", "payload"}
            row += f" 0/0 {TILE}/{int(changed)}"
        yield row
    if raw:
        # The control tile at 0xffc00000 contains 32 input NaNs. erfinvf must ignore
        # a message even when the dropped bits would change a different function.
        for label in ("tag", "no-sign", "no-low", "wrong-function"):
            fixed = label == "wrong-function"
            name = "erfinvf" if fixed else "exp2f"
            count, checksum = (
                (2080, "0e1bb24d53c2472e") if fixed else (32, "c53638e30eb41775")
            )
            yield (
                f"{label} {name} ffc00000 {TILE} 0 0 {count} {checksum}"
                + f" {TILE}/0/0" * 4
                + f" {TILE}/0/{0 if fixed else 32} 32/32 {TILE}/{int(label != 'tag')}"
            )
        # Half the tile is negative. The positive half adds sixteen
        # NaNs. Flipping every path at one negative finite input leaves
        # all of the other comparisons, counts and sums unchanged.
        for label in ("log-clean", "log-shared", "log-cpu", "log-device"):
            host, device = int(label == "log-cpu"), int(label == "log-device")
            shared = int(label == "log-shared")
            yield (
                f"{label} logf ffc00000 {TILE} 0 0 2064 c5a1f3ea95ecea6a"
                + f" {TILE}/0/{host}" * 4
                + f" {TILE}/0/{32 + device} 32/32 {TILE}/{host + device}"
                + f" 2064/{host + shared}/{device + shared}"
            )


def batch(line, name, index, raw):
    """Require every observable separately. Only the scalar sum is variable."""
    fields = line.split(" ")
    label = f"{name} batch {index}"
    require(
        len(fields) == (15 + int(name == "logf") if raw else 13)
        and re.fullmatch("[0-9a-f]{16}", fields[7]),
        f"invalid row for {label}",
    )
    nan_inputs = 65536 - int(index in {127, 255})
    # The only NaN input with positive sign and zero low payload is
    # 0x7fc00000. Its low bits put it in batch 127 under the slot map.
    changed = 0 if name in FIXED else nan_inputs - int(index == 127)
    expected = (
        f"clean {name} {index:02x}000000 {BATCH} 0 0 {quiet(name, index)} {fields[7]}"
        + f" {BATCH}/0/0" * 4
        + f" {BATCH}/0/{changed}"
    )
    if raw:
        expected += f" {nan_inputs}/{nan_inputs} {BATCH}/0"
        if name == "logf":
            expected += f" {quiet(name, index)}/0/0"
    require(line == expected, f"wrong {label}: {line}")
    return int(fields[7], 16), changed


def transcript(data, source_hashes, scalar, *, raw, revision=None):
    header, sep, body = data.partition(b"\n")
    require(sep and body.endswith(b"\n"), "unterminated Apple record")
    m = metadata(header + sep, source_hashes, revision)
    lines = iter(body[:-1].decode("ascii").split("\n"))
    device = "device " + m["cpu"]
    require(next(lines, None) == device, "Apple control device")
    for expected in controls(raw):
        require(
            next(lines, None) == expected, f"wrong Apple control {expected.split()[0]}"
        )
    require(next(lines, None) == device, "Apple sweep device")
    require(
        len(set(FUNCTIONS)) == len(FUNCTIONS) == 100 and FIXED < set(FUNCTIONS),
        "Apple function inventory",
    )
    common, changed = [], 0
    for name in FUNCTIONS:
        checksum = 0
        for index in range(256):
            line = next(lines, "")
            value, difference = batch(line, name, index, raw)
            checksum += value
            changed += difference
            common.append(value)
        require(
            f"{checksum & MASK:016x}" == scalar[name],
            f"Apple vs x86 scalar sum for {name}",
        )
    require(next(lines, None) is None, "trailing Apple comparisons")
    return m, common, changed


def verify(path, scalar, *, raw=True, revision=None):
    data = gzip.decompress(path.read_bytes())
    inputs = capture.sources() if raw else earlier_sources()
    result = transcript(data, inputs, scalar, raw=raw, revision=revision)
    digest = hashlib.sha256(data).hexdigest()
    if revision is not None:
        require(digest == ARCHIVES.get(revision), "changed Apple archive")
    print(f"{path.name} batches={len(result[1])} sha256={digest}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", type=Path)
    args = parser.parse_args()
    ports = json.loads(ports_record.RECORD.read_bytes())
    scalar = ports_record.digests("x86-64", ports["x86-64"]["results"])
    if args.path:
        _, _, changed = verify(args.path, scalar)
    else:
        a, sums, count = verify(FIRST, scalar, raw=False, revision=REVISIONS[0])
        b, current, changed = verify(SECOND, scalar, revision=REVISIONS[1])
        for key in ("compiler", "sdk", "os", "build", "cpu", "python", "commands"):
            require(a[key] == b[key], f"Apple pair differs on {key}")
        require(
            utc(a["end"]) < utc(b["start"]) and a["binary"] != b["binary"],
            "Apple capture pair",
        )
        require(
            sums == current and count == changed, "Apple per-batch summaries differ"
        )
    words = len(FUNCTIONS) << 32
    print(
        f"Apple per sweep Metal={words} NEON={4 * words} different_quiet_words={changed}"
    )
    print(
        f"Apple raw reconstruction checked {words} words with a shared 23-bit message"
    )
    predicted = sum(quiet("logf", i) for i in range(256))
    print(f"Apple logf raw predictions checked {predicted} inputs on both processors")


if __name__ == "__main__":
    main()
