"""Check the common packet predictions and the raw Metal transcript."""

import argparse
import hashlib
import json
import re
from datetime import UTC, datetime
from pathlib import Path

import packet_capture as capture

RECORD = Path("tests/oracle/evidence/packet-metal.json")
ARCHIVE = "905ec87902092e962eb74e3d6173338b77740d66f3b323328652f9d09eae2121"


def prediction(*, sine):
    """One complete zero-byte class, then one quiet representative of each tag."""
    words = 32
    tags = 1 << 23
    low = tags // 256
    classes = 1 + words * low
    rows = classes + words * (low - 2) + tags
    guards = words * ((rows + 8191) // 8192)
    # A silent label plus 255 forced labels. The extra volume gives
    # the least possible number of distinguishable private messages.
    free = (1 + words * tags + 255 * words) // (1 + 255 * words)
    op = "cuda-sine" if sine else "metal-log"
    # Discarding the canonical tag of one sign loses one quiet input
    # per position. The last code has both quiet and signaling forms.
    return (
        f"packets {op} rows={rows} lanes={words * rows} guards={guards} "
        f"low={classes} free={free} drop-positive={words if sine else 0} "
        f"drop-negative={0 if sine else words} truncate=2"
    )


def timestamp(text):
    t = datetime.fromisoformat(text)
    if t.tzinfo != UTC or t.isoformat(timespec="microseconds") != text:
        raise ValueError("packet timestamp")
    return t


def read(data):
    row = json.loads(data)
    if (
        type(row) is not dict
        or capture.canonical(row) != data
        or row.keys()
        != {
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
            "binaries",
            "stdout",
        }
        or type(row["schema"]) is not int
        or row["schema"] != 1
        or not all(
            isinstance(row[k], str) and row[k].strip()
            for k in row.keys() - {"schema", "commands", "sources", "binaries"}
        )
        or not isinstance(row["binaries"], dict)
    ):
        raise ValueError("packet schema")
    if not re.fullmatch("[0-9a-f]{40}", row["revision"]) or row[
        "sources"
    ] != capture.sources(Path.cwd()):
        raise ValueError("packet sources")
    if (
        row["commands"] != [*capture.COMPILE, capture.RUN]
        or not row["compiler"].startswith("Apple clang version ")
        or not re.fullmatch(r"Apple M[1-9][0-9]*(?: [A-Za-z]+)?", row["cpu"])
        or not re.fullmatch(r"3\.\d+\.\d+", row["python"])
    ):
        raise ValueError("packet compiler or platform")
    binaries = row["binaries"]
    if (
        binaries.keys() != {"scalar.o", "packets"}
        or not all(
            isinstance(h, str) and re.fullmatch("[0-9a-f]{64}", h)
            for h in binaries.values()
        )
        or len(set(binaries.values())) != 2
    ):
        raise ValueError("packet build")
    if not timestamp(row["start"]) < timestamp(row["sweep"]) < timestamp(row["end"]):
        raise ValueError("packet chronology")
    expected = f"device {row['cpu']}\n{prediction(sine=False)}\ncomplete\n"
    if row["stdout"] != expected:
        raise ValueError("packet predictions")
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("record", nargs="?", type=Path, default=RECORD)
    path = p.parse_args().record
    data = path.read_bytes()
    row = read(data)
    digest = hashlib.sha256(data).hexdigest()
    if path.resolve() == RECORD.resolve() and digest != ARCHIVE:
        raise ValueError("changed Metal packet archive")
    print(f"Metal packet record {row['cpu']} sha256={digest}")
    print(prediction(sine=False))


if __name__ == "__main__":
    main()
