"""Run disjoint half-open binary32 ranges and validate retained coverage."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from cases import FUNCTIONS

BINARY = Path("build/oracle")
DOMAIN = 1 << 32
SUMMARY = re.compile(
    r"checked=(\d+) wrong=(\d+) unresolved=(\d+) refined=(\d+) signaling_outputs=(\d+)"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate(log, count):
    lines = log.splitlines()
    match = SUMMARY.fullmatch(lines[-1]) if lines else None
    if not match:
        raise ValueError("missing oracle summary")
    n, wrong, unresolved, refined, signaling = map(int, match.groups())
    if (
        n != count
        or refined > n
        or signaling > n
        or wrong + unresolved
        or len(lines) != 1
    ):
        raise ValueError(f"uncertified shard: {lines[-1]}")


def shard(directory, function, binary, start, stop, verify):
    command = [str(BINARY), function, f"{start:x}", f"{stop:x}"]
    identity = {"command": command, "sha256": binary, "schema": 1}
    path = directory / f"{function}-{start:08x}-{stop:08x}.json"
    if path.exists() or verify:
        record = json.loads(path.read_text())
        log = record["log"]
        if record != {**identity, "log": log, "log_sha256": digest(log.encode())}:
            raise ValueError(f"stale or damaged shard: {path}")
        validate(log, stop - start)
        return
    with tempfile.TemporaryFile(mode="w+") as output:
        result = subprocess.run(command, stdout=output, check=False)
        output.seek(0)
        if result.returncode:
            for _, line in zip(range(10), output, strict=False):
                print(line.rstrip())
            raise ValueError(f"failed shard: {command}")
        log = output.read()
    validate(log, stop - start)
    if digest(BINARY.read_bytes()) != binary:
        raise ValueError("binary changed during execution")
    record = {**identity, "log": log, "log_sha256": digest(log.encode())}
    with tempfile.NamedTemporaryFile(mode="w", dir=directory, delete=False) as tmp:
        json.dump(record, tmp, sort_keys=True)
        tmp.write("\n")
    os.replace(tmp.name, path)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("function", choices=FUNCTIONS)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--begin", type=lambda s: int(s, 16), default=0)
    parser.add_argument("--end", type=lambda s: int(s, 16), default=DOMAIN)
    parser.add_argument("--bits", type=int, default=20, help="log2 words per shard")
    parser.add_argument(
        "--verify", action="store_true", help="require existing records"
    )
    args = parser.parse_args()
    if not (0 <= args.begin < args.end <= DOMAIN and 0 <= args.bits <= 32):
        parser.error("invalid half-open range or shard size")
    binary = digest(BINARY.read_bytes())
    if not args.verify:
        args.directory.mkdir(parents=True, exist_ok=True)
    cursor = args.begin
    while cursor < args.end:
        stop = min(args.end, cursor + (1 << args.bits))
        shard(args.directory, args.function, binary, cursor, stop, args.verify)
        cursor = stop
    if digest(BINARY.read_bytes()) != binary:
        raise ValueError("binary changed during verification")
    print(
        f"{args.function} [{args.begin:x},{cursor:x}) checked={cursor - args.begin} binary={binary}"
    )


if __name__ == "__main__":
    run()
