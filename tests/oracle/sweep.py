"""Run disjoint half-open binary32 ranges and validate retained coverage."""

import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import batched
from pathlib import Path

from cases import FUNCTIONS

DOMAIN = 1 << 32
SUMMARY = re.compile(
    r"checked=(\d+) wrong=(\d+) unresolved=(\d+) refined=(\d+) signaling_outputs=(\d+)"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate(record, command, binary, count):
    log = record["log"]
    if record != {
        "command": command,
        "sha256": binary,
        "schema": 1,
        "log": log,
        "log_sha256": digest(log.encode()),
    }:
        raise ValueError(f"stale or damaged shard: {command}")
    match = SUMMARY.fullmatch(log.removesuffix("\n"))
    if not match:
        raise ValueError("missing or malformed oracle summary")
    n, wrong, unresolved, refined, signaling = map(int, match.groups())
    if n != count or refined > n or signaling > n or wrong + unresolved:
        raise ValueError(f"uncertified shard: {log}")
    return refined, signaling


def line(record):
    return (json.dumps(record, sort_keys=True) + "\n").encode()


def shard(path, command, binary, count, verify):
    if path.exists() or verify:
        record = json.loads(path.read_bytes())
    else:
        with tempfile.TemporaryFile(mode="w+") as output:
            result = subprocess.run(command, stdout=output, check=False)
            output.seek(0)
            if result.returncode:
                for _, text in zip(range(10), output, strict=False):
                    print(text.rstrip())
                raise ValueError(f"failed shard: {command}")
            log = output.read()
        if digest(Path(command[0]).read_bytes()) != binary:
            raise ValueError("binary changed during execution")
        record = {
            "command": command,
            "sha256": binary,
            "schema": 1,
            "log": log,
            "log_sha256": digest(log.encode()),
        }
        validate(record, command, binary, count)
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
            tmp.write(line(record))
        os.replace(tmp.name, path)
    return validate(record, command, binary, count), record


def ranges(begin, end, bits):
    for start in range(begin, end, 1 << bits):
        yield start, min(end, start + (1 << bits))


def summarize(records):
    manifest = hashlib.sha256()
    refined = signaling = 0
    for (r, s), record in records:
        manifest.update(line(record))
        refined += r
        signaling += s
    return (
        f"refined={refined} signaling_outputs={signaling} ledger={manifest.hexdigest()}"
    )


def inspect(path, function, begin, end, bits):
    # Never execute a binary or follow a path named by retained data.
    with gzip.open(path, "rb") as stream:
        first = json.loads(stream.readline())
        binary = first["sha256"]
        program = first["command"][0]
        if not re.fullmatch("[0-9a-f]{64}", binary) or not isinstance(program, str):
            raise ValueError("bad execution identity")

        def verified():
            for index, (start, stop) in enumerate(ranges(begin, end, bits)):
                command = [program, function, f"{start:x}", f"{stop:x}"]
                record = first if not index else json.loads(stream.readline())
                yield validate(record, command, binary, stop - start), record
            if stream.read(1):
                raise ValueError("unexpected extra shard")

        return binary, summarize(verified())


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("function", choices=FUNCTIONS)
    parser.add_argument(
        "directory", type=Path, help="shard directory or .gz ledger to inspect"
    )
    parser.add_argument("--begin", type=lambda s: int(s, 16), default=0)
    parser.add_argument("--end", type=lambda s: int(s, 16), default=DOMAIN)
    parser.add_argument("--bits", type=int, default=20, help="log2 words per shard")
    parser.add_argument(
        "--jobs", type=int, default=1, help="concurrent reference processes"
    )
    parser.add_argument("--binary", type=Path, default=Path("build/oracle"))
    parser.add_argument(
        "--archive", type=Path, help="write a compressed ledger after verification"
    )
    parser.add_argument(
        "--verify", action="store_true", help="require existing records"
    )
    args = parser.parse_args()
    if not (
        0 <= args.begin < args.end <= DOMAIN and 0 <= args.bits <= 32 and args.jobs > 0
    ):
        parser.error("invalid range, shard size or job count")
    desc = (
        f"{args.function} [{args.begin:x},{args.end:x}) checked={args.end - args.begin}"
    )
    if args.directory.is_file():
        if not args.verify or args.archive:
            parser.error("use --verify to inspect a saved ledger")
        binary, summary = inspect(
            args.directory, args.function, args.begin, args.end, args.bits
        )
        print(f"{desc} binary={binary} {summary}")
        return

    binary = digest(args.binary.read_bytes())
    if not args.verify:
        args.directory.mkdir(parents=True, exist_ok=True)

    def task(interval):
        start, stop = interval
        command = [str(args.binary), args.function, f"{start:x}", f"{stop:x}"]
        path = args.directory / f"{args.function}-{start:08x}-{stop:08x}.json"
        return shard(path, command, binary, stop - start, args.verify)

    def ordered():
        # Bound queued work even for a long sweep with small shards.
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for batch in batched(
                ranges(args.begin, args.end, args.bits), 4 * args.jobs
            ):
                yield from pool.map(task, batch)

    if args.archive:
        with tempfile.TemporaryFile(dir=args.directory) as tmp:
            with gzip.GzipFile(fileobj=tmp, mode="wb", mtime=0) as stream:

                def retain():
                    for stats, record in ordered():
                        stream.write(line(record))
                        yield stats, record

                summary = summarize(retain())
            tmp.seek(0)
            packed = tmp.read()
    else:
        summary = summarize(ordered())
        packed = None
    if digest(args.binary.read_bytes()) != binary:
        raise ValueError("binary changed during verification")
    if args.archive and packed is not None:
        with args.archive.open("xb") as output:
            output.write(packed)
    print(f"{desc} binary={binary} {summary}")


if __name__ == "__main__":
    run()
