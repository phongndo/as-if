"""Differentially compare outputs at indexed revisions with one fixed build."""

import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from revisions import PLAN, index, program
from sweep import DOMAIN, decode, digest, line, ranges

BUILD_ID = "958331e9dd7fb1660e249864f98850378b3b2c8c20672ea2ef1072fda5842160"
BITS = 26


def tasks():
    raw = PLAN.read_bytes()
    if digest(raw) != BUILD_ID:
        raise ValueError("unreviewed build identities")
    plans = json.loads(raw)["builds"]
    for row in index():
        name, rev = row["function"], row["revision"]
        entry = plans[rev]
        if entry["oracle"] != row["binary"]:
            raise ValueError(f"wrong oracle for {name}")
        for start, stop in ranges(0, DOMAIN, BITS):
            yield (name, rev, entry["comparator"], start, stop)


def arguments(task):
    name, rev, _, start, stop = task
    return [str(program(rev)), name, f"{start:x}", f"{stop:x}"]


def validate(task, raw):
    name, rev, binary, start, stop = task
    report = decode(raw)
    log = report.get("stdout")
    if not isinstance(log, str) or raw != line(
        {
            "schema": 1,
            "command": arguments(task),
            "revision": rev,
            "sha256": binary,
            "stdout": log,
            "stdout_sha256": digest(log.encode()),
        }
    ):
        raise ValueError(f"stale or damaged comparison for {task}")
    prefix = f"{name} [{start:x},{stop:x}) equal={stop - start} sum="
    if not re.fullmatch(re.escape(prefix) + r"[0-9a-f]{16}\n", log):
        raise ValueError(f"incomplete comparison for {task}")
    if int(log[len(prefix) :], 16) > (stop - start) * (DOMAIN - 1):
        raise ValueError(f"impossible output sum for {task}")


def run(directory, task, verify):
    name, rev, binary, start, _ = task
    path = directory / f"{name}-{start:08x}.json"
    if path.exists() or verify:
        data = path.read_bytes()
        validate(task, data)
        return data
    argv = arguments(task)
    check_binary(rev, binary)
    result = subprocess.run(argv, capture_output=True, check=False)
    if result.returncode or result.stderr:
        raise ValueError(f"failed {argv}: {result.returncode}, {result.stderr[:256]!r}")
    check_binary(rev, binary)
    data = line(
        {
            "schema": 1,
            "command": argv,
            "revision": rev,
            "sha256": binary,
            "stdout": result.stdout.decode("ascii"),
            "stdout_sha256": digest(result.stdout),
        }
    )
    validate(task, data)
    with tempfile.NamedTemporaryFile(dir=directory, delete=False) as tmp:
        tmp.write(data)
    os.replace(tmp.name, path)
    return data


def check_binary(rev, expected):
    if digest(program(rev).read_bytes()) != expected:
        raise ValueError(f"wrong comparator for {rev}")


def inspect(stream):
    total = 0
    manifest = hashlib.sha256()
    for task in tasks():
        data = stream.readline()
        validate(task, data)
        manifest.update(data)
        total += task[-1] - task[-2]
    if stream.read(1):
        raise ValueError("trailing comparison data")
    return f"raw comparisons={total} ledger={manifest.hexdigest()}"


def collect(args):
    work = list(tasks())
    if not args.verify:
        for rev, binary in sorted({t[1:3] for t in work}):
            check_binary(rev, binary)
        args.directory.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(run, args.directory, task, args.verify) for task in work]
        try:
            for i, future in enumerate(as_completed(futures), 1):
                future.result()
                if i % 64 == 0:
                    print(f"completed {i}/{len(work)} shards", flush=True)
        finally:
            for f in futures:
                f.cancel()
    with (
        tempfile.NamedTemporaryFile(dir=args.directory, delete=False) as tmp,
        gzip.GzipFile(filename="", fileobj=tmp, mode="wb", mtime=0) as stream,
    ):
        for f in futures:
            stream.write(f.result())
    with gzip.open(tmp.name, "rb") as stream:
        result = inspect(stream)
    os.replace(tmp.name, args.archive)
    print(result)


EXPECTED = "raw comparisons=429496729600 ledger=f7170071aa25e668450da5e38a3c971e4ae2f2e4cd49a3aa1612867e407f47ae"


def archived(path):
    with gzip.open(path, "rb") as stream:
        result = inspect(stream)
    if result != EXPECTED:
        raise ValueError("unreviewed raw comparison results")
    print(result)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, nargs="?")
    p.add_argument("archive", type=Path, nargs="?")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--verify", action="store_true", help="read existing shards only")
    p.add_argument(
        "--archived", action="store_true", help="check the reviewed archive only"
    )
    args = p.parse_args()
    if args.archived:
        if args.directory or args.archive or args.verify or args.jobs != 1:
            p.error("--archived takes no paths or execution options")
        archived(PLAN.with_name("results.gz"))
        return
    if not (args.directory and args.archive and args.jobs >= 1):
        p.error("provide a shard directory, an archive and a positive job count")
    collect(args)


if __name__ == "__main__":
    main()
