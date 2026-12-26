"""Run a benchmark driver in short parts and keep them as one archive.

Other programs on a shared host void about one session a minute, and trial.py then
rejects all of it. So a long session is split. Each part is a session of its own, with its
own manifest, and all limits of trial.py hold for it. The driver gets `--part I --out DIR`.
A part holds whole comparisons with all their seeds, as record.py requires.
A part is repeated only if the driver excluded it for its host, which it decides without
looking at a time. Each excluded part stays in OUT/rejected and is counted in the archive.
"""

import argparse
import gzip
import io
import json
import re
import subprocess
import tarfile
import time
from pathlib import Path

import resample
from record import load, name_ok, require, unique_fields, validate

resample.use()

HOST = ("competing CPU activity", "measuring thread contention")


def rejected(out):
    """The reason for each excluded part, in the order of the tries."""
    found = []
    for path in (out / "rejected").glob("*/manifest.json"):
        part, turn = map(int, path.parent.name.split("-"))
        m = json.loads(path.read_bytes(), object_pairs_hook=unique_fields)
        require(m["status"] == "excluded", f"{path.parent} was not excluded")
        found.append({"part": part, "try": turn, "reason": m["reason"]})
    return sorted(found, key=lambda r: (r["part"], r["try"]))


def run(out, count, tries, seconds, command, *, host=HOST):
    """Run the missing parts. True if all are there."""
    end = time.monotonic() + seconds
    (out / "rejected").mkdir(parents=True, exist_ok=True)
    turns = [sum(r["part"] == i for r in rejected(out)) for i in range(count)]
    longest = 0.0
    for part in range(count):
        manifest = out / str(part) / "manifest.json"
        target = out / str(part)
        if target.exists():
            require(manifest.is_file(), f"part {part} has no manifest")
            status = json.loads(manifest.read_bytes(), object_pairs_hook=unique_fields)[
                "status"
            ]
            require(status == "complete", f"part {part} is {status}")
            continue
        while True:
            if turns[part] >= tries or time.monotonic() + longest > end:
                return False
            begin = time.monotonic()
            code = subprocess.run(
                [*command, "--part", str(part), "--out", str(target)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            longest = max(longest, time.monotonic() - begin)
            # Setup and ABI checks can fail before a Session exists.
            # Report their diagnostics and never interpret a partial run
            # as a host exclusion or a completed part.
            try:
                m = json.loads(manifest.read_bytes(), object_pairs_hook=unique_fields)
            except (OSError, ValueError) as exc:
                raise ValueError(
                    f"part {part} failed without a valid manifest (exit {code.returncode})\n"
                    f"{code.stderr[-2000:]}"
                ) from exc
            if code.returncode == 0:
                require(m["status"] == "complete", f"part {part} is {m['status']}")
                print(f"part {part}: {len(m['runs'])} comparisons", flush=True)
                break
            reason = m.get("reason", "")
            if m["status"] != "excluded" or not reason.startswith(host):
                raise ValueError(f"part {part} failed\n{code.stderr[-2000:]}")
            target.rename(out / "rejected" / f"{part}-{turns[part]}")
            turns[part] += 1
            print(f"part {part}: excluded, {reason[:60]}", flush=True)
    return True


def save(out, count, path, check=validate):
    """One archive with the files of each part, and the list of excluded ones."""
    files = {"rejected.json": json.dumps(rejected(out), indent=1).encode()}
    for part in range(count):
        found = load(out / str(part))
        check(found)
        files |= {f"{part}/{name}": data for name, data in found.items()}
    with (
        path.open("xb") as raw,
        gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as packed,
        tarfile.open(fileobj=packed, mode="w", format=tarfile.USTAR_FORMAT) as tar,
    ):
        for name in sorted(files):
            item = tarfile.TarInfo(name)
            item.size = len(files[name])
            tar.addfile(item, io.BytesIO(files[name]))


def load_parts(path, check=validate, *, host=HOST):
    """The validated manifests of all parts in order, and the excluded ones."""
    parts, excluded = {}, None
    with tarfile.open(path, mode="r:gz") as source:
        for item in source:
            require(item.isfile(), f"{path}: {item.name} is no file")
            member = source.extractfile(item)
            if member is None:
                raise ValueError(f"{path}: unreadable part {item.name}")
            with member:
                data = member.read()
            if item.name == "rejected.json":
                require(excluded is None, "two lists of excluded parts")
                excluded = json.loads(data, object_pairs_hook=unique_fields)
                continue
            number, _, name = item.name.partition("/")
            require(
                re.fullmatch("0|[1-9][0-9]*", number)
                and name_ok(name)
                and name not in parts.setdefault(int(number), {}),
                f"{path}: unexpected {item.name}",
            )
            parts[int(number)][name] = data
    require(sorted(parts) == list(range(len(parts))) and parts, "a part is missing")
    require(
        excluded is not None
        and all(r["part"] in parts and r["reason"].startswith(host) for r in excluded),
        "invalid list of excluded parts",
    )
    return [check(parts[i]) for i in range(len(parts))], excluded


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("count", type=int)
    p.add_argument("--save", type=Path, help="write a new archive of all parts")
    p.add_argument("--tries", type=int, default=20, help="for each part")
    p.add_argument("--seconds", type=float, default=600, help="start no part after")
    p.add_argument("command", nargs="*", help="the driver, after --")
    a = p.parse_args()
    if bool(a.save) == bool(a.command) or a.count < 1:
        p.error("give --save or a driver")
    if a.save:
        save(a.out, a.count, a.save)
    elif not run(a.out, a.count, a.tries, a.seconds, a.command):
        raise SystemExit("parts are missing")


if __name__ == "__main__":
    main()
