"""Check the exact set and bytes of reviewed benchmark evidence, offline."""

import argparse
import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE / "evidence"
INVENTORY = HERE / "archives.sha256"


def listing(root):
    lines = []
    for p in sorted(root.rglob("*")):
        if p.is_symlink() or not (p.is_file() or p.is_dir()):
            raise ValueError(f"unexpected evidence path {p}")
        if p.is_file():
            name = p.relative_to(root).as_posix()
            if any(c.isspace() for c in name):
                raise ValueError(f"ambiguous evidence name {name!r}")
            with p.open("rb") as f:
                sha = hashlib.file_digest(f, "sha256").hexdigest()
            lines.append(f"{sha}  {name}\n")
    if not lines:
        raise ValueError("empty evidence directory")
    return "".join(lines).encode("utf-8")


def verify(root, expected):
    found = listing(root)
    if found != expected:
        changed = set(found.splitlines()) ^ set(expected.splitlines())
        names = sorted({line[66:] for line in changed})
        raise ValueError(f"evidence changed or inventory out of order: {names}")
    return hashlib.sha256(found).hexdigest()


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--list", action="store_true", help="print proposed inventory")
    if arg.parse_args().list:
        print(listing(ROOT).decode(), end="")
    else:
        sha = verify(ROOT, INVENTORY.read_bytes())
        print(f"Verified benchmark evidence tree {sha}")


if __name__ == "__main__":
    main()
