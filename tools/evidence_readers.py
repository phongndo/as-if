"""Reviewed offline readers shared by CI and single-finding replay.

Each line identifies a command by its entire argument vector. Two spaces
separate the digest, command and optional list of findings. The digest
covers stdout including the final newline. The code and manifest are
trusted in the same sense as the Makefile. Markdown is never executed.
"""

import hashlib
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

MANIFEST = "tools/evidence.sha256"
ARCHIVES = "python3 -BO benchmarks/archives.py"


@dataclass(frozen=True)
class Reader:
    digest: str
    command: str
    claims: tuple[str, ...]

    @property
    def script(self) -> Path:
        return Path(self.command.split()[2])

    def identity(self) -> bytes:
        """Pin every argument and the expected output for review."""
        return b"\0" + self.command.encode() + b"\0" + self.digest.encode()

    def run(self, root: Path) -> bytes:
        result = subprocess.run(
            self.command.split(), cwd=root, stdout=subprocess.PIPE, check=False
        )
        if result.returncode:
            raise ValueError(f"reader exited {result.returncode}: {self.command}")
        actual = hashlib.sha256(result.stdout).hexdigest()
        if actual != self.digest:
            raise ValueError(f"changed reader output ({actual}): {self.command}")
        return result.stdout


def read(root: Path) -> dict[str, Reader]:
    root = root.resolve()
    readers = {}
    for line in (root / MANIFEST).read_text().splitlines():
        sha, _, rest = line.partition("  ")
        command, sep, ids = rest.partition("  ")
        if (
            not re.fullmatch("[0-9a-f]{64}", sha)
            or not re.fullmatch(
                r"python3 -BO? (?:benchmarks|tools|tests)/(?:\w+/)*\w+\.py"
                r"(?: [-A-Za-z0-9_][A-Za-z0-9_./-]*)*",
                command,
            )
            or ".." in command
            or (
                sep
                and not re.fullmatch(r"CLM-[0-9]{3}[a-z]?(?: CLM-[0-9]{3}[a-z]?)*", ids)
            )
        ):
            raise ValueError(f"bad evidence inventory: {line}")
        if command in readers:
            raise ValueError(f"duplicate evidence reader: {command}")
        reader = Reader(sha, command, tuple(ids.split()))
        if len(set(reader.claims)) != len(reader.claims):
            raise ValueError(f"duplicate claim on reader: {command}")
        script = root / reader.script
        if script.resolve() != script or not script.is_file():
            raise ValueError(f"missing or indirect reader: {reader.script}")
        readers[command] = reader
    if ARCHIVES not in readers or readers[ARCHIVES].claims:
        raise ValueError("expected the shared benchmark archive check")
    return readers


def by_claim(root: Path, claims) -> dict[str, tuple[Reader, ...]]:
    """Bind each finding to its readers and their shared archive check."""
    readers = read(root)
    groups = {}
    for reader in readers.values():
        for key in reader.claims:
            if key not in claims:
                raise ValueError(f"unregistered claim {key} on {reader.command}")
            groups.setdefault(key, [readers[ARCHIVES]]).append(reader)
    return {key: tuple(group) for key, group in groups.items()}
