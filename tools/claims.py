"""Validate the review index and identify changes that require a new reading."""

import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTER = "docs/claim-register.md"
COVERAGE = "docs/claim-coverage.md"
INVENTORY = "tools/claims.sha256"
PROOF = {"None", "Model", "Translation", "Bytes", "IR", "Certificate", "History"}
EXECUTION = {"None", "Sample", "Exhaustive", "Mixed", "Emulation", "Census"}
TIMING = {"None", "Measured", "Trial", "Excluded"}
LINK = re.compile(r"\]\(([^)#\s]+)")


def fields(line, size):
    cells = [s.strip() for s in re.split(r"(?<!\\)\|", line[1:-1])]
    if not line.endswith("|") or len(cells) != size or not all(cells):
        raise ValueError(f"malformed row: {line[:60]}")
    return cells


def insert(rows, key, row):
    if not re.fullmatch(r"CLM-\d{3}[a-z]?", key) or key in rows:
        raise ValueError(f"invalid or duplicate claim: {key}")
    rows[key] = row


def parse(register, coverage):
    claims, profiles = {}, {}
    for line in register.splitlines():
        if re.match(r"^\s*\|\s*CLM-", line):
            key, *values = fields(line.strip(), 6)
            insert(claims, key, values)
    if not claims:
        raise ValueError("empty claim register")
    active = False
    for line in coverage.splitlines():
        if line.startswith("## "):
            active = line == "## Review by claim"
        if (
            not active
            or not line.startswith("|")
            or line.startswith(("| Claims |", "| ---"))
        ):
            continue
        ids, proof, run, timing, question = fields(line, 5)
        if proof not in PROOF or run not in EXECUTION or timing not in TIMING:
            raise ValueError(f"unknown evidence class: {ids}")
        if proof == run == timing == "None":
            raise ValueError(f"empty classification: {ids}")
        for number in ids.split(", "):
            insert(profiles, "CLM-" + number, [proof, run, timing, question])
    difference = claims.keys() ^ profiles.keys()
    if difference:
        raise ValueError(f"unmatched claim IDs: {sorted(difference)}")
    return claims, profiles


def check_scope(key, claim, status, proof, execution, timing):
    """Catch contradictions in the register vocabulary. A reader checks meaning."""
    status = status.lower()
    text = status + " " + claim.lower()
    if text.startswith(("withdrawn", "corrected")) and proof != "History":
        raise ValueError(f"{key}: keep the historical verdict")
    if proof == "Bytes" and not (
        status.startswith("proved") and re.search(r"\b(bytes|decoded)\b", text)
    ):
        raise ValueError(f"{key}: no decoded image identified")
    if proof == "Translation" and "generated" not in status:
        raise ValueError(f"{key}: no generated definition identified")
    if execution in ("Exhaustive", "Mixed") and not re.search(
        r"\bexhaustive\b|\ball 2(?:³²|\^32) inputs\b", text
    ):
        raise ValueError(f"{key}: missing domain for exhaustive execution")
    if execution == "Mixed" and "sampl" not in text:
        raise ValueError(f"{key}: missing sampled subset")
    if "qemu" in text and execution != "Emulation":
        raise ValueError(f"{key}: emulation cannot establish hardware execution")
    if text.startswith("measured") and timing == "None" and execution == "None":
        raise ValueError(f"{key}: missing measurement classification")


def inventory(root=ROOT):
    register = (root / REGISTER).read_text()
    coverage = (root / COVERAGE).read_text()
    claims, profiles = parse(register, coverage)
    # A new study page must have an owner even before its first accepted result.
    pages = {
        p.relative_to(root / "docs").as_posix() for p in (root / "docs").rglob("*.md")
    }
    linked = set(LINK.findall(register + "\n" + coverage))
    missing = pages - linked - {"claim-register.md", "claim-coverage.md"}
    if missing:
        raise ValueError(f"unclassified pages: {sorted(missing)}")
    rows = {}
    for key, row in sorted(claims.items()):
        claim, status, _limits, evidence, _checked = row
        proof, execution, timing, _challenge = profiles[key]
        check_scope(key, claim, status, proof, execution, timing)
        digest = hashlib.sha256("\0".join([*row, *profiles[key]]).encode())
        # Direct artifacts only. Nested dependencies belong to the study checks.
        for name in sorted(set(LINK.findall(evidence))):
            if ":" in name:
                continue
            path = (root / "docs" / name).resolve()
            if not path.is_relative_to(root.resolve()) or not path.exists():
                raise ValueError(f"{key}: missing local evidence {name}")
            if path.is_file():
                digest.update(hashlib.sha256(path.read_bytes()).digest())
        rows[key] = digest.hexdigest()
    return rows


def verify(root=ROOT):
    actual = inventory(root)
    expected = {}
    for line in (root / INVENTORY).read_text().splitlines():
        digest, key = line.split()
        insert(expected, key, digest)
    changed = [
        k
        for k in sorted(expected.keys() | actual.keys())
        if expected.get(k) != actual.get(k)
    ]
    if changed:
        raise ValueError(
            f"review statement, scope and evidence for {', '.join(changed)}"
        )
    return len(actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--inventory",
        action="store_true",
        help="print the candidate inventory for review",
    )
    args = parser.parse_args()
    try:
        if args.inventory:
            for key, digest in inventory().items():
                print(digest, key)
        else:
            print(f"Review index matches {verify()} registered claims")
    except ValueError as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
