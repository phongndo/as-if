"""Inspect a finding or check its statement, review, evidence and local imports."""

import argparse
import hashlib
import re
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import NamedTuple
from urllib.parse import unquote

if __package__:
    from tools import evidence_readers, links, review_sources
else:
    import evidence_readers
    import links
    import review_sources

ROOT = Path(__file__).resolve().parents[1]
REGISTER = "docs/claim-register.md"
COVERAGE = "docs/claim-coverage.md"
INVENTORY = "tools/claims.sha256"
POLICY = (
    REGISTER,
    COVERAGE,
    "docs/methodology.md",
    "docs/research.md",
    "docs/optimization-portfolio.md",
    "VERIFICATION.md",
    "flake.nix",
    "flake.lock",
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "real/lean-toolchain",
    "real/lakefile.toml",
    "real/lake-manifest.json",
    "benchmarks/README.md",
    "benchmarks/trial.py",
    "benchmarks/pairs.py",
    "benchmarks/archives.py",
    "benchmarks/archives.sha256",
    "tools/claims.py",
    "tools/evidence_readers.py",
    "tools/leaf_contracts.py",
    "tools/lean_sources.py",
    "tools/review_sources.py",
    "tools/links.py",
)
PROOF = {"None", "Model", "Translation", "Bytes", "IR", "Certificate", "History"}
EXECUTION = {"None", "Sample", "Exhaustive", "Mixed", "Emulation", "Census"}
TIMING = {"None", "Measured", "Trial", "Excluded"}
# The two indexes use inline links with plain labels or code spans. Keep
# this small grammar explicit so the standard-library CI job can check it.
INLINE = re.compile(r"(?<![!\\])\[(?!\s*\])[^\[\]\n]+(?<!\\)" + links.LINK.pattern)
RECORDS = {".gz", ".xz", ".zst", ".json", ".jsonl", ".csv", ".tsv", ".txt"}


class Statement(NamedTuple):
    claim: str
    status: str
    limits: str
    evidence: str
    checked: str


class Review(NamedTuple):
    proof: str
    execution: str
    timing: str
    observable: str
    challenge: str


def fields(line, size):
    cells = [s.strip() for s in re.split(r"(?<!\\)\|", line[1:-1])]
    if not line.endswith("|") or len(cells) != size or not all(cells):
        raise ValueError(f"malformed row: {line[:80]}")
    return cells


def insert(rows, key, row):
    if not re.fullmatch(r"CLM-[0-9]{3}[a-z]?", key) or key in rows:
        raise ValueError(f"invalid or duplicate claim: {key}")
    rows[key] = row


def parse(register, coverage):
    claims, profiles = {}, {}
    for doc in (register, coverage):
        if "<!--" in doc or re.search(r"^\s*(?:`{3}|~~~)", doc, re.MULTILINE):
            raise ValueError(
                "keep comments and fenced examples outside the claim indexes"
            )
    for line in register.splitlines():
        if re.match(r"^\s*\|\s*CLM", line, re.IGNORECASE):
            key, *values = fields(line.strip(), 6)
            insert(claims, key, Statement(*values))
    if not claims:
        raise ValueError("empty claim register")
    active = False
    for line in coverage.splitlines():
        line = line.strip()
        if line.startswith("## "):
            active = line == "## Review by claim"
        if not active and re.match(r"^\|\s*(?:CLM-)?[0-9]", line):
            raise ValueError(f"claim outside review table: {line[:30]}")
        if (
            not active
            or not line.startswith("|")
            or line.startswith(("| ID |", "| ---"))
        ):
            continue
        number, *values = fields(line, 6)
        row = Review(*values)
        if (
            row.proof not in PROOF
            or row.execution not in EXECUTION
            or row.timing not in TIMING
        ):
            raise ValueError(f"unknown evidence class: {number}")
        if row.proof == row.execution == row.timing == "None":
            raise ValueError(f"empty classification: {number}")
        insert(profiles, "CLM-" + number, row)
    difference = claims.keys() ^ profiles.keys()
    if difference:
        raise ValueError(f"unmatched claim IDs: {sorted(difference)}")
    return claims, profiles


def check_scope(key, claim, status, proof, execution, timing):
    """Catch contradictions in the register vocabulary. A reader checks meaning."""
    status = status.lower()
    text = status + " " + claim.lower()
    if status.startswith("proved") and proof == "None":
        raise ValueError(f"{key}: missing proof classification")
    if text.startswith(("withdrawn", "corrected")) and proof != "History":
        raise ValueError(f"{key}: keep the historical verdict")
    if proof == "History" and not text.startswith(
        ("withdrawn", "corrected", "sampled counterexample")
    ):
        raise ValueError(f"{key}: historical verdict missing")
    if proof == "Bytes" and not (
        status.startswith("proved") and re.search(r"\b(bytes|decoded)\b", text)
    ):
        raise ValueError(f"{key}: no decoded image identified")
    if proof == "Translation" and "generated" not in status:
        raise ValueError(f"{key}: no generated definition identified")
    exhaustive = re.search(r"\bexhaustive(?:ly)?\b|\ball 2(?:³²|\^32) inputs\b", text)
    negated = re.search(r"\b(?:(?:not|no|never) |non[- ]?)exhaustive(?:ly)?\b", status)
    if execution in ("Exhaustive", "Mixed") and (not exhaustive or negated):
        raise ValueError(f"{key}: missing domain for exhaustive execution")
    if execution == "Mixed" and "sampl" not in text:
        raise ValueError(f"{key}: missing sampled subset")
    if "qemu" in text and execution != "Emulation":
        raise ValueError(f"{key}: emulation cannot establish hardware execution")
    if re.search(r"\bmeasured\b", status) and timing != "Measured":
        raise ValueError(f"{key}: missing measurement classification")


def artifacts(root, key, cells):
    """Collect direct links in all cells. Prose and code spans confer no ownership."""
    for cell in cells:
        if "``" in cell or cell.count("`") % 2:
            raise ValueError(f"{key}: use balanced single backticks in index cells")
        visible = links.CODE.sub("code", cell)
        found = INLINE.findall(visible)
        if len(found) != visible.count("]("):
            raise ValueError(f"{key}: use visible inline links with nonempty labels")
        for link in found:
            if link.startswith(("https://", "http://", "#")):
                continue
            name, _, anchor = unquote(link).partition("#")
            path = (root / "docs" / name).resolve()
            if not path.is_relative_to(root) or not path.is_file():
                raise ValueError(f"{key}: missing local evidence file {name}")
            if anchor and path.suffix == ".md" and anchor not in links.anchors(path):
                raise ValueError(f"{key}: no such heading {link}")
            yield path.relative_to(root)


@dataclass(frozen=True)
class Finding:
    statement: Statement
    review: Review
    files: tuple[Path, ...]
    readers: tuple[evidence_readers.Reader, ...]


def load(root=ROOT):
    root = root.resolve()
    register = (root / REGISTER).read_text()
    coverage = (root / COVERAGE).read_text()
    claims, profiles = parse(register, coverage)
    groups = evidence_readers.by_claim(root, claims)
    links.anchors.cache_clear()
    findings = {}
    owned = {Path("docs/README.md"), *map(Path, POLICY)}
    for key, row in sorted(claims.items()):
        review = profiles[key]
        check_scope(
            key, row.claim, row.status, review.proof, review.execution, review.timing
        )
        direct = set(artifacts(root, key, (row.evidence,)))
        if not any(path.suffix != ".md" for path in direct):
            raise ValueError(f"{key}: link a direct artifact for review")
        if review.proof in {"Bytes", "Translation", "Model"} and not any(
            path.suffix == ".lean" for path in direct
        ):
            raise ValueError(f"{key}: link the Lean model or narrow the proof class")
        if review.timing == "Measured" and not any(p.suffix in RECORDS for p in direct):
            raise ValueError(f"{key}: link the measurement record")
        readers = groups.get(key, ())
        if review.timing == "Measured" and not readers:
            raise ValueError(f"{key}: assign an offline reader to the measurement")
        files = direct.union(artifacts(root, key, (*row[:3], row.checked, *review)))
        # The archive check always runs first. Its script and result apply
        # to the whole evidence tree and are pinned once in POLICY.
        files.update(
            r.script for r in readers if r.command != evidence_readers.ARCHIVES
        )
        findings[key] = Finding(row, review, tuple(sorted(files)), readers)
        owned.update(files)

    # A link in the introduction must not hide a new, unclassified study.
    outside = coverage.partition("## Pages outside the register")[2]
    entries = [line for line in outside.splitlines() if line.startswith("|")]
    owned.update(artifacts(root, COVERAGE, entries))
    pages = {p.relative_to(root) for p in (root / "docs").rglob("*.md")}
    if missing := sorted(str(p) for p in pages - owned):
        raise ValueError(f"unclassified pages: {missing}")
    return findings


def policy_digest(root):
    """Bind shared assumptions once, without coupling unrelated claim edits."""
    digest = hashlib.sha256()
    shared = evidence_readers.read(root)[evidence_readers.ARCHIVES]
    digest.update(shared.identity())
    for name in POLICY:
        data = (root / name).read_bytes()
        if name in (REGISTER, COVERAGE):
            # Keep each ID in its original section. The row's own digest
            # covers the statement, scope, evidence and challenge.
            prefix = "CLM-" if name == REGISTER else ""
            data = re.sub(
                rf"(?m)^([ \t]*\|[ \t]*{prefix}\d{{3}}[a-z]?[ \t]*\|).*$",
                r"\1",
                data.decode(),
            ).encode()
        digest.update(name.encode() + b"\0" + hashlib.sha256(data).digest())
    return digest.hexdigest()


def cited_sources(findings):
    return {
        p for f in findings.values() for p in f.files if review_sources.is_source(p)
    }


def file_hashes(findings, root=ROOT):
    """Keep the graph and file contents local to a single review snapshot."""
    edges = review_sources.graph(root, cited_sources(findings))

    @cache
    def digest(path):
        with (root / path).open("rb") as source:
            return hashlib.file_digest(source, "sha256").digest()

    for key, finding in findings.items():
        paths = review_sources.reachable(edges, finding.files)
        yield key, {path: digest(path) for path in paths}


def inventory(root=ROOT):
    rows = {"POLICY": policy_digest(root)}
    findings = load(root)
    for key, hashes in file_hashes(findings, root):
        finding = findings[key]
        cells = (*finding.statement, *finding.review)
        digest = hashlib.sha256("\0".join(cells).encode())
        for reader in finding.readers:
            if reader.command != evidence_readers.ARCHIVES:
                digest.update(reader.identity())
        for path, contents in hashes.items():
            digest.update(str(path).encode() + b"\0" + contents)
        rows[key] = digest.hexdigest()
    return rows


def verify(root=ROOT):
    actual = inventory(root)
    expected = {}
    for line in (root / INVENTORY).read_text().splitlines():
        digest, key = line.split()
        if key == "POLICY" and key not in expected:
            expected[key] = digest
        else:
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
    return len(actual) - 1


def describe(key, finding):
    row, review = finding.statement, finding.review
    return "\n".join(
        (
            f"{key}  {row.claim}",
            f"  Observable   {review.observable}",
            f"  Verdict      {row.status}",
            f"  Limits       {row.limits}",
            f"  Challenge    {review.challenge}",
            f"  Proof        {review.proof}",
            f"  Execution    {review.execution}",
            f"  Timing       {review.timing}",
            f"  Evidence     {row.evidence}",
            f"  Checked      {row.checked}",
            "  Offline readers" if finding.readers else "  No offline replay assigned",
            *(f"    {reader.command}" for reader in finding.readers),
            "  Direct files",
            *(f"    {p}" for p in finding.files),
        )
    )


def affected(findings, path, root=ROOT):
    """Only direct dependents. Use impact to include the import paths."""
    target = (root / path).resolve().relative_to(root.resolve())
    hits = [
        key
        for key, finding in findings.items()
        if (finding.readers and target == Path(evidence_readers.MANIFEST))
        or any(f == target or target in f.parents for f in finding.files)
    ]
    if any(
        Path(name) == target or target in Path(name).parents
        for name in (*POLICY, evidence_readers.MANIFEST)
    ):
        hits.insert(0, "POLICY")
    return hits


def impact(findings, path, root=ROOT):
    """Display a reason for review, without treating an import as proof use."""
    target = (root / path).resolve().relative_to(root.resolve())
    direct = affected(findings, target, root)
    paths = review_sources.import_paths(root, target, cited_sources(findings))
    for key in direct:
        yield key, ()
    for key, finding in findings.items():
        if key in direct:
            continue
        candidates = [paths[p] for p in finding.files if p in paths]
        if candidates:
            yield key, min(candidates, key=len)


def replay(key, root=ROOT):
    """Refuse stale reviews before invoking any reader from the manifest."""
    findings = load(root)
    if key not in findings:
        raise ValueError(f"unknown claim {key}")
    finding = findings[key]
    if not finding.readers:
        raise ValueError(f"{key}: no offline replay assigned. Inspect --show {key}")
    verify(root)
    print(key, finding.statement.claim)
    print(f"Limits  {finding.statement.limits}")
    for reader in finding.readers:
        print(f"$ {reader.command}", flush=True)
        print(reader.run(root).decode(), end="")
    print(f"{key}  Archive and reader outputs match the review.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--inventory",
        action="store_true",
        help="print candidate hashes after reviewing the affected entries",
    )
    mode.add_argument(
        "--show",
        metavar="ID",
        help="read one finding, including its limits and challenge",
    )
    mode.add_argument(
        "--inputs",
        metavar="ID",
        help="print SHA-256 hashes of this claim's files and local dependencies",
    )
    mode.add_argument(
        "--readers",
        action="store_true",
        help="list the claims with pinned offline readers",
    )
    mode.add_argument(
        "--replay",
        metavar="ID",
        help="verify the review, archive bytes and pinned outputs for one finding",
    )
    mode.add_argument(
        "--affected",
        metavar="PATH",
        help="find direct references to a file or directory in the checkout",
    )
    mode.add_argument(
        "--impact",
        metavar="PATH",
        help="trace dependencies through Lean and Python imports and quoted native includes",
    )
    args = parser.parse_args()
    try:
        if args.inventory:
            for key, digest in inventory().items():
                print(digest, key)
        elif args.readers:
            for key, finding in load().items():
                if finding.readers:
                    print(key, finding.review.timing, finding.statement.claim)
        elif args.replay is not None:
            replay("CLM-" + args.replay.removeprefix("CLM-"))
        elif args.show is not None or args.inputs is not None:
            number = args.show if args.show is not None else args.inputs
            key = "CLM-" + number.removeprefix("CLM-")
            findings = load()
            if key not in findings:
                raise ValueError(f"unknown claim {key}")
            if args.inputs is not None:
                for _, hashes in file_hashes({key: findings[key]}):
                    for path, digest in hashes.items():
                        print(digest.hex(), path, sep="  ")
            else:
                print(describe(key, findings[key]))
        elif args.affected is not None:
            findings = load()
            for key in affected(findings, args.affected):
                if key == "POLICY":
                    print("POLICY Review shared assumptions and evidence definitions.")
                else:
                    print(key, findings[key].statement.claim)
        elif args.impact is not None:
            findings = load()
            for key, route in impact(findings, args.impact):
                source = " -> ".join(map(str, route)) or "direct reference"
                print(key, source)
        else:
            print(f"Review index matches {verify()} registered claims")
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
