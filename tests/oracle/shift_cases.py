"""Live test of the suites with refusal at the first inadmissible shift.

The census continues after a failed guard and records all the sites that
would fail. Here the C driver gets only a policy and raw input words. It
emits one bit per entry and checks every successful result word as it runs.
"""

import subprocess
import tempfile
from pathlib import Path

import shift_decisions as decision
import shift_record as record
import shift_sweep as runner
import shift_tests as study
from scalar_words import CFLAGS, ENTRY, ORACLE, require

WIDTH = (len(ENTRY) + 7) // 8


def build(folder, archive):
    sites = runner.build(folder)
    require(sites == archive["sites"], "different shift sites")
    require(runner.binaries(folder) == archive["built"], "changed census build")
    cmd = [folder / "check", "2"]
    require(runner.controls(cmd, len(sites)) == archive["control"], "control results")
    require(
        runner.observe(cmd, "sample", len(sites)) == archive["sample"],
        "sample differs from shift archive",
    )
    target = folder / "cases"
    subprocess.run(
        [
            *CFLAGS,
            "-I" + str(folder),
            "-fsanitize=shift",
            "-fsanitize-trap=shift",
            str(ORACLE / "shift_cases.c"),
            str(folder / "candidate.o"),
            "-lm",
            "-o",
            target,
        ],
        check=True,
    )
    return target


def request(size, policies):
    # First character is site zero. A one selects the signed restriction.
    return "".join(f"{s:0{size}b}"[::-1] + "\n" for s in policies).encode()


def check_verdicts(result, words, rows, policies):
    """Return the number of strings before and after omitting each word."""
    stride = len(words) * WIDTH
    require(len(result) == stride * len(policies), "truncated or extra verdicts")
    masks = [
        (1 << (k * WIDTH * 8 + entry), mask)
        for k, word in enumerate(words)
        for entry, mask in rows[word]
    ]
    patterns = set()
    for i, signed in enumerate(policies):
        reply = int.from_bytes(result[i * stride : (i + 1) * stride], "little")
        predicted = sum(bit for bit, m in masks if m & signed)
        if reply != predicted:
            diff = reply ^ predicted
            k, entry = divmod((diff & -diff).bit_length() - 1, WIDTH * 8)
            name = ENTRY[entry] if entry < len(ENTRY) else "padding"
            raise ValueError(f"wrong verdict {name} {words[k]} policy={signed:x}")
        patterns.add(reply)
    without = []
    for k in range(len(words)):
        remove = ((1 << (WIDTH * 8)) - 1) << (k * WIDTH * 8)
        without.append(len({s & ~remove for s in patterns}))
    return len(patterns), without


def controls(exe, size):
    for mode, reason in (
        ("damage", b"scalar result changed\n"),
        ("drop", b"missing or reordered entry\n"),
    ):
        damage = subprocess.run(
            [exe, mode, "00000000"],
            input=request(size, [0]),
            capture_output=True,
            check=False,
        )
        require(
            damage.returncode == 1 and not damage.stdout and damage.stderr == reason,
            f"{mode} escaped or failed for a different reason",
        )
    words = ["80000000"]
    policies = [1 << 87]
    rows = {words[0]: [(ENTRY.index("tgammaf"), policies[0])]}
    for mode in ("compare", "suppress"):
        result = subprocess.check_output(
            [exe, mode, *words], input=request(size, policies)
        )
        try:
            check_verdicts(result, words, rows, policies)
        except ValueError as error:
            if (
                mode != "suppress"
                or str(error) != f"wrong verdict tgammaf 80000000 policy={1 << 87:x}"
            ):
                raise
        else:
            require(mode == "compare", "suppressed check escaped")


def run(exe, size, data):
    active = study.g.union(t.bad for _, t in data.entries)
    inactive = ((1 << size) - 1) ^ active
    # Include baseline, every one-site edit and all subsets of active
    # edits with every inactive edit enabled at the same time.
    policies = [0, *(1 << i for i in range(size))]
    policies.extend(inactive | s for s in decision.subsets(active))
    row = {
        f"{p.first:08x}": [(entry, t.bad) for entry, t in key]
        for key, p in data.batches.items()
    }
    fixed = study.describe(data)["vector"]
    words = fixed["all_pairs"]["inputs"]
    reply = subprocess.check_output(
        [exe, "compare", *words], input=request(size, policies)
    )
    n, reduced = check_verdicts(reply, words, row, policies)
    require(
        n == fixed["messages"] and max(reduced) < n, "incomplete or redundant suite"
    )
    total = len(policies) * len(words) * len(ENTRY)
    print(
        f"Shift refusals policies={len(policies)} words={len(words)} calls={total} "
        f"replies={n} deletions={','.join(map(str, reduced))} controls=3"
    )


def main():
    archive, _ = record.load(record.RECORD)
    full = record.observe(archive["full"], len(archive["sites"]), "full")
    with tempfile.TemporaryDirectory() as tmp:
        exe = build(Path(tmp), archive)
        controls(exe, len(archive["sites"]))
        run(exe, len(archive["sites"]), full)


if __name__ == "__main__":
    main()
