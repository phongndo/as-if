"""Live test of the suites with refusal at the first inadmissible shift.

The census continues after a failed guard and records all the sites that
would fail. Here the C driver gets only a policy and raw input words. It
checks every successful result word as it runs. The three adaptive protocols receive one
bit per individual call, a vector of refusals per word, or a single
merged pass bit per word.
"""

import subprocess
import tempfile
from pathlib import Path

import sample_link
import shift_decisions as decision
import shift_plans as plans
import shift_record as record
import shift_sweep as runner
import shift_tests as study
import shift_vector_plan as vector
from scalar_words import CFLAGS, ENTRY, ORACLE, require

WIDTH = (len(ENTRY) + 7) // 8


def build(folder, archive):
    with sample_link.environment():
        sites = runner.build(folder)
    require(sites == archive["sites"], "different shift sites")
    sample_link.verify(runner.binaries(folder), archive["built"], "check")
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


def follow(steps, size, ask):
    """The next word depends only on earlier answer bits, never the policy.

    Batch independent runs requesting the same word. The oracle gets a word
    and row indices and writes exactly one Boolean per row.
    """
    paths = [""] * size
    pending = list(range(size))
    while pending:
        groups = {}
        for index in pending:
            if word := steps.get(paths[index]):
                groups.setdefault(word, []).append(index)
        pending = []
        for word, indices in groups.items():
            reply = ask(word, indices)
            require(len(reply) == len(indices), "wrong number of merged verdicts")
            for index, answer in zip(indices, reply, strict=True):
                require(answer in (0, 1), "non-Boolean merged verdict")
                paths[index] += str(answer)
            pending.extend(indices)
    return paths


def calls(full, count, ask):
    """Read each singleton, then ask about 96 only if 101 was waived."""
    witnesses = {
        mask: (entry, f"{word:08x}")
        for (word, entry), (mask,) in dict(study.positions(full))["call"].items()
    }
    active = study.g.union(witnesses)
    window, norm = 1 << 96, 1 << 101
    require(active.bit_count() == 15 and window not in witnesses, "unexpected sites")
    require(
        study.g.essential(witnesses)
        == set(study.g.bits(active ^ window)) | {window | norm},
        "unexpected questions",
    )

    def probe(mask, rows):
        result = ask(witnesses[mask], rows)
        require(
            len(result) == len(rows) and all(x in (0, 1) for x in result),
            "bad single-call response",
        )
        return result

    # Use the input order, never the policy itself, to route replies.
    answers = [0] * count
    for bit in study.g.bits(active ^ window):
        response = probe(bit, range(count))
        for i, value in enumerate(response):
            answers[i] |= value * bit

    more = [i for i, bits in enumerate(answers) if bits & norm]
    for i, value in zip(more, probe(window | norm, more), strict=True):
        answers[i] |= value * window
    return answers, 14 * count + len(more)


def single(exe, size, full, policies):
    encoded = request(size, policies)
    lines = encoded.splitlines(keepends=True)

    def ask(query, indices):
        entry, word = query
        return subprocess.check_output(
            [exe, "call", str(entry), word], input=b"".join(lines[i] for i in indices)
        )

    observed, total = calls(full, len(policies), ask)
    family = {t.bad for _, t in full.entries}
    active = study.g.union(family)
    require(
        observed == [study.g.support(family, active & ~p) for p in policies],
        "single-call answer disagrees with the census",
    )
    print(
        f"Shift calls policies={len(policies)} replies={len(set(observed))} calls={total}"
    )


def per_entry(exe, size, full, policies):
    first = subprocess.check_output(
        [exe, "compare", *vector.PREFIX], input=request(size, policies)
    )
    indices = vector.follow(first, len(policies))
    last = subprocess.check_output(
        [exe, "compare", vector.EXTRA],
        input=request(size, [policies[i] for i in indices]),
    )
    total, classes, short = vector.verify(full, policies, first, last)
    print(
        f"Shift vectors policies={len(policies)} replies={classes} "
        f"seven={short} words={total} calls={len(ENTRY) * total}"
    )


def adaptive(exe, size, full, policies):
    by_mask = plans.questions(full)
    encoded = request(size, policies)
    rows = [encoded[i : i + size + 1] for i in range(0, len(encoded), size + 1)]

    def ask(word, indices):
        return subprocess.check_output(
            [exe, "ask", word], input=b"".join(rows[i] for i in indices)
        )

    scores = {}
    for depth, tree in plans.plans().items():
        steps = plans.schedule(tree, by_mask)
        paths = follow(steps, len(rows), ask)
        total, leaves = plans.verify(paths, policies, steps, by_mask, depth)
        require(leaves == 900, "missing behavior")
        scores[depth] = total

    summary = " ".join(f"d{d}={n}" for d, n in scores.items())
    print(
        f"Shift adaptive policies={len(policies)} replies=900 {summary} "
        f"calls={len(ENTRY) * sum(scores.values())}"
    )


def run(exe, size, data):
    active = study.g.union(t.bad for _, t in data.entries)
    inactive = ((1 << size) - 1) ^ active
    # Include baseline, every one-site edit and all subsets of active
    # edits with every inactive edit enabled at the same time.
    policies = [0, *(1 << i for i in range(size))]
    assignments = [inactive | s for s in decision.subsets(active)]
    policies.extend(assignments)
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
    single(exe, size, data, assignments)
    per_entry(exe, size, data, assignments)
    adaptive(exe, size, data, assignments)


def main():
    archive, _ = record.load(record.RECORD)
    full = record.observe(archive["full"], len(archive["sites"]), "full")
    with tempfile.TemporaryDirectory() as tmp:
        exe = build(Path(tmp), archive)
        controls(exe, len(archive["sites"]))
        run(exe, len(archive["sites"]), full)


if __name__ == "__main__":
    main()
