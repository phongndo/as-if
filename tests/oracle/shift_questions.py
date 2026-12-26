"""Ask Lean to compare its entire question alphabet to the measured masks."""

import subprocess

import shift_joint
import shift_plans
import shift_record
from scalar_words import require


def masks(batches):
    questions = set()
    for entries in batches:
        mask = 0
        for _, negative, overflow in entries:
            mask |= negative | overflow
        questions.add(mask)
    return [
        [i for i in range(m.bit_length()) if m & (1 << i)] for m in sorted(questions)
    ]


def compare(questions):
    # One dropped question, one fused question replaced by an easier
    # constituent, and a second occurrence of a legal question.
    edited = [list(m) if m != [85, 101] else [101] for m in questions]
    controls = (questions[:-1], edited, questions + questions[:1])
    prelude = "import AsIfReal.ShiftQuestions\nopen AsIfReal.ShiftQuestions\n"
    statements = [
        f"example : queries.map mask = {questions} := by decide +kernel",
        *(
            f"example : queries.map mask ≠ {wrong} := by decide +kernel"
            for wrong in controls
        ),
    ]
    subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        input=prelude + "\n".join(statements) + "\n",
        cwd="real",
        text=True,
        check=True,
    )
    return len(controls)


def strategies():
    """Share equal continuations when emitting the finite trees for Lean."""
    source = [
        "import AsIfReal.ShiftMean",
        "open AsIfReal.ShiftQuestions AsIfReal.ShiftMean",
        "inductive Schedule where",
        "  | stop",
        "  | node (sites : List Nat) (no yes : Schedule)",
        "  deriving DecidableEq",
        "def erase : Tree → Schedule",
        "  | .done _ => .stop",
        "  | .ask _ q k => .node (mask q) (erase (k false)) (erase (k true))",
    ]
    symbols = {None: "Schedule.stop"}

    def emit(node):
        if node not in symbols:
            no, yes = emit(node.fail), emit(node.passed)
            name = f"step{len(symbols)}"
            source.append(
                f"def {name} : Schedule := .node {list(node.sites)} {no} {yes}"
            )
            symbols[node] = name
        return symbols[node]

    tested = 0
    for budget, tree in zip(
        ("eleven", "twelve", "thirteen"), shift_plans.plans().values(), strict=True
    ):
        correct = emit(tree)
        swapped = emit(shift_plans.Node(tree.sites, tree.passed, tree.fail))
        source.append(f"example : erase (plan .{budget}) = {correct} := by rfl")
        source.append(f"example : {correct} ≠ {swapped} := by decide +kernel")
        tested += 1
    return "\n".join(source) + "\n", tested


def main():
    _, _, full, _, _ = shift_record.read(shift_record.RECORD)
    questions = masks(shift_joint.projected(full))
    require(questions == masks(shift_joint.predictions()), "different question lists")
    n = compare(questions)
    programs, count = strategies()
    subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        input=programs,
        cwd="real",
        text=True,
        check=True,
    )
    print(
        f"Shift schedules matched {count} Lean strategies and rejected {count} branch swaps"
    )
    print(
        f"Shift decisions matched {len(questions)} merged masks in Lean and rejected {n} changes"
    )


if __name__ == "__main__":
    main()
