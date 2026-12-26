"""Ask Lean to compare its entire question alphabet to the measured masks."""

import subprocess

import shift_joint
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


def main():
    _, _, full, _, _ = shift_record.read(shift_record.RECORD)
    questions = masks(shift_joint.projected(full))
    require(questions == masks(shift_joint.predictions()), "different question lists")
    n = compare(questions)
    print(
        f"Shift decisions matched {len(questions)} merged masks in Lean and rejected {n} changes"
    )


if __name__ == "__main__":
    main()
