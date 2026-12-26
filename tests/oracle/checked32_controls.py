"""Ask the kernel to distinguish equal word values with different guards.

Only the Clang syntax tree of an edited function is used. In particular
none of the undefined C examples here is run. Each control includes a
second input on which the modified calculation has to pass.
"""

import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from typing import NamedTuple

import checked32 as checked

ONE = 0x3F800000
HALF = 0x3F000000
NORMAL = 0x00800000
SITES = Counter(
    fromBits=12, fused=11, mulF=9, subI=5, andU=4, shlU=3, negF=3,
    bits=2, addF=2, mulI=2, orU=2, toU=2, addU=2, eqI=2, branch=2,
    eqU=1, leU=1, ltU=1, zeros=1, negI=1, shrU=1, toI=1, addI=1,
    shrI=1, subF=1, divF=1,
)  # fmt: skip


class Trial(NamedTuple):
    name: str
    edits: tuple[tuple[str, str], ...]
    bad: int
    good: int


TRIALS = (
    Trial(
        "zeros",
        (
            ("int lz = __builtin_clz(ax) - 8;", "int lz = count - 8;"),
            ("if (ax == 0u)", "int count = __builtin_clz(ax);\n    if (ax == 0u)"),
        ),
        0x80000000,
        1,
    ),
    Trial(
        "sum",
        (("e_unbiased + 150", "(e_unbiased + 2147483647) - 2147483497"),),
        0x40000000,
        ONE,
    ),
    Trial(
        "product",
        (
            (
                "int q = (es * 43691)",
                "int t = es * 14400000;\n    int q = (es * 43691 + (t - t))",
            ),
        ),
        ONE,
        HALF,
    ),
    Trial("left", (("((uint32_t)r << 23)", "(uint32_t)((r + 512) << 23)"),), ONE, 0),
    Trial("right", (("e_unbiased + 150", "(e_unbiased >> 0) + 150"),), HALF, ONE),
    Trial("count", (("(ax << lz)", "((ax << lz) | (0u << (lz + 9)))"),), 1, 2),
    Trial(
        "cast", (("(int)(ax >> 23) - 127", "(int)((ax >> 23) - 127u)"),), NORMAL, ONE
    ),
    # Binding still evaluates its initializer when no use follows it.
    Trial(
        "dead",
        (("float z2 = z * z;", "float dead = 1.0f / (z - z);\n    float z2 = z * z;"),),
        ONE,
        0,
    ),
    Trial(
        "choice",
        (
            (
                "int es = e_unbiased + 150;",
                "int dead = (ax == 1u) ? __builtin_clz(0u) : 0;\n    int es = e_unbiased + 150;",
            ),
        ),
        1,
        2,
    ),
)

REFUSALS = (
    (
        "mant = (ax << lz)",
        "if (ax == 7u) mant = (ax << lz)",
        "branch without initialization",
    ),
    (
        "e_unbiased = -126 - lz",
        "e_unbiased = e_unbiased - lz",
        "read without initialization",
    ),
)


def edited(edits):
    source = checked.SCALAR.read_text()
    start = source.index(f"static inline float {checked.ENTRY}(")
    stop = source.index("\n}", start)
    body = source[start:stop]
    for old, new in edits:
        if body.count(old) != 1:
            raise ValueError(f"missing or ambiguous edit {old}")
        body = body.replace(old, new)
    with tempfile.TemporaryDirectory() as tmp:
        header = Path(tmp) / checked.SCALAR.name
        header.write_text(source[:start] + body + source[stop:])
        return checked.Lower(checked.read(header)).body()


def example(name, x, passes):
    word = f"0x{x:08x}#32"
    return [
        f"example : ({name} (fp {word})).ok = {str(passes).lower()} ∧",
        f"    ({name} (fp {word})).val = (program current (fp {word})).val := by",
        "  decide +kernel",
        "",
    ]


def check_frontend():
    source, current, former = checked.render()
    if source != checked.OUTPUT.read_text():
        raise ValueError("regenerate the checked program")
    if current != SITES or former != SITES - Counter(shlU=1) + Counter(shlI=1):
        raise ValueError("operation census changed")
    for x, y, message in REFUSALS:
        try:
            edited([(x, y)])
        except checked.c.Unsupported as exc:
            if message not in str(exc):
                raise
        else:
            raise ValueError(f"accepted uninitialized use {y}")


def probes():
    yield "import AsIfReal.CbrtSource"
    yield "namespace AsIfReal.Checked32.Cbrt"
    yield ""
    yield from example("program former", HALF, False)
    yield from example("program former", ONE, True)
    for trial in TRIALS:
        name = f"probe_{trial.name}"
        if trial.name in {"dead", "choice"}:
            yield "set_option linter.unusedVariables false in"
        yield f"def {name} (v_x : F) : F :="
        yield from edited(trial.edits)
        yield ""
        yield from example(name, trial.bad, False)
        yield from example(name, trial.good, True)
    yield "end AsIfReal.Checked32.Cbrt"


def main():
    check_frontend()
    script = "\n".join(probes()) + "\n"
    subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=checked.ROOT / "real",
        input=script,
        text=True,
        check=True,
    )
    print(
        f"Cube root checked {1 + len(TRIALS)} equal-word guard changes, "
        f"their passing controls and {len(REFUSALS)} uninitialized reads"
    )


if __name__ == "__main__":
    main()
