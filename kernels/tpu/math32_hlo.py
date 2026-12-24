"""StableHLO text of the binary32 functions, in unsigned integer operations only.

The definitions of `AsIf/MathCore/Source.lean` go through the translator of math64_hlo.py. They use
binary32 arithmetic, and a TPU rounds neither its quotients nor its square roots correctly, has no
fused operation and takes subnormal numbers as 0. So each `fadd`, `fmul`, `fmaf`, `fdiv` and `sqrtf`
is a call of an integer function, `SOFT32` there. docs/hlo.md has the measurements.
"""

import re

from math64_hlo import LANES, ROOT, SOFT, SOFT32, library, read_module

# Steps of the loops whose number depends on the lane, where the branch that has the loop is taken:
# 0 < y < 44 for tgamma (`AsIf.MathCore.pos_code`) and y < 10 for lgamma. The other two are exact.
BOUNDS = {
    "asif_tgamma_pos_df": [2, 41],
    "asif_lgamma_pos_df": [8],
    "asif_e1e_gt_df": [36, 16],
    "as_if_lambert_w0f_cr": [4],
}
COMMENT = [
    "Written by kernels/tpu/math32_hlo.py from AsIf/MathCore/Source.lean. Do not edit.",
    "In each lane @as_if_f_cr is AsIf.MathCore.as_if_f_cr, with the binary32 arithmetic of @soft32_*.",
    "A function that takes a table has the name of the table and the constant arguments in its name.",
]


def load():
    defs, structs, tables = {}, {"DF": [("hi", ("W",)), ("lo", ("W",))]}, {}
    for part in ("Base", "Wide", "Fma"):
        read_module(
            (ROOT / f"AsIf/Math64/Source/{part}.lean").read_text(),
            defs,
            structs,
            tables,
        )
    read_module(SOFT, defs, structs, tables)
    read_module(SOFT32, defs, structs, tables)
    read_module((ROOT / "AsIf/MathCore/Source.lean").read_text(), defs, structs, tables)
    return defs, structs, tables


def names():
    """The functions of the core. `sincosf` is not there, and its halves are `sinf` and `cosf`."""
    text = (ROOT / "tests/oracle/functions.inc").read_text()
    return re.findall(r"FUNCTION\((\w+)\)", text)


def generate(jobs=None, lanes=LANES):
    return library(
        load(),
        BOUNDS,
        [(n, None) for n in names()] if jobs is None else jobs,
        COMMENT,
        lanes,
    )
