"""Expected results for the machine and backend checks in hosted CI.

Keep these inventories independent of the test drivers. In particular, a
driver which drops its last case can exit successfully with a shorter list.
"""

import re


def _hlo(width, functions, size, theorems, files, edits):
    """Each edit must reach the text reader and the generated-source check."""
    name = f"math{width}.mlir"
    for what, line, module in edits:
        prefix = f"{name}: planted a change of {what}: "
        yield prefix + f"{name} differs from the build in line {line} after the comment"
        yield prefix + (
            f"AsIf/TPU/HLO/Text{width}/{module}.lean differs from what `write` makes"
        )
    yield (
        f"{name}: {functions} functions and the head, {size} bytes, are in the build with "
        f"{theorems} theorems, and {files} files are as written"
    )


def _public(stems):
    return " ".join(f"as_if_{s}_cr" for s in stems.split())


# Both architectures have the first three helper proofs and two public ones.
HELPERS = ("asif_m64_normalize", "asif_m64_cbrt_search", "asif_m64_cbrt_guess")
SHORT = tuple(f"{arch} {fn}" for arch in ("x86", "arm64") for fn in HELPERS)

BY_TARGET: dict[str, tuple[str, ...]] = {
    "machine-stops": (
        "Stop diagnostics agree on 10 functions",
        "without a branch with two targets: found by behind, choice, ptx",
        "without an unknown register in a jump: found by settle",
        "without `Cfg.loose`: found by loose",
        "without an imported function: found by import",
        "without an unknown register at the end: found by observed",
    ),
    "machine-ptx": (
        "PTX controls checked stale text, dead statement, Lean limit, no end, no statement",
        "PTX asif_m64_normalize: same passes, changed found, other passes",
        "PTX asif_m64_copy: same passes, changed found, other passes",
        "PTX asif_m64_trig_above: same passes, changed found, other passes",
        (
            "9 cases end as they must: 3 found, 6 pass; 0 do not; 0 are unknown, "
            "0 of them at a limit; 0 are refused. Another change took the "
            "place of 0 more at a limit and of 0 more that are refused"
        ),
    ),
    "ptx64-lean": (
        "158 functions and 10 tables are the text of the PTX modules",
        "the check sees 14 of 14 planted defects",
        "binary64: 158 functions, 7538 instructions and 524 calls have none of the faults that ptx_rules.py lists",
        "binary64: a mov instead of one of the 86 cvta is seen each time",
        "binary32: 120 functions, 67468 instructions and 77 calls have none of the faults that ptx_rules.py lists",
        "binary32: a mov instead of one of the 96 cvta is seen each time",
        "except asif_m64_ln_term: 1 ld.param through a register",
        "except as_if_erfcxf: a path does not write %r1392 %r1393",
        "except as_if_j1f: a path does not write %r939",
        "the rules refuse 148 of 148 wrong texts",
        "each of the 60 reports in ptx_rules.py is needed for one of them",
        "docs/ptx.md has the 8 sentences with these numbers",
        # ptx_forms generates the Lean inputs. ptx_forms_record regenerates
        # them independently before comparing their hashes and the answers.
        "384 tests, 136 instructions, 349551 rows",
        "388 functions, 384 tests, 349551 rows, 4257408 bytes",
        "384 tests, 136 instructions, 349551 rows",
        "384 tests, 349551 rows: no wrong word on Tesla T4 (sm_75)",
        "the words are those of the Lean semantics now",
        "9 of 9 corrupted records are rejected",
        "38 public functions have their final theorem: "
        + _public(
            "acos acosh acospi asin asinh asinpi atan atan2 atan2f atanh atanpi cbrt cos cosh "
            "cospi exp exp10 exp2 expm1 fma fmaf fmod fmodf hypot hypotf log log10 log1p log2 "
            "pow powf rsqrt sin sinh sinpi tan tanh tanpi"
        ),
        "13 of them have the hypothesis Places: "
        + _public(
            "acos acospi asin asinpi atan atan2 atan2f atanpi cosh sinh tan tanh tanpi"
        ),
        "0 are open: none",
        "the check sees 10 of 10 planted defects",
        "the reader refuses 10 of 10 wrong texts",
    ),
    "tpu-text-proof": (
        *_hlo(
            64,
            203,
            376563,
            44,
            67,
            (
                ("an operation", 2967, "Sin"),
                ("a constant", 3063, "Tan"),
                ("a table", 1849, "ExpCore"),
            ),
        ),
        *_hlo(
            32,
            313,
            1833439,
            100,
            18,
            (
                ("an operation", 16163, "Parts11"),
                ("a constant", 17504, "Parts13"),
                ("a table", 16897, "Parts13"),
            ),
        ),
    ),
    "machine-bytes-ci": (
        *SHORT,
        (
            "34 cases end as they must: 10 found, 0 equal, 18 pass, 6 without a rule for the instruction; "
            "0 do not; 0 are refused; 0 are unknown, 0 of them at a limit. "
            "Replacements after a limit: 1, after refusal: 1. Not tried: 0 slots"
        ),
    ),
    "machine-bytes": (
        *SHORT,
        "x86 as_if_exp_cr",
        "x86 as_if_sinpi_cr",
        "x86 asif_m64_limbs",
        "x86 as_if_log2_cr",
        "x86 as_if_powf_cr",
        "arm64 as_if_exp_cr",
        "arm64 as_if_sinpi_cr",
        "arm64 asif_m64_free",
        "arm64 as_if_log_cr",
        (
            "86 cases end as they must: 26 found, 0 equal, 45 pass, 15 without a rule for the instruction; "
            "0 do not; 0 are refused; 0 are unknown, 0 of them at a limit. "
            "Replacements after a limit: 20, after refusal: 5. Not tried: 0 slots"
        ),
    ),
    "machine-bytes32": (
        "x86 as_if_eluf_cr 0x1205b 7801 same: proved",
        "x86 as_if_eluf_cr 0x1205b 7901 reverse: rejected",
        "x86 as_if_eluf_cr 0x1205b 0601 unsupported: no rule",
        "arm64 as_if_eluf_cr 0x13adc 4800f837 same: proved",
        "arm64 as_if_eluf_cr 0x13adc 4800f836 reverse: rejected",
        "arm64 as_if_eluf_cr 0x13adc 4800f800 unsupported: no rule",
    ),
    "quant-defects": (
        (
            "20 changes found, 6 controls pass, 2 without a rule for the instruction, "
            "0 do not end as they must, 0 are refused, 4 are unknown, 4 of them at a limit, 4 of these are known"
        ),
    ),
    "machine-defects": (
        (
            "84 defects: 77 found, 7 where the proof only names something that is gone, "
            "0 at a limit of Lean, 0 unexpected"
        ),
    ),
}


def unexpected(target: str, line: str) -> bool:
    """Reject contradictory reports after the exact receipts have been consumed.

    Scope this to the current recipe. An intermediate attempt can honestly
    report a limit or refusal. PTX even tests its own diagnostic for WRONG.
    """
    if target not in BY_TARGET:
        return False
    if re.match(r"^\d+ (?:cases end |changes found|defects:)", line):
        return True
    if target == "ptx64-lean":
        return line.startswith(
            (
                "binary64:",
                "binary32:",
                "except ",
                "the check sees ",
                "the rules refuse ",
                "each of the ",
                "docs/ptx.md ",
                "the words are ",
                "expected.bin ",
                "the reader refuses ",
            )
        ) or bool(
            re.match(r"^\d+ (?:functions|tests|public functions|of |are open)", line)
        )
    if target == "tpu-text-proof":
        return bool(re.match(r"^math\d+\.mlir: (?:\d+ |planted a change of )", line))
    if target == "machine-stops":
        return line.startswith(("Stop diagnostics ", "without ", "BAD "))
    if target == "machine-defects":
        return bool(re.match(r"^[\w-]+: unexpected\b", line))
    if target == "quant-defects":
        return bool(re.match(r"^\w+ \w+: (?:WRONG|UNKNOWN|refused):", line))
    if line.startswith(("WRONG:", "UNKNOWN:", "PTX ", "x86 ", "arm64 ", "planned: ")):
        return True
    return bool(re.match(r"^(?:\w+|no rule): (?:WRONG|UNKNOWN):", line))
