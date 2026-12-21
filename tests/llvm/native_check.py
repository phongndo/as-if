"""Structural and execution controls for four bounded C comparison tests.

IR here is canonical text from the pinned opt -verify-each, before
default<O3>. This is a test for pass engagement, not a semantics proof.
"""

import argparse
import re
import subprocess
from collections import Counter
from pathlib import Path

INVENTORY = {
    "hypot": {"hypotf": 13, "hypot": 3, "hypot3f": 1},
    "cbrt": {"cbrtf": 17, "cbrt": 8},
    "explog": {
        "llvm.exp.f32": 6,
        "llvm.exp.f64": 2,
        "llvm.exp2.f32": 2,
        "llvm.exp2.f64": 1,
        "llvm.log.f32": 4,
        "llvm.log.f64": 2,
        "llvm.log2.f32": 2,
        "llvm.log2.f64": 1,
    },
    "actgate": {
        "erf": 2,
        "erff": 4,
        "llvm.exp.f32": 14,
        "llvm.exp.f64": 4,
        "llvm.tanh.f32": 4,
        "llvm.tanh.f64": 2,
    },
}
END = {
    "hypot": "LLVM as-if-hypot native differential test PASS (const/runtime r, selected predicates, branch 2-FMA, 3D hypot3, ties, specials)",
    "cbrt": "cbrt-native: 4903750 comparisons verified with 0 mismatches",
    "explog": "explog-native: 30928625 comparisons matched the sampled reference",
    "actgate": "actgate-native: 49630148 comparisons matched the sampled reference",
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def functions(text):
    rows = re.findall(
        r"^define [^\n@]*@(\w+)\([^\n]*\{\n(.*?)^}", text, re.DOTALL | re.MULTILINE
    )
    result = dict(rows)
    require(
        len(result) == len(rows) == len(re.findall("^define ", text, re.MULTILINE)),
        "invalid or repeated definition",
    )
    return result


def calls(body):
    result = re.findall(r"\bcall [^\n@]*@([\w.]+)\(", body)
    require(
        len(result) == len(re.findall(r"\b(?:call|invoke|callbr) ", body)),
        "unparsed call",
    )
    return result


def verify(family, before, after):
    src, dst = functions(before), functions(after)
    require(src.keys() == dst.keys(), "changed definition set")
    inventory = Counter()
    for name, old in src.items():
        new = dst[name]
        if family == "cbrt" and name == "opt_f32_lt_nan":
            require(new.strip() == old.strip() == "ret i32 0", "NaN constant control")
            continue
        original = calls(old)
        require(len(original) == 1, f"{name} input call")
        inventory.update(original)
        target = original[0]
        remaining = [
            op
            for op in calls(new)
            if op
            not in {"llvm.fma.f32", "llvm.fma.f64", "llvm.fabs.f32", "llvm.fabs.f64"}
        ]
        if family == "hypot" and (
            target in {"hypot", "hypot3f"} or name.startswith("hypot_branch_f32_")
        ):
            prefix = "asif.hypot3" if target == "hypot3f" else "asif.hypot"
            label = re.escape(prefix)
            guard = re.search(
                rf"br i1 %asif\.amb(?:\.all)?, label %{label}\.slow, label %{label}\.merge,",
                new,
            )
            slow = new.index(f"\n{prefix}.slow:")
            merge = new.index(f"\n{prefix}.merge:")
            require(
                guard is not None
                and guard.start() < slow < merge
                and f"%{prefix}.res = phi i1 [ %asif.fast," in new[merge:],
                f"{name} missing guard",
            )
            if target == "hypotf":
                require(
                    not remaining and "fpext float" in new[slow:merge],
                    f"{name} missing inline fallback",
                )
            else:
                require(
                    remaining == [target]
                    and f"@{target}(" in new[slow:merge]
                    and "%asif.slow.cmp" in new[merge:],
                    f"{name} cold call",
                )
        else:
            require(not remaining and old != new, f"{name} no elimination")
    require(inventory == INVENTORY[family], f"{family} changed coverage: {inventory}")


def check(family):
    prefix = Path("build", family + "_native")
    source = prefix.with_suffix(".before.ll").read_text()
    after = prefix.with_suffix(".pass.ll").read_text()
    verify(family, source, after)
    changes = [(source, source), ("", ""), (source, "")]
    if family == "hypot":
        guards = list(re.finditer(r"br i1 %asif\.amb(?:\.all)?,", after))
        require(len(guards) == 6, "guard inventory")
        for g in guards:
            changes.append(
                (source, after[: g.start()] + "br i1 true," + after[g.end() :])
            )
    for old, new in changes:
        try:
            verify(family, old, new)
        except ValueError:
            continue
        raise ValueError(f"{family} accepted inactive or damaged pass")
    print(f"{family} C fixture checked before default<O3>")


def execute(family):
    output = subprocess.check_output([f"build/test-{family}-llvm"], text=True)
    lines = output.splitlines()
    require(
        lines and lines[-1] == END[family] and lines.count(END[family]) == 1,
        f"{family} missing or duplicated completion record",
    )
    print(output, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=INVENTORY)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    (execute if args.execute else check)(args.family)
