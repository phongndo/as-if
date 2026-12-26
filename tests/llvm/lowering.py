"""Regressions for valid IR that LLVM 23.1.5 then lowers incorrectly or rejects.

See docs/compiler-audit.md. These checks need no AVX-512 host.
"""

import re
import subprocess
from pathlib import Path

from roots import PLUGIN

FOLDER = Path(__file__).with_name("adversarial")


def transform(src, pipeline):
    return subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            f"-passes={pipeline}",
            "-verify-each",
            "-S",
        ],
        text=True,
        input=src,
    )


def expect(source, pipeline, changed, note, *, wide=None):
    before = transform(source, "verify")
    after = transform(source, pipeline)
    if (after != before) != changed:
        verb = "ignored" if changed else "changed"
        raise ValueError(f"{pipeline} {verb} {note}")
    if wide is not None:
        # Check the requirement on the rewritten function itself. Another
        # function in the same file can have its own attribute group.
        groups = re.findall(
            rf"^define void @{wide}\(.*\) #(\d+) \{{", after, re.MULTILINE
        )
        if len(groups) != 1 or not re.search(
            rf'^attributes #{groups[0]} = \{{ .*"min-legal-vector-width"="512" ',
            after,
            re.MULTILINE,
        ):
            raise ValueError(f"{pipeline} omitted 512-bit requirement on @{wide}")
    for ir in (before, after):
        subprocess.run(["llc", "-filetype=null"], text=True, input=ir, check=True)


def soft():
    for fixture, passes in (
        ("up_soft", ("as-if-up-inverse",)),
        ("odd_soft", ("as-if-odd", "as-if-bfone", "as-if-bfpack")),
    ):
        source = (FOLDER / (fixture + ".ll")).read_text()
        for tail in (
            ',+soft-float"',
            '" "use-soft-float"="true"',
            ',+soft-float" "use-soft-float"="true"',
        ):
            for pipeline in passes:
                expect(
                    source.replace(',+soft-float"', tail),
                    pipeline,
                    False,
                    f"{fixture} {tail}",
                )


def loads():
    source = (FOLDER / "bf16_load.ll").read_text()
    # Two lanes, or a value already known to be defined, are not affected.
    control = source.replace("<1 x", "<2 x")
    control = control.replace("align 2\n", "align 2, !noundef !0\n") + "\n!0 = !{}\n"
    for pipeline in ("as-if", "as-if-cuts", "as-if-divide"):
        expect(source, pipeline, False, "a BF16 load")
        expect(control, pipeline, True, "the BF16 control")


def fma_loads():
    source = (FOLDER / "bf16_fma_load.ll").read_text()
    # No freeze is needed for a defined load. Two lanes keep a vector freeze.
    defined = source.replace("align 2\n", "align 2, !noundef !0\n") + "\n!0 = !{}\n"
    pair = source.replace("<1 x", "<2 x").replace("v1bf16", "v2bf16")
    for pipeline in ("as-if-odd", "as-if-bfone", "as-if-bfpack"):
        expect(defined, pipeline, True, "a defined one-lane BF16 load")
        expect(pair, pipeline, True, "a two-lane BF16 load")
        for name in ("fma", "addend"):
            one = re.sub(rf"(?ms)^define [^\n]*@(?!{name}\()\w+\(.*?^}}\n", "", source)
            expect(one, pipeline, False, f"the one-lane BF16 load in @{name}")


def width():
    source = (FOLDER / "zmm_width.ll").read_text()
    for pipeline, function in (("as-if-up-inverse", "inverse"), ("as-if-odd", "fma")):
        expect(source, pipeline, True, "the 512-bit fixture", wide=function)


def main():
    soft()
    loads()
    fma_loads()
    width()
    print("soft-float, BF16 load and vector-width fixtures lower correctly")


if __name__ == "__main__":
    main()
