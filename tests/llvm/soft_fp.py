"""Regression for the Opt-to-llc target mismatch in compiler-audit.md."""

import subprocess
from pathlib import Path

from roots import PLUGIN


def compile_ir(src, pipeline):
    ir = subprocess.check_output(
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
    subprocess.run(["llc", "-filetype=null"], text=True, input=ir, check=True)
    return ir


def main():
    folder = Path(__file__).with_name("adversarial")
    for fixture, passes in (
        ("up_soft", ("as-if-up-inverse",)),
        ("odd_soft", ("as-if-odd", "as-if-bfone", "as-if-bfpack")),
    ):
        source = (folder / (fixture + ".ll")).read_text()
        for tail in (
            ',+soft-float"',
            '" "use-soft-float"="true"',
            ',+soft-float" "use-soft-float"="true"',
        ):
            example = source.replace(',+soft-float"', tail)
            baseline = compile_ir(example, "verify")
            for pipeline in passes:
                after = compile_ir(example, pipeline)
                if after != baseline:
                    raise ValueError(f"{pipeline} changed {fixture} with {tail}")
    print("software FP inputs preserved and lowered by llc")


if __name__ == "__main__":
    main()
