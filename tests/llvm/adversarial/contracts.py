"""Exercise positive and refusal cases for each named math pass in isolation."""

import argparse
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).parent
PASSES = dict(
    line.split()
    for line in """hypot hypotf
cbrt cbrtf
explog expf
actgate tanhf
rsqrt sqrtf
sigmoid as_if_sigmoidf_cr
atan atanf
asin-acos asinf
sinh-cosh sinhf
asinh-atanh asinhf
expm1-log1p expm1f
exp2m1-log2p1 exp2m1f
exp10m1-log10p1 exp10m1f
inv-trigpi asinpif
softplus softplusf
normcdf normcdff
erfinv erfinvf
rcbrt rcbrtf
lgamma lgammaf
bessel-i cyl_bessel_i0f
bessel-k cyl_bessel_k0f
logit logitf
trigamma trigammaf
lambertw lambert_w0f
expint e1f
gaussian as_if_exp_neg_sqf_cr
charbonnier as_if_rsqrt1pf_cr
cardinal as_if_log1p_div_xf_cr
prob as_if_sigmoid_derivf_cr
dist as_if_norm_pdf_f_cr
century as_if_sechf_cr
exp10-log10 exp10f
acosh acoshf
erfc erfcf
tanh-erf tanhf""".splitlines()
)
TAG = '"as-if-math"="rne-v1"'
PURE = "memory(none) nounwind willreturn"
CASES = [
    "positive",
    "unmarked",
    "readonly",
    "effect",
    "throws",
    "diverges",
    "nobuiltin",
    "strict",
    "strictcall",
    "contract",
    "fastcmp",
    "metadata",
    "bundle",
    "convergent",
    "shared",
    "denormal",
    "unknowncontract",
]


def fixture(p, mode):
    attr = PURE
    tag = TAG
    args = "float %x"
    before = after = extra = caller = call_flags = cmp_flags = ""
    if p == "lgamma":
        before = "%a = call float @llvm.fabs.f32(float %x)"
        args = "float %a"
    elif p == "hypot":
        args += ", float %z"
    elif p == "rsqrt":
        after = "%q = fdiv float 1.0, %y"
    if mode == "unmarked":
        tag = ""
    if mode == "unknowncontract":
        tag = '"as-if-math"="future"'
    if mode == "effect":
        attr = "nounwind willreturn"
    if mode == "readonly":
        attr = attr.replace("none", "read")
    if mode == "throws":
        attr = "memory(none) willreturn"
    if mode == "diverges":
        attr = "memory(none) nounwind"
    if mode == "strict":
        caller = "strictfp"
    if mode == "strictcall":
        attr += " strictfp"
    if mode in ("nobuiltin", "convergent"):
        attr += " " + mode
    if mode == "contract":
        call_flags = "contract"
    if mode == "fastcmp":
        cmp_flags = "contract"
    if mode == "metadata":
        extra = ", !fpmath !0"
    if mode == "bundle":
        extra = '[ "deopt"(i32 7) ]'
    if mode == "denormal":
        caller = "denormal_fpenv(ieee, float: preservesign)"
    lhs = "%q" if p == "rsqrt" else "%y"
    if mode == "shared":
        after += f"\n  store float {lhs}, ptr %out"
    return f"""define i1 @{mode}(float noundef %x, float noundef %z, ptr %out) {caller} {{
  {before}
  %y = call {call_flags} float @{PASSES[p]}({args}) {attr} {tag} {extra}
  {after}
  %c = fcmp {cmp_flags} olt float {lhs}, 5.000000e-01
  ret i1 %c
}}
"""


def transform(plugin, passes, text, assume=False):
    cmd = ["opt", f"-load-pass-plugin={plugin}"]
    if assume:
        cmd.append("-as-if-assume-math-contract")
    cmd.extend(["-verify-each", "-S", f"-passes={passes}", "-o", "-"])
    return subprocess.run(
        cmd, input=text, capture_output=True, text=True, check=True
    ).stdout


def check(plugin, historical):
    failures = []
    for p, name in PASSES.items():
        args = "float, float" if p == "hypot" else "float"
        src = f"declare float @{name}({args})\n"
        src += "declare float @llvm.fabs.f32(float)\n!0 = !{float 1.0}\n"
        src += "".join(fixture(p, mode) for mode in CASES)
        result = transform(plugin, "as-if-" + p, src)
        for mode in CASES:
            body = result.split(f"@{mode}(", 1)[1].split("\n}", 1)[0]
            original = re.search(r"%c = fcmp (contract )?olt float %[qy],", body)
            preserved = original and f"@{name}(" in body
            if (mode == "positive" and original) or (
                mode != "positive" and not preserved
            ):
                failures.append((p, mode))
    for mode in CASES:
        mismatches = [p for p, m in failures if m == mode]
        if mismatches:
            print(mode, len(mismatches), *mismatches)
    if historical:
        return
    if failures:
        raise SystemExit("math call contract checks failed")
    for fixture_name in ["shadow", "progress"]:
        src = (HERE / f"{fixture_name}.ll").read_text()
        for assume in [False, True]:
            result = transform(plugin, "as-if-century", src, assume)
            if "%y = call float @sechf" not in result:
                raise SystemExit(f"lost call in {fixture_name} with {assume=}")
    src = (HERE / "libm.ll").read_text()
    for pipe in ["as-if-explog", "function(as-if-explog),default<O3>"]:
        result = transform(plugin, pipe, src)
        if result.count("fcmp oeq float") != 2:
            raise SystemExit(f"unmarked libm predicate changed under {pipe}")
    print("math call refusal and positive cases passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--plugin", default="build/AsIf.so")
    parser.add_argument(
        "--historical", action="store_true", help="report baseline failures"
    )
    args = parser.parse_args()
    check(args.plugin, args.historical)
