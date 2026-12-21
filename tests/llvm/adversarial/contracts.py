"""Exercise positive and refusal cases for each named math pass in isolation."""

import argparse
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).parent
PASSES = {
    "hypot": "hypotf",
    "cbrt": "cbrtf",
    "explog": "expf",
    "actgate": "tanhf",
    "rsqrt": "sqrtf",
    "sigmoid": "as_if_sigmoidf_cr",
    "atan": "atanf",
    "asin-acos": "asinf",
    "sinh-cosh": "sinhf",
    "asinh-atanh": "asinhf",
    "expm1-log1p": "expm1f",
    "exp2m1-log2p1": "exp2m1f",
    "exp10m1-log10p1": "exp10m1f",
    "inv-trigpi": "asinpif",
    "softplus": "softplusf",
    "normcdf": "normcdff",
    "erfinv": "erfinvf",
    "rcbrt": "rcbrtf",
    "lgamma": "lgammaf",
    "bessel-i": "cyl_bessel_i0f",
    "bessel-k": "cyl_bessel_k0f",
    "logit": "logitf",
    "trigamma": "trigammaf",
    "lambertw": "lambert_w0f",
    "expint": "e1f",
    "gaussian": "as_if_exp_neg_sqf_cr",
    "charbonnier": "as_if_rsqrt1pf_cr",
    "cardinal": "as_if_log1p_div_xf_cr",
    "prob": "as_if_sigmoid_derivf_cr",
    "dist": "as_if_norm_pdf_f_cr",
    "century": "as_if_sechf_cr",
    "exp10-log10": "exp10f",
    "acosh": "acoshf",
    "erfc": "erfcf",
    "tanh-erf": "tanhf",
}
TAG = '"as-if-math"="rne-v1"'
PURE = "memory(none) nounwind willreturn"
CASES = [
    "positive",
    "unstable",
    "dynamic",
    "poison",
    "frozen",
    "diamond",
    "loop",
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
    if mode in ("poison", "frozen"):
        subst = "poison" if mode == "poison" else "%input"
        before = before.replace("%x", subst)
        args = args.replace("%x", subst)
        if mode == "frozen":
            before = "%input = freeze float %x\n  " + before
    if mode == "diamond":
        after += """
  br i1 %b, label %use, label %skip
skip:
  ret i1 true
use:"""
    if mode == "loop":
        # The call is executed once but its result is observed twice. If
        # recomputed, an unstable input must not be frozen in the loop.
        return f"""define i1 @loop(float %x, float noundef %z) {{
entry:
  {before}
  %y = call noundef float @{PASSES[p]}({args}) {attr} {tag}
  {after}
  br label %body
body:
  %last = phi i1 [false, %entry], [%c, %body]
  %done = phi i1 [false, %entry], [true, %body]
  %c = fcmp olt float {lhs}, 5.000000e-01
  br i1 %done, label %exit, label %body
exit:
  %changed = xor i1 %c, %last
  ret i1 %changed
}}
"""
    threshold = "%z" if mode == "dynamic" else "5.000000e-01"
    defined = "" if mode in ("unstable", "frozen") else "noundef"
    return f"""define i1 @{mode}(float {defined} %x, float noundef %z, ptr %out, i1 %b) {caller} {{
  {before}
  %y = call {call_flags} float @{PASSES[p]}({args}) {attr} {tag} {extra}
  {after}
  %c = fcmp {cmp_flags} olt float {lhs}, {threshold}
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
            call = f"@{name}(" in body
            if mode in ("positive", "unstable", "poison", "frozen", "diamond") or (
                mode == "dynamic" and p == "hypot"
            ):
                if (
                    original
                    or call
                    or (
                        mode in ("unstable", "frozen")
                        and body.count("freeze float %x") != 1
                    )
                ):
                    failures.append((p, mode))
            elif not original or not call:
                failures.append((p, mode))
        if not historical:
            # A declaration may carry the binding if all its calls satisfy it.
            decl = f"declare float @{name}({args})"
            tagged = src.replace(decl, decl + " " + TAG)
            for assumed, sample in [(True, src), (False, tagged)]:
                extra = transform(plugin, "as-if-" + p, sample, assumed)
                for mode, change in [("unmarked", True), ("unknowncontract", False)]:
                    body = extra.split(f"@{mode}(", 1)[1].split("\n}", 1)[0]
                    if (f"@{name}(" in body) == change:
                        failures.append((p, mode))
    for mode in CASES:
        mismatches = [p for p, m in failures if m == mode]
        if mismatches:
            print(mode, len(mismatches), *mismatches)
    if historical:
        return
    if failures:
        raise SystemExit("math call contract checks failed")
    src = (HERE / "loop-freeze.ll").read_text()
    for pipeline in ("as-if-century", "as-if-century,loop-unroll<full-unroll-max=2>"):
        result = transform(plugin, pipeline, src)
        if (
            "call noundef float @as_if_sechf_cr" not in result
            or "freeze float" in result
        ):
            raise SystemExit(f"changed the dynamic scope of an input under {pipeline}")
    for fixture_name in ["shadow", "progress"]:
        src = (HERE / f"{fixture_name}.ll").read_text()
        for assume in [False, True]:
            result = transform(plugin, "as-if-century", src, assume)
            if "%y = call float @sechf" not in result:
                raise SystemExit(f"lost call in {fixture_name} with {assume=}")
    src = (HERE / "nan.ll").read_text()
    passes = "as-if-trigamma,as-if-bessel-i,as-if-bessel-k,as-if-logit,as-if-century"
    for pipeline in [passes, f"function({passes}),default<O3>"]:
        result = transform(plugin, pipeline, src)
        if re.findall(r"ret i1 (\w+)", result) != ["false"] + ["true"] * 4:
            raise SystemExit(f"incorrect NaN or constant predicate under {pipeline}")
    src = (HERE / "hypot-noop.ll").read_text()
    if "freeze" in transform(plugin, "as-if-hypot", src):
        raise SystemExit("failed hypot match changed IR")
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
