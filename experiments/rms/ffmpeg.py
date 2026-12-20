"""Generate isolated comparison variants of the pinned LGPL filter.

Keep the original copyright/license headers and all generated translation
units in build/. The stock tree is read-only. No generated C is checked in.
"""

import argparse
import hashlib
import re
import shlex
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "build/ffmpeg"
SOURCE = BUILD / "src/libavfilter"
OUT = BUILD / "variants"
NAMES = ("direct", "cut", "channels", "combined", "trace", "naive")


def read(path, expected):
    data = (SOURCE / path).read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"unexpected FFmpeg source {path}")
    return data.decode()


def section(text, begin, end):
    i = text.index(begin)
    return text[i : text.index(end, i)]


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"expected {count} instances of {old!r}")
    return text.replace(old, new)


def templates(template, cut, trace):
    # Clone only the RMS and two per-sample functions. The original indirect
    # detector, queue, counters, flush logic and other detectors stay intact.
    detector = section(
        template, "static ftype fn(compute_rms)", "static ftype fn(compute_dev)"
    )
    fast = template[template.index("static void fn(filter_start)") :]
    extra = ""
    if cut:
        extra = replace(detector, "fn(compute_rms)", "fn(energy)")
        extra = replace(extra, "return SQRT(r / window_size);", "return r;")
    for side in ("start", "stop"):
        fast = replace(
            fast,
            f"static void fn(filter_{side})(",
            f"static inline __attribute__((always_inline)) void fn(fast_{side})("
            "ftype comparison, ",
        )
        fast = replace(
            fast,
            f"const ftype {side}_threshold = s->{side}_threshold;",
            f"const ftype {side}_threshold = comparison;",
        )
        if trace:
            needle = f"t{side} = fn(s->compute)"
            fast = replace(
                fast,
                needle,
                f"asif_rms_counts[{1 if side == 'start' else 2}]++;\n        {needle}",
            )
    fast = replace(
        fast, "fn(s->compute)", "fn(energy)" if cut else "fn(compute_rms)", 2
    )
    fast = replace(
        fast, "const int cache_size = s->cache_size;", "const int cache_size = 1;", 2
    )
    if trace:
        template = replace(
            template,
            detector,
            replace(
                detector, "    ftype r;", "    ftype r;\n    asif_rms_counts[0]++;"
            ),
        )
    return template + "\n" + extra + fast


def cases(text, cut, channels, naive):
    helpers, dispatch = [], []
    switch = section(text, "    switch (outlink->format)", "    av_frame_free(&in);")
    for ty, fmt, width, suffix, source, dest in [
        ("float", "FLT", 32, "flt", "srcf", "dstf"),
        ("double", "DBL", 64, "dbl", "srcd", "dstd"),
    ]:
        body = section(switch, f"        {source} =", "        break;")
        body = body[body.index("        if (s->start_periods") :]
        for side in ("start", "stop"):
            body = replace(
                body,
                f"filter_{side}_{suffix}(ctx,",
                f"fast_{side}_{suffix}({side}_bound, ctx,",
                2,
            )
        dispatch.append(f"case AV_SAMPLE_FMT_{fmt}: {{")
        for side in ("start", "stop"):
            value = f"({ty})s->{side}_threshold"
            if naive:
                value = f"({value} * {value}) * s->{side}_window->nb_samples"
            elif cut:
                bits = f"uint{width}_t"
                value = (
                    f"__builtin_bit_cast({ty}, ({bits})rms_threshold(rms{width}, "
                    f"__builtin_bit_cast({bits}, ({ty})s->{side}_window->nb_samples), "
                    f"__builtin_bit_cast({bits}, {value}) & (UINT{width}_MAX >> 1)))"
                )
            dispatch.append(f"    const {ty} {side}_bound = {value};")
        for fixed in [1, 2, None] if channels else [None]:
            name = f"block_{suffix}_{fixed or 'any'}"
            dim = "int nb_channels, " if not fixed else ""
            constant = f"const int nb_channels = {fixed};" if fixed else ""
            helpers.append(f"""
static __attribute__((noinline)) int {name}(AVFilterContext *ctx, const {ty} *{source},
        {ty} *{dest}, int in_nb_samples, {dim}{ty} start_bound, {ty} stop_bound)
{{
    SilenceRemoveContext *s = ctx->priv;
    int out_nb_samples = 0;
    {constant}
{body}
    return out_nb_samples;
}}""")
            cond = f"if (nb_channels == {fixed}) " if fixed else ""
            arg = "" if fixed else "nb_channels, "
            dispatch.append(
                f"    {cond}out_nb_samples = {name}(ctx, (const {ty} *)in->data[0], "
                f"({ty} *)out->data[0], in_nb_samples, {arg}start_bound, stop_bound);"
            )
            if fixed:
                dispatch.append("    else")
        dispatch.append("    break;\n}")
    return "\n".join(helpers), "\n".join(dispatch)


def variant(text, template, name):
    cut = name in ("cut", "combined", "trace", "naive")
    channels = name in ("channels", "combined", "trace")
    trace = name == "trace"
    tmpl = f"{name}_template.c"
    (OUT / tmpl).write_text(templates(template, cut, trace))
    body = replace(text, '"silenceremove_template.c"', f'"{tmpl}"', 2)
    declarations = '#include "cut.h"\n'
    if trace:
        declarations += "extern uint64_t asif_rms_counts[4];\n"
    body = replace(body, "#define DEPTH 32", declarations + "#define DEPTH 32")
    helpers, dispatch = cases(text, cut, channels, name == "naive")
    frame = "static int filter_frame("
    body = replace(body, frame, helpers + "\n\n" + frame)
    switch = "    switch (outlink->format)"
    # While a live window is filling its denominator varies per sample.
    # Keep the original path for the entire frame in that case.
    body = replace(
        body,
        switch,
        f"""    if (s->detection == D_RMS &&
        s->start_threshold >= 0 && s->stop_threshold >= 0 &&
        (outlink->format != AV_SAMPLE_FMT_FLT ||
         (s->start_threshold <= FLT_MAX && s->stop_threshold <= FLT_MAX)) &&
        (!s->start_periods || s->start_found_periods < 0 ||
         s->start_window_size == s->start_window->nb_samples) &&
        (!s->stop_periods || s->stop_window_size == s->stop_window->nb_samples)) {{
        {"asif_rms_counts[3]++;" if trace else ""}
        switch (outlink->format) {{
{dispatch}
        }}
    }} else
{switch}""",
    )
    return replace(
        body,
        "const FFFilter ff_af_silenceremove =",
        f"const FFFilter ff_af_silenceremove_{name} =",
    )


def inspect(name):
    path = OUT / (name + ".o")
    dis = subprocess.check_output(
        ["llvm-objdump", "-dr", "--no-show-raw-insn", path], text=True
    )
    path.with_suffix(".dis").write_text(dis)
    funcs = dict(
        re.findall(
            r"^[0-9a-f]+ <(\w+)>:\n(.*?)(?=\n\n|\Z)", dis, re.MULTILINE | re.DOTALL
        )
    )
    for ty in ["flt", "dbl"]:
        base = funcs[f"compute_rms_{ty}"]
        if "vdivs" not in base or "vsqrts" not in base:
            raise ValueError(f"{name}: unexpected original detector {ty}")
    blocks = [k for k in funcs if k.startswith("block_")]
    expected = (
        0
        if name == "baseline"
        else 6
        if name in ("channels", "combined", "trace")
        else 2
    )
    if len(blocks) != expected:
        raise ValueError(f"{name}: expected {expected} blocks, found {blocks}")
    for block in blocks:
        body = funcs[block]
        direct = name in ("direct", "channels")
        if ("vdiv" in body) != direct or ("vsqrt" in body) != direct:
            raise ValueError(f"unexpected arithmetic in {name}: {block}")
        if "vmul" not in body or "vsub" not in body or re.search(r"callq?\s+\*", body):
            raise ValueError(f"unexpected loop in {name}: {block}")
    print(
        f"FFmpeg {name}: {len(blocks)} specializations; SHA-256 {hashlib.sha256(path.read_bytes()).hexdigest()}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=("baseline", *NAMES))
    name = parser.parse_args().variant
    text = read(
        "af_silenceremove.c",
        "22b0e23c5f50b4d3bf8585895e88f17551587a6d42070aa301e0de064f8a49bf",
    )
    template = read(
        "silenceremove_template.c",
        "ffb46669d514f87b573ff8f9374b269bf0659a926054c1d6fe2cfd8076ae79c4",
    )
    OUT.mkdir(exist_ok=True)
    config = (BUILD / "ffbuild/config.mak").read_text()

    def flags(k):
        m = re.search(f"^{k}=(.*)$", config, re.MULTILINE)
        if m is None:
            raise ValueError(f"missing {k} in config.mak")
        return shlex.split(m[1])

    cmd = [
        "clang",
        "-I.",
        "-Isrc/",
        *flags("CPPFLAGS"),
        "-DHAVE_AV_CONFIG_H",
        *flags("CFLAGS"),
    ]
    if name == "baseline":
        src = "src/libavfilter/af_silenceremove.c"
    else:
        src = f"variants/{name}.c"
        (BUILD / src).write_text(variant(text, template, name))
        cmd.extend(["-Isrc/libavfilter", "-I" + str(ROOT / "experiments/rms")])
    cmd.extend(["-c", "-o", f"variants/{name}.o", src])
    (OUT / f"{name}.cmd").write_text(shlex.join(cmd) + "\n")
    subprocess.run(cmd, cwd=BUILD, check=True)
    if name == "baseline" and (
        (OUT / "baseline.o").read_bytes()
        != (BUILD / "libavfilter/af_silenceremove.o").read_bytes()
    ):
        raise ValueError("control compilation differs from the FFmpeg object")
    inspect(name)


if __name__ == "__main__":
    main()
