"""Fault injection for shifted-scale Q8 kernels, guards and test coverage."""

import shutil
import subprocess
import tempfile
from pathlib import Path

import scale_scope
import test_fusion
from test_q8 import DIRECT_VARIANTS

KERNEL = "kernels/x86_64/nv_q8_scale.h"
CHECK = "tests/inference/nv_direct_check.h"
STREAM = "kernels/x86_64/nv_q8_stream.h"
GUARD = "kernels/nv_q8_guard.h"
DRIVER = "tests/inference/nv_q8.c"
PROBE = "tests/inference/nv_scale_probe.c"
ENDPOINT = "tests/inference/nv_scale_check.h"
SET = "    _mm_setcsr(0x1f80u | mode);"
LATE = "    probe_late(w, x, y);"
COMPARE = "!memcmp(out + 1, reference + first, 4 * n)"
FMA_LO = "    sum = _mm256_fmadd_ps(_mm512_castps512_ps256(value), _mm512_castps512_ps256(scale), sum);"
FMA_HI = "    return _mm256_fmadd_ps(_mm512_extractf32x8_ps(value, 1), _mm512_extractf32x8_ps(scale, 1), sum);"
MUTATIONS = {
    "wrong-scope": (ENDPOINT, SET + "\n" + LATE, LATE + "\n" + SET, ""),
    "one-mode": (ENDPOINT, "modes[i]", "modes[0]", "seen == 15"),
    "row-reuse": (
        KERNEL,
        "_mm512_set1_epi32(4 * k)",
        "_mm512_set1_epi32(0 * k)",
        "!memcmp(y + k + 4, &scaled, 4)",
    ),
    "bad-control": (
        PROBE,
        "in[0] * 0.5f",
        "in[0] * 0.25f",
        "!memcmp(y + 8, control, sizeof control)",
    ),
    "late": (KERNEL, "0x1p7f * sum", "0x1p6f * sum", COMPARE),
    "split": (KERNEL, "_mm_set1_ps(0x1p7f)", "_mm_set1_ps(0x1p8f)", COMPARE),
    "bias": (KERNEL, "_mm512_set1_epi8(12)", "_mm512_set1_epi8(11)", COMPARE),
    "shift": (KERNEL, "_mm_slli_epi16(h, 7)", "_mm_slli_epi16(h, 6)", COMPARE),
    "pair": (KERNEL, "x + 34, 2", "x + 35, 2", COMPARE),
    "defuse": (
        KERNEL,
        FMA_HI,
        "    return _mm256_add_ps(_mm256_mul_ps(_mm512_extractf32x8_ps(value, 1), _mm512_extractf32x8_ps(scale, 1)), sum);",
        COMPARE,
    ),
    "reverse": (
        KERNEL,
        FMA_LO + "\n" + FMA_HI,
        FMA_HI.replace("return ", "sum = ")
        + "\n"
        + FMA_LO.replace("sum = ", "return "),
        COMPARE,
    ),
    "omit": (
        CHECK,
        "k < variants; k++",
        "k + 1 < variants; k++",
        "verified[i] == 8 * rows",
    ),
    "duplicate-qword": (
        KERNEL,
        "0, 8, 1, 9, 2, 10, 3, 11",
        "1, 8, 1, 9, 2, 10, 3, 11",
        COMPARE,
    ),
    "group-shift": (
        KERNEL,
        "_mm256_cvtepu8_epi16(raw), 7",
        "_mm256_cvtepu8_epi16(raw), 6",
        COMPARE,
    ),
    "scale-omission": (
        DRIVER,
        "expanded += direct_scale(h, half);",
        "if (h == 31744) expanded += direct_scale(h, half);",
        "expanded == 16 * hits",
    ),
    "stream-code": (
        STREAM,
        "asif_nv_direct_finish(v[i])",
        "2.0f * asif_nv_direct_finish(v[i])",
        COMPARE,
    ),
    "no-rows": (
        DRIVER,
        "if (m == ASIF_NV_X86_8)",
        "if (m == -1)",
        "checked == (unsigned)m * 80 * n",
    ),
}
# Each failed value comparison should stop at a specific entry
# in direct_check order. Omission reaches both sweeps and only
# fails after writing all but the last entry in each.
PREFIX = {
    "late": 8,
    "split": 1,
    "bias": 1,
    "shift": 1,
    "pair": 1,
    "defuse": 1,
    "reverse": 1,
    "duplicate-qword": 2,
    "group-shift": 2,
    "stream-code": 3,
    "omit": 2 * (DIRECT_VARIANTS - 1),
    "no-rows": 0,
}

GUARD_CHANGES = {
    "odd-only": ("second < 128 ?", "second > 128 ?"),
    "no-scale": ("odd * 15", "odd * 13"),
    "no-strip": ("m / (m & -m)", "m"),
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def replace(path, old, new):
    s = path.read_text()
    require(s.count(old) == 1, ("mutation target", path, old))
    path.write_text(s.replace(old, new))


def main():
    fixtures = [
        (w, x, y)
        for case, _, w, x, y in test_fusion.cases()
        if case == (7, 6, 0, False)
    ]
    require(len(fixtures) == 1, "cancellation case")
    w, x, answer = fixtures[0]
    data = b"\x10\x00\x00\x00\x04\x00\x00\x00" + w * 16 + x
    flags = [
        "clang",
        "-O3",
        "-fno-fast-math",
        "-ffp-contract=off",
        "-fno-lto",
        "-std=c11",
        "-Werror",
        "-Wall",
        "-Wextra",
        "-Ikernels",
    ]
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        root = Path(tmp)
        (root / "tests/inference").mkdir(parents=True)
        (root / "kernels/x86_64").mkdir(parents=True)
        for src in (
            "kernels/nv_q8.h",
            "kernels/nvfp4.h",
            "kernels/x86_64/nv_q8.h",
            "kernels/x86_64/nv_q8_direct.h",
            ENDPOINT,
            "tests/inference/nv_scale_probe.h",
            PROBE,
            "tests/inference/nv_peak.c",
            KERNEL,
            STREAM,
            DRIVER,
            GUARD,
            CHECK,
        ):
            shutil.copyfile(src, root / src)
        for name, (file, old, new, why) in {
            "baseline": (KERNEL, "", "", ""),
            **MUTATIONS,
        }.items():
            if old:
                replace(root / file, old, new)
            subprocess.run(
                [
                    *flags,
                    "-march=x86-64-v4",
                    "-mavx512vnni",
                    "-mavx512vbmi",
                    "-mf16c",
                    "-DNV_NATIVE",
                    "-DNV_DIRECT",
                    "-D_GNU_SOURCE",
                    DRIVER,
                    PROBE,
                    "-lm",
                    "-o",
                    "direct",
                ],
                cwd=root,
                check=True,
            )
            if not old or name == "wrong-scope":
                # Restoring before a call can still produce all right bits.
                scale_scope.run(root / "direct")
                if not old:
                    scale_scope.check(root / "direct")
                else:
                    try:
                        scale_scope.check(root / "direct")
                    except ValueError as e:
                        require(e.args[0][0] == "MXCSR scope", str(e))
                    else:
                        raise ValueError("accepted an out-of-scope late calculation")
                    shutil.copyfile(file, root / file)
                    print("rejected", name, flush=True)
                    continue
            scale = name == "scale-omission"
            endpoint = name in {"one-mode", "bad-control", "row-reuse"}
            args = ["./direct"]
            if scale or endpoint:
                args.append("shifted" if endpoint else "scales")
            p = subprocess.run(
                args,
                cwd=root,
                input=b"" if scale or endpoint else data,
                capture_output=True,
                check=False,
            )
            arm, amd = answer[:4] * 16, answer[4:] * 16
            if not old:
                require(
                    p.returncode == 0
                    and not p.stderr
                    and p.stdout == arm + amd * (2 * DIRECT_VARIANTS + 1),
                    "baseline",
                )
            else:
                require(
                    p.returncode == 2
                    and p.stderr.startswith(b"NV Q8 failed line ")
                    and p.stderr.endswith(why.encode() + b"\n")
                    and (
                        p.stdout == b""
                        if scale or endpoint
                        else p.stdout == arm + amd * PREFIX[name]
                    ),
                    (name, p.returncode, len(p.stdout), p.stderr[:200]),
                )
                shutil.copyfile(file, root / file)
                print("rejected", name, flush=True)

        for name, (old, new) in {"original": ("", ""), **GUARD_CHANGES}.items():
            if old:
                replace(root / GUARD, old, new)
            subprocess.run(
                [
                    *flags,
                    "-fPIC",
                    "-shared",
                    "tests/inference/nv_peak.c",
                    "-o",
                    "peak.so",
                ],
                cwd=root,
                check=True,
            )
            p = subprocess.run(
                [
                    "python3",
                    "-BO",
                    "tests/inference/inkling/test_peak.py",
                    str(root / "peak.so"),
                ],
                capture_output=True,
                check=False,
            )
            if not old:
                require(
                    p.returncode == 0
                    and not p.stderr
                    and p.stdout.startswith(b"NV Q8 peak 41585 "),
                    "guard baseline",
                )
            else:
                require(
                    p.returncode == 1 and b"ValueError: ('peak'," in p.stderr,
                    (name, p.returncode, p.stderr[:200]),
                )
                shutil.copyfile(GUARD, root / GUARD)
                print("rejected", name, flush=True)


if __name__ == "__main__":
    main()
