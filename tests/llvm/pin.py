"""Run the LLVM 23 pass and inspect the ELF bytes without executing x86 SIMD."""

import hashlib
import subprocess
import tempfile
from pathlib import Path

BUILD = Path("build")
MERGE = "VPINSRWrmi undef renamable $xmm0"
ZERO = "$xmm2 = VPXORrr undef $xmm2, undef $xmm2, implicit-def $zmm2"
FIRST = "    $rbx = MOV64rr $r10"
STOCK = "772dad4a72a0fd621f2a6808ff9a54e71ccaea5f0afbf81fee7594fd9de246be"
SITES = (0xE3, 0xEA)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(source, enable, *, unobserved=True):
    args = (
        [
            "-load",
            "build/PinMerge.so",
            *(["-as-if-pin-unobserved-status"] if unobserved else []),
            "-run-pass=as-if-pin-merge",
        ]
        if enable
        else ["-run-pass=none"]
    )
    p = subprocess.run(
        [
            "llc",
            "-O3",
            "-relocation-model=pic",
            "-verify-machineinstrs",
            *args,
            "-x=mir",
            "-",
            "-o",
            "-",
        ],
        check=False,
        input=source,
        text=True,
        capture_output=True,
    )
    require(
        p.returncode == 0 and p.stdout and not p.stderr,
        ("MIR verifier", p.returncode, p.stderr[-1000:]),
    )
    return p.stdout


def controls(source):
    require(
        source.count(MERGE) == 2 and source.count(ZERO) == source.count(FIRST) == 1,
        "control site drift",
    )
    cases = {
        "defined": (source.replace(MERGE, "VPINSRWrmi renamable $xmm0"), 0),
        "one defined": (source.replace(MERGE, "VPINSRWrmi renamable $xmm0", 1), 1),
        "internal": (
            source.replace(MERGE, "VPINSRWrmi internal undef renamable $xmm0"),
            0,
        ),
        "duplicated undef": (
            source.replace(
                "$noreg, 0 :: (load (s16)",
                "$noreg, 0, implicit undef $xmm0 :: (load (s16)",
            ),
            0,
        ),
        "dead zero": (source.replace(ZERO, "dead " + ZERO), 0),
        "killed": (source.replace(MERGE, "VPINSRWrmi killed undef renamable $xmm0"), 0),
        "fixed": (source.replace(MERGE, "VPINSRWrmi undef $xmm0"), 0),
        "invariant source": (
            source.replace(MERGE, "VPINSRWrmi undef renamable $xmm3"),
            0,
        ),
        "strict": (
            source.replace("attributes #2 = { ", "attributes #2 = { strictfp "),
            0,
        ),
        "trapping": (
            source.replace('"no-trapping-math"="true"', '"no-trapping-math"="false"'),
            0,
        ),
        "unlike XOR inputs": (
            source.replace(
                ZERO, ZERO.replace("undef $xmm2, undef $xmm2", "$xmm0, $xmm1")
            ),
            0,
        ),
        "preheader overwrite": (
            source.replace(ZERO, ZERO + "\n    $zmm2 = VMOVDQA64Zrr $zmm1"),
            0,
        ),
        "loop overwrite": (
            source.replace(FIRST, FIRST + "\n    $zmm2 = VMOVDQA64Zrr $zmm1"),
            0,
        ),
        "no recurrence": (
            source.replace(
                FIRST,
                FIRST
                + "\n    $xmm0 = VPXORrr undef $xmm0, undef $xmm0, implicit-def $ymm0",
            ),
            0,
        ),
    }
    for name, (test, count) in cases.items():
        require(test != source, ("missing mutation", name))
        reference = run(test, False)
        expect = reference.replace(MERGE, "VPINSRWrmi $xmm2", count)
        require((expect != reference) == bool(count), ("control", name))
        require(run(test, True) == expect, ("unexpected rewrite", name))


def section(obj):
    with tempfile.TemporaryDirectory(dir=BUILD) as td:
        out = Path(td) / "code"
        subprocess.run(
            ["llvm-objcopy", "--dump-section", f".text={out}", obj, Path(td) / "copy"],
            check=True,
        )
        return out.read_bytes()


def amended(before, after):
    # VEX.vvvv is inverted. The edits only change xmm0 to xmm2.
    require(hashlib.sha256(before).hexdigest() == STOCK, "unexpected original row")
    expected = bytearray(before)
    for k in SITES:
        require(
            expected[k - 2 : k + 2] == bytes.fromhex("c4 41 79 c4"),
            "unexpected encoding",
        )
        expected[k] = 0x69
    require(after == expected, "unexpected edited bytes")


def objects():
    left, right = (BUILD / f"pin-{key}.o" for key in ("row", "merge"))
    a, b = section(left), section(right)
    require(a == section(BUILD / "nvqd-row.o"), "MIR round trip changed stock text")
    amended(a, b)
    require(
        left.read_bytes().count(a) == 1
        and left.read_bytes().replace(a, b) == right.read_bytes(),
        "object differs outside text",
    )
    # The Clang object also carries an address-significance table for
    # link-time folding. LLC here omits it. No folding is requested.
    # Keep the relocations, literal pool, flags and all other sections.
    with tempfile.TemporaryDirectory(dir=BUILD) as td:
        normalized = Path(td) / "stock.o"
        subprocess.run(
            [
                "llvm-objcopy",
                "--remove-section=.llvm_addrsig",
                BUILD / "nvqd-row.o",
                normalized,
            ],
            check=True,
        )
        require(
            normalized.read_bytes() == left.read_bytes(),
            "stock ELF differs outside text",
        )
    require(
        hashlib.sha256(left.read_bytes()).hexdigest()
        == "6011495d4982c02b13ecd6387b8b9622cbbee5cac13a48df11ada1d41bac2942",
        "common object drift",
    )
    return (left, right), (a, b)


def main():
    base, fixed = ((BUILD / f"pin-{key}.mir").read_text() for key in ("row", "merge"))
    require(
        base.count(MERGE) == 2 and fixed == base.replace(MERGE, "VPINSRWrmi $xmm2"),
        "unexpected MIR diff",
    )
    require(run(fixed, False) == run(fixed, True), "non-idempotent pass")
    require(
        run(base, True, unobserved=False) == run(base, False), "missing status opt-in"
    )
    status = Path(__file__).with_name("pin_status.mir").read_text()
    require(run(status, True) == run(status, False), "direct status observer")
    controls(base)
    _, (a, b) = objects()
    for k in (0, *SITES, len(b) - 1):
        bad = bytearray(b)
        bad[k] ^= 1
        try:
            amended(a, bad)
        except ValueError as exc:
            require(str(exc) == "unexpected edited bytes", "wrong negative control")
        else:
            raise ValueError("accepted a single-bit change")
    print(
        "PinMerge MIR controls and two VEX source edits verified without SIMD execution"
    )


if __name__ == "__main__":
    main()
