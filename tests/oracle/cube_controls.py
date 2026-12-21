"""Check the Vulkan cube-root reader on validated shader mutations under llvmpipe."""

import shutil
import subprocess
import tempfile
from pathlib import Path


def verify(directory, status, *markers, options=()):
    command = ["build/test-vulkan-cbrt", "--software", *options, directory]
    result = subprocess.run(command, check=False, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode != status or any(marker not in output for marker in markers):
        raise ValueError(
            f"expected exit {status} and {markers}, got {result.returncode}\n{output}"
        )


def mutation(shader, old, new, status, *markers):
    source = Path(f"kernels/vulkan/cbrtf_{shader}.spvasm").read_text()
    if source.count(old) != 1:
        raise ValueError(f"expected a unique mutation site for {old!r} in {shader}")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        other = "base" if shader == "cr" else "cr"
        shutil.copy(f"build/cbrtf_{other}.spv", tmp)
        target = Path(tmp) / f"cbrtf_{shader}.spv"
        subprocess.run(
            ["spirv-as", "--target-env", "vulkan1.1", "-o", target],
            input=source.replace(old, new),
            text=True,
            check=True,
        )
        subprocess.run(["spirv-val", "--target-env", "vulkan1.1", target], check=True)
        verify(tmp, status, *markers)


def main():
    with tempfile.TemporaryDirectory(dir="build") as empty:
        for flags in [("--typo",), ("--software",), ("build",), ("--all", "--bench")]:
            verify(empty, 2, "usage:", options=flags)

    store = "OpStore %out %final"
    for shader in ("cr", "base"):
        mutation(shader, store, "", 1, f"cbrtf_{shader} output sentinel at index 0")
    mutation(
        "base",
        "OpULessThan %bool %i %n",
        "OpIEqual %bool %i %u0",
        1,
        "cbrtf_base output sentinel at index 1 x=0x80000000",
    )

    # Only one input in this grid has +0 as the correct answer.
    mutation(
        "base",
        store,
        "OpStore %out %u0",
        0,
        "cbrtf_cr smoke: 0 / 262144 mismatches",
        "cbrtf_base smoke: 262143 / 262144 mismatches",
        "first x=0x80000000 result=0x00000000",
    )
    special = "%ziout = OpBitwiseOr %u32 %u %qmask"
    mutation(
        "cr",
        special,
        "%ziout = OpCopyObject %u32 %u",
        1,
        "cbrtf_cr smoke: 511 / 262144 mismatches",
        "first x=0x7f800007 result=0x7f800007",
    )
    # Any quiet NaN is allowed, including a fixed negative NaN with all payload bits set.
    mutation(
        "cr",
        special,
        "%orig = OpBitwiseOr %u32 %u %qmask\n"
        "%nan = OpUGreaterThan %bool %au %uffsh24\n"
        "%quiet = OpNot %u32 %u0\n"
        "%ziout = OpSelect %u32 %nan %quiet %orig",
        0,
        "cbrtf_cr smoke: 0 / 262144 mismatches",
    )
    # Negative zero occurs in both the edge list and the stride.
    mutation(
        "cr",
        special,
        "%orig = OpBitwiseOr %u32 %u %qmask\n%ziout = OpSelect %u32 %is0 %u0 %orig",
        1,
        "cbrtf_cr smoke: 2 / 262144 mismatches",
        "first x=0x80000000 result=0x00000000",
    )
    mutation(
        "cr",
        "%normout = OpBitwiseOr %u32 %yen %sgn",
        "%orig = OpBitwiseOr %u32 %yen %sgn\n%normout = OpIAdd %u32 %orig %u1",
        1,
        "first x=0x00800000 result=0x2a800001",
    )
    # Returning +1 for every word exercises both extreme exponent gaps.
    mutation(
        "cr",
        store,
        "OpStore %out %uf1",
        1,
        "cbrtf_cr smoke: 262142 / 262144 mismatches",
        "first x=0x00000000 result=0x3f800000",
    )
    print(
        "Vulkan cube-root controls passed for coverage, NaN class, signed zero and rounding"
    )


if __name__ == "__main__":
    main()
