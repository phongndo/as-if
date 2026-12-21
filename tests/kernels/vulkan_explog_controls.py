"""Exercise untimed exp/log row counts and validated SPIR-V mutations on llvmpipe."""

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

BUILD = Path("build")
ARMS = ("asif", "base")
STORE = "OpStore %out %acc"
ENV = ("--target-env", "vulkan1.1")


def verify(directory, failure=None):
    result = subprocess.run(
        [BUILD / "test-vulkan-explog", "--software", directory],
        capture_output=True,
        check=False,
        text=True,
        timeout=60,
    )
    output = result.stdout + result.stderr
    if failure:
        ok = result.returncode == 1 and failure in result.stderr
        ok = ok and "PASS" not in output
    else:
        ok = result.returncode == 0 and output.count("PASS Vulkan explog") == 1
        for kind, n in (("smoke", 65536), ("full", 262144)):
            for arm in ARMS:
                prefix = f"explog {kind} {arm} checked={n} mismatches="
                counts = re.findall(rf"^{prefix}([0-9]+)$", output, re.MULTILINE)
                ok = ok and len(counts) == 1 and (arm == "base" or counts == ["0"])
    if not ok or "Software: llvmpipe" not in output or "median=" in output:
        raise ValueError(
            f"expected {failure or 'success'}, got {result.returncode}\n{output}"
        )
    if failure:
        print(f"rejected: {result.stderr.strip()}")
    else:
        print(result.stdout, end="")


def reject(arms, edits, failure):
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        for arm in ARMS:
            target = Path(temp) / f"explog_gpu_{arm}.spv"
            if arm not in arms:
                shutil.copy(BUILD / target.name, target)
                continue
            source = Path(f"kernels/vulkan/explog_gpu_{arm}.spvasm").read_text()
            for old, new in edits.items():
                if source.count(old) != 1:
                    raise ValueError(f"expected a unique {old!r} in {arm}")
                source = source.replace(old, new)
            subprocess.run(
                ["spirv-as", *ENV, "-o", target],
                input=source,
                text=True,
                check=True,
            )
            subprocess.run(["spirv-val", *ENV, target], check=True)
        verify(temp, f"FAIL explog {failure}")


def main():
    icd = os.environ.get("VK_DRIVER_FILES", "")
    if ":" in icd or not Path(icd).match("lvp_icd.*.json") or not Path(icd).is_file():
        raise ValueError("set VK_DRIVER_FILES to the single llvmpipe ICD")
    os.environ["LP_NUM_THREADS"] = "1"
    verify(BUILD)

    # Leave the smoke workload intact and corrupt just the final full row.
    c64 = "%c64 = OpConstant %u32 64"
    size = {c64: f"{c64}\n%smoke = OpConstant %u32 65536"}
    tail = """
        %full = OpUGreaterThan %bool %n %smoke
        %last = OpISub %u32 %n %u1
        %islast = OpIEqual %bool %i %last
        %tail = OpLogicalAnd %bool %full %islast"""
    skip = f"""{tail}
        OpSelectionMerge %stored None
        OpBranchConditional %tail %stored %write
        %write = OpLabel
        OpStore %out %acc
        OpBranch %stored
        %stored = OpLabel"""
    flip = f"""{tail}
        %changed = OpBitwiseXor %u32 %acc %u1
        %result = OpSelect %u32 %tail %changed %acc
        OpStore %out %result"""

    for arm in ARMS:
        # The baseline used to inherit every result from the preceding arm.
        reject([arm], {STORE: ""}, f"smoke {arm} index=0 output sentinel")
        reject([arm], {STORE: "OpStore %out %u0"}, f"smoke {arm} index=0 mismatch")
        reject([arm], {**size, STORE: skip}, f"full {arm} index=262143 output sentinel")
        reject([arm], {**size, STORE: flip}, f"full {arm} index=262143 mismatch")

    # Exact counts must reject including either last-false endpoint.
    for cut, index in (("expcut", 192), ("logcut", 193)):
        old = f"OpFOrdGreaterThan %bool %v %{cut}"
        reject(
            ["asif"],
            {old: old.replace("GreaterThan", "GreaterThanEqual")},
            f"smoke asif index={index} mismatch",
        )

    # Ignore the positive-domain mask after Log(1) on nonpositive differences.
    reject(
        ["base"],
        {"OpLogicalAnd %bool %positive %above": "OpCopyObject %bool %above"},
        "smoke base index=0 mismatch",
    )
    # The first non-control row must still be a valid 0..128 count.
    reject(
        ["base"],
        {
            STORE: """
            %probe = OpIEqual %bool %i %c64
            %bad = OpSelect %u32 %probe %n %acc
            OpStore %out %bad"""
        },
        "smoke base index=64 invalid result",
    )
    print("Vulkan explog controls passed on llvmpipe")


if __name__ == "__main__":
    main()
