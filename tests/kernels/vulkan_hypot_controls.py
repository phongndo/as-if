"""Replay the untimed Vulkan hypot checks and validated mutations on llvmpipe."""

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

BUILD = Path("build")
ARMS = {"asif": "asif", "base": "fp32-scaled-base", "f64": "fp64-sqrt-base"}
SHADERS = [f"{kind}_{arm}" for kind in ("lt", "pair") for arm in ARMS] + ["lt_core"]


def verify(directory, failure=None):
    result = subprocess.run(
        [BUILD / "test-vulkan-hypot", "--software", directory],
        check=False,
        capture_output=True,
        text=True,
        timeout=60,
    )
    output = result.stdout + result.stderr
    if failure:
        ok = (
            result.returncode == 1 and failure in result.stderr and "PASS" not in output
        )
    else:
        records = [
            "PASS Vulkan hypot",
            "hypot lt asif-core-f32 r=0x3f800000 checked=65536 mismatches=0",
        ]
        for arm in ARMS.values():
            exact = " mismatches=0" if arm == "asif" else ""
            for radius in ("0x3f800000", "0x3f800001"):
                records.append(f"hypot lt {arm} r={radius} checked=65536{exact}")
            records.append(f"hypot pair {arm} r=0x3f800000 checked=262144{exact}")
        ok = result.returncode == 0 and all(output.count(r) == 1 for r in records)
    if not ok or "Software: llvmpipe" not in output or "median=" in output:
        raise ValueError(
            f"expected {failure or 'success'}, got {result.returncode}\n{output}"
        )
    if failure:
        print(f"rejected: {result.stderr.strip()}")
    else:
        print(result.stdout, end="")


def reject(shaders, old, new, failure):
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        for name in SHADERS:
            target = Path(temp) / f"hypot_{name}.spv"
            if name not in shaders:
                shutil.copy(BUILD / target.name, target)
                continue
            source = Path(f"kernels/vulkan/hypot_{name}.spvasm").read_text()
            if source.count(old) != 1:
                raise ValueError(f"expected a unique {old!r} in {name}")
            subprocess.run(
                ["spirv-as", "--target-env", "vulkan1.1", "-o", target],
                input=source.replace(old, new),
                text=True,
                check=True,
            )
            subprocess.run(
                ["spirv-val", "--target-env", "vulkan1.1", target], check=True
            )
        verify(temp, f"FAIL hypot {failure}")


def main():
    icd = os.environ.get("VK_DRIVER_FILES", "")
    if ":" in icd or not Path(icd).match("lvp_icd.*.json") or not Path(icd).is_file():
        raise ValueError("set VK_DRIVER_FILES to the single llvmpipe ICD")
    os.environ["LP_NUM_THREADS"] = "1"
    verify(BUILD)

    # The second and third arms must overwrite earlier results even when
    # the preceding shader has already produced the right answer.
    for name in SHADERS:
        kind, arm = name.split("_")
        label = ARMS.get(arm, "asif-core-f32")
        store = "OpStore %out %acc" if kind == "pair" else "OpStore %out %res"
        reject(
            [name], store, "", f"{kind} {label} r=0x3f800000 index=0 output sentinel"
        )

    # Suppress just the last count or the stores at the second radius.
    reject(
        ["pair_f64"],
        "%valid = OpULessThan %bool %i %n",
        "%last = OpISub %u32 %n %u1\n%valid = OpULessThan %bool %i %last",
        "pair fp64-sqrt-base r=0x3f800000 index=262143 output sentinel",
    )
    reject(
        ["lt_base"],
        "OpStore %out %res",
        """
        %rb = OpBitcast %u32 %r
        %parity = OpBitwiseAnd %u32 %rb %u1
        %even = OpIEqual %bool %parity %u0
        OpSelectionMerge %stored None
        OpBranchConditional %even %write %stored
        %write = OpLabel
        OpStore %out %res
        OpBranch %stored
        %stored = OpLabel""",
        "lt fp32-scaled-base r=0x3f800001 index=0 output sentinel",
    )

    # Both compared shaders previously agreed on zero for every query.
    for shaders, arm in [
        (["pair_asif", "pair_f64"], "asif"),
        (["pair_base"], "fp32-scaled-base"),
    ]:
        reject(
            shaders,
            "OpULessThan %bool %j %c64",
            "OpULessThan %bool %j %u0",
            f"pair {arm} r=0x3f800000 index=0 mismatch",
        )

    # A single changed low bit in a valid tag or count must also fail.
    for kind, value, last in [("lt", "%res", 65535), ("pair", "%acc", 262143)]:
        reject(
            [f"{kind}_asif"],
            f"OpStore %out {value}",
            f"""
            %last = OpISub %u32 %n %u1
            %tail = OpIEqual %bool %i %last
            %changed = OpBitwiseXor %u32 {value} %u1
            %result = OpSelect %u32 %tail %changed {value}
            OpStore %out %result""",
            f"{kind} asif r=0x3f800000 index={last} mismatch",
        )
    print("Vulkan hypot controls passed on llvmpipe")


if __name__ == "__main__":
    main()
