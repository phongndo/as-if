"""Exercise the ordinary Vulkan model drivers and their failure paths on llvmpipe."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

BUILD = Path("build").resolve()
SOFTMAX = BUILD / "test-vulkan-llm-softmax"
QUANTDOT = BUILD / "test-vulkan-llm-q4-q8"
TRANSFORMER = BUILD / "test-vulkan-llm-transformer"
SOFTMAX_SPV = BUILD / "llm_softmax_pow2.spv"
QUANTDOT_SPV = BUILD / "llm_q4_q8.spv"


def verify(command, *records, failure=None, cwd=None):
    run = subprocess.run(
        [*command, "--software"],
        check=False,
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=60,
    )
    output = run.stdout + run.stderr
    status = 1 if failure else 0
    if (
        run.returncode != status
        or any(output.count(record) != 1 for record in records)
        or (failure and (failure not in run.stderr or "PASS" in output))
        or (not failure and ("[llvmpipe" not in output or "FAIL" in output))
    ):
        raise ValueError(
            f"{command}: expected exit {status}, {records}, {failure}, got {run.returncode}\n{output}"
        )
    if failure:
        print(f"rejected: {run.stderr.strip()}")
    else:
        print(run.stdout, end="")


def replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected a unique mutation site for {old!r}")
    return source.replace(old, new)


def driver(directory, name, old, new):
    source = Path(f"tests/kernels/vulkan_llm_{name}.c").read_text()
    target = directory / name
    flags = (
        "-std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fno-lto"
    )
    subprocess.run(
        [
            "clang",
            *flags.split(),
            "-Itests/kernels",
            "-x",
            "c",
            "-",
            "-lvulkan",
            "-lm",
            "-o",
            target,
        ],
        input=replace(source, old, new),
        check=True,
        text=True,
    )
    return target


def shader(directory, name, *changes):
    source = subprocess.run(
        [
            sys.executable,
            "-B",
            "tools/llm_spirv.py",
            f"kernels/vulkan/llm_{name}.spvasm",
        ],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    for old, new in changes:
        source = replace(source, old, new)
    target = directory / f"llm_{name}.spv"
    subprocess.run(
        ["spirv-as", "--target-env", "vulkan1.1", "-o", target],
        input=source,
        text=True,
        check=True,
    )
    subprocess.run(["spirv-val", "--target-env", "vulkan1.1", target], check=True)
    return target


def flip_last(index, last, pointer, value, *, lm_only=False):
    """Change the low bit of just the last binary32 result of the full batch."""
    anchor = "%u1 = OpConstant %u32 1"
    constants = f"%last = OpConstant %u32 {last}"
    condition = f"%is_last = OpIEqual %bool {index} %last"
    if lm_only:
        # Only the LM head uses M=256 in the transformer's q4_q8 dispatches.
        constants += "\n%vocab = OpConstant %u32 256"
        condition = f"""
            %tail = OpIEqual %bool {index} %last
            %lm = OpIEqual %bool %M %vocab
            %is_last = OpLogicalAnd %bool %tail %lm"""
    return (
        (anchor, f"{constants}\n{anchor}"),
        (
            f"OpStore {pointer} {value}",
            f"""
            {condition}
            %bits = OpBitcast %u32 {value}
            %changed = OpBitwiseXor %u32 %bits %u1
            %bad = OpBitcast %f32 %changed
            %result = OpSelect %f32 %is_last %bad {value}
            OpStore {pointer} %result""",
        ),
    )


def main():
    icd = os.environ.get("VK_DRIVER_FILES", "")
    if ":" in icd or not Path(icd).match("lvp_icd.*.json") or not Path(icd).is_file():
        raise ValueError("set VK_DRIVER_FILES to the single llvmpipe ICD")
    os.environ["LP_NUM_THREADS"] = "1"
    if os.environ.get("AS_IF_VK_STRICT", "0") != "0":
        raise ValueError("controls require ordinary shaders")

    verify(
        [SOFTMAX, SOFTMAX_SPV],
        "softmax B=1 checked=2048",
        "softmax B=64 checked=131072",
        "PASS Vulkan softmax",
    )
    verify(
        [QUANTDOT, QUANTDOT_SPV],
        *(
            f"quantdot B={b} submit={s} checked={b * 1024}"
            for b in (1, 16)
            for s in (1, 2)
        ),
        "PASS Vulkan quantdot",
    )
    verify(
        [TRANSFORMER],
        *(
            f"transformer B={b} submit={s} hidden={b * 512} logits={b * 256} tokens={b}"
            for b in (1, 16)
            for s in (1, 2)
        ),
        "PASS Vulkan transformer",
    )

    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        root = Path(temp)
        # The CPU and GPU consume common inputs. Duplicating row zero in
        # both paths must fail the pinned host fixture before any dispatch.
        for name, stride, label, args in [
            ("softmax", "b * 997ULL", "softmax", [SOFTMAX_SPV]),
            ("q4_q8", "(uint32_t)t * 97u", "quantdot", [QUANTDOT_SPV]),
            ("transformer", "(uint32_t)t * 131u", "transformer", []),
        ]:
            repeated = driver(root, name, stride, "0u")
            verify([repeated, *args], failure=f"{label} host fixture changed")

        guard = "OpULessThan %bool %row %batch"
        for condition, diagnostic in [
            ("OpULessThan %bool %row %u1", "B=64 submit=1 row=1 col=0 output sentinel"),
            (
                "OpULessThanEqual %bool %row %batch",
                "B=1 submit=1 row=1 col=0 inactive write",
            ),
        ]:
            spv = shader(root, "softmax_pow2", (guard, condition))
            verify([SOFTMAX, spv], failure=f"FAIL softmax {diagnostic}")

        spv = shader(
            root, "softmax_pow2", *flip_last("%pidx2", 131071, "%pdst2", "%outv")
        )
        verify(
            [SOFTMAX, spv],
            failure="FAIL softmax B=64 submit=1 row=63 col=2047 word mismatch",
        )
        spv = shader(root, "q4_q8", *flip_last("%y_idx", 16383, "%y_ptr", "%acc_out"))
        verify(
            [QUANTDOT, spv],
            failure="FAIL quantdot B=16 submit=1 row=15 col=1023 word mismatch",
        )

        truncated = driver(
            root, "transformer", "ds_wlm,  VOCAB / 32, B", "ds_wlm,  VOCAB / 32, 1"
        )
        verify(
            [truncated], failure="FAIL logits B=16 submit=1 row=1 col=0 output sentinel"
        )

        submit = "VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));"
        for name, batch, label, args in [
            ("transformer", "B", "hidden", []),
            ("q4_q8", "cur_b", "quantdot", [QUANTDOT_SPV]),
        ]:
            skip = driver(
                root, name, submit, f"if ({batch} == 1 || submit == 1) {submit}"
            )
            verify(
                [skip, *args],
                failure=f"FAIL {label} B=16 submit=2 row=0 col=0 output sentinel",
            )

        modules = root / "build"
        modules.mkdir()
        for name in ("rmsnorm_32", "e8m0_quant", "mha_pow2", "vec_add", "swiglu"):
            shutil.copy(BUILD / f"llm_{name}.spv", modules)
        shader(
            modules,
            "q4_q8",
            *flip_last("%y_idx", 4095, "%y_ptr", "%acc_out", lm_only=True),
        )
        verify(
            [TRANSFORMER],
            cwd=root,
            failure="FAIL logits B=16 submit=1 row=15 col=255 word mismatch",
        )
    print("Vulkan model controls passed on llvmpipe")


if __name__ == "__main__":
    main()
