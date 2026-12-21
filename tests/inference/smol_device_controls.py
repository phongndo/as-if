"""Local Vulkan mutation tests for the pinned model. Requires weights and llvmpipe."""

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import replay

DRIVER = Path("build/test-vulkan-llm-smol").resolve()
SHADERS = [
    "rmsnorm_32",
    "e8m0_quant",
    "q4_q8",
    "rope_kv",
    "mha_causal",
    "vec_add",
    "swiglu",
]


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"missing or ambiguous shader instruction {before}")
    return text.replace(before, after)


def change_shader(folder, name, mutations):
    source = Path(f"kernels/vulkan/llm_{name}.spvasm").read_text()
    for before, after in mutations:
        source = replace_once(source, before, after)
    out = folder / f"llm_{name}.spv"
    subprocess.run(
        ["spirv-as", "--target-env", "vulkan1.1", "-o", out],
        input=source,
        text=True,
        check=True,
    )
    subprocess.run(["spirv-val", "--target-env", "vulkan1.1", out], check=True)


def main():
    icd = os.environ.get("VK_DRIVER_FILES", "")
    if ":" in icd or not Path(icd).match("lvp_icd.*.json") or not Path(icd).is_file():
        raise ValueError("run the controls with only the llvmpipe ICD")
    os.environ.update(AS_IF_VK_STRICT="0", LP_NUM_THREADS="1")
    replay.check_weight(replay.MODEL)
    request = replay.request([9384, 1], count=2, stride=4)
    want = replay.run(replay.MODEL, request, Path("build/smol-words"))
    replay.controls(want, 2, 4)
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        folder = Path(tmp) / "build"
        folder.mkdir()
        trace = Path(tmp) / "trace"

        def run(failure=None, software=True):
            trace.unlink(missing_ok=True)
            cmd = [DRIVER, replay.MODEL.resolve(), "--trace", "trace", "--request"]
            if software:
                cmd.append("--software")
            task = subprocess.run(
                cmd,
                check=False,
                cwd=tmp,
                input=request,
                capture_output=True,
                timeout=120,
            )
            out = task.stdout.decode()
            err = task.stderr.decode()
            selected = out.count("Selected software Vulkan [llvmpipe") == 1
            if failure:
                passed = (
                    task.returncode == 1
                    and failure in err
                    and not trace.exists()
                    and selected == software
                    and "PASS" not in out
                )
            else:
                passed = (
                    task.returncode == 0 and selected and trace.read_bytes() == want
                )
            if not passed:
                raise ValueError(f"expected {failure or 'exact trace'}\n{out}\n{err}")
            if failure:
                print("Rejected", failure)

        for name in SHADERS:
            shader = f"llm_{name}.spv"
            shutil.copyfile(Path("build") / shader, folder / shader)
        run()
        run("Vulkan error -8", software=False)
        # The first prefill position has no logits to mask a cache failure.
        for instruction, name in (
            ("OpStore %kcp0 %kn0", "K"),
            ("OpStore %vcp0 %v0v", "V"),
        ):
            change_shader(folder, "rope_kv", [(instruction, "")])
            run(f"missing or nonfinite {name}[0] at position 0")
        shutil.copyfile("build/llm_rope_kv.spv", folder / "llm_rope_kv.spv")
        # Omit only the final vocabulary word. No intermediate projection
        # reaches this row. The shader must fully define even a losing score.
        if replay.planes(want, 2, 4)["tokens"][0] == replay.VOCAB - 1:
            raise ValueError("last row won the control")
        change_shader(
            folder,
            "q4_q8",
            [
                (
                    "%u32 = OpTypeInt 32 0",
                    "%u32 = OpTypeInt 32 0\n%last = OpConstant %u32 49151",
                ),
                (
                    "OpStore %y_ptr %acc_out",
                    """%keep = OpINotEqual %bool %y_idx %last
               OpSelectionMerge %after None
               OpBranchConditional %keep %do_store %after
   %do_store = OpLabel
               OpStore %y_ptr %acc_out
               OpBranch %after
      %after = OpLabel""",
                ),
            ],
        )
        run("missing or nonfinite logits[49151] at position 1")
    print("SmolLM2 software Vulkan device and write controls passed")


if __name__ == "__main__":
    main()
