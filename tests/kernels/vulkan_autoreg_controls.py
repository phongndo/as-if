"""Exercise the Vulkan autoregressive readbacks with llvmpipe."""

import os
import shutil
import tempfile
from pathlib import Path

from vulkan_llm_controls import BUILD, driver, flip_last, shader, verify

AUTOREG = BUILD / "test-vulkan-llm-autoreg"


def main():
    icd = os.environ.get("VK_DRIVER_FILES", "")
    if ":" in icd or not Path(icd).match("lvp_icd.*.json") or not Path(icd).is_file():
        raise ValueError("set VK_DRIVER_FILES to the single llvmpipe ICD")
    os.environ["LP_NUM_THREADS"] = "1"
    if os.environ.get("AS_IF_VK_STRICT", "0") != "0":
        raise ValueError("controls require ordinary shaders")

    verify(
        [AUTOREG],
        "PASS Vulkan autoreg",
        "steps=32 hidden=16384 logits=8192 tokens=32 cache_words_per_step=32768",
    )
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        root = Path(temp)
        submit = "VK_CHECK(vkQueueSubmit(queue, 1, &si, VK_NULL_HANDLE));"
        skipped = driver(root, "autoreg", submit, f"if (pos != 1) {submit}")
        verify(
            [skipped],
            failure="FAIL autoreg hidden B=1 submit=2 row=0 col=0 output sentinel",
        )

        modules = root / "build"
        modules.mkdir()
        for name in (
            "rmsnorm_32",
            "e8m0_quant",
            "mha_causal",
            "vec_add",
            "swiglu",
            "q4_q8",
        ):
            shutil.copy(BUILD / f"llm_{name}.spv", modules)

        # The invocation for V[0] also writes V[64], one position ahead.
        # The next append erases this write before the final cache digest.
        shader(
            modules,
            "rope_kv",
            (
                "OpStore %vcp1 %v1v",
                """OpStore %vcp1 %v1v
                   %first = OpIEqual %bool %kv_i0 %u0
                            OpSelectionMerge %end_extra None
                            OpBranchConditional %first %write_ahead %end_extra
             %write_ahead = OpLabel
                   %ahead = OpAccessChain %f32p %vbuf %u0 %u64c
                            OpStore %ahead %f1
                            OpBranch %end_extra
               %end_extra = OpLabel""",
            ),
        )
        verify(
            [AUTOREG],
            cwd=root,
            failure="FAIL autoreg V head=0 B=1 submit=1 row=1 col=0 inactive write",
        )

        # This low bit does not affect any of the 32 greedy choices.
        shutil.copy(BUILD / "llm_rope_kv.spv", modules)
        shader(
            modules,
            "q4_q8",
            *flip_last("%y_idx", 255, "%y_ptr", "%acc_out", lm_only=True),
        )
        verify(
            [AUTOREG],
            cwd=root,
            failure="FAIL autoreg logits B=1 submit=1 row=0 col=255 word mismatch",
        )
    print("Vulkan autoreg controls passed on llvmpipe")


if __name__ == "__main__":
    main()
