"""Recreate the published FMA/sqrt/reciprocal experiment on the old shader."""

import hashlib
import subprocess
import tempfile
from pathlib import Path

from rms_rows import BATCH, outputs, stages

HARNESS = "build/test-vulkan-llm-rmsnorm"
ORIGINAL = "ebca6bc4c94808d5f8ab40b21b4479f049c9e6c6032287fa42127557dc119bbd"


def change(s: str, before: str, after: str) -> str:
    if s.count(before) != 1:
        raise ValueError(f"expected one occurrence of {before!r}")
    return s.replace(before, after)


def variant(mask: int) -> str:
    source = Path("build/old-rms.spvasm").read_text()
    if mask & 4:
        source = change(
            source,
            "OpDecorate %rsum NoContraction",
            "OpDecorate %anxt NoContraction\n"
            "OpDecorate %mean_sq NoContraction\n"
            "OpDecorate %rsum NoContraction",
        )
    if mask & 3:
        lib = Path("kernels/vulkan/rn32.spvinc").read_text()
        source = change(source, "%main = OpFunction", lib + "\n%main = OpFunction")
    if mask & 2:
        source = change(source, "OpDecorate %rms NoContraction", "")
        source = change(
            source,
            "OpExtInst %f32 %ext Sqrt %mean_sq",
            "OpFunctionCall %f32 %rn_sqrt %mean_sq",
        )
    if mask & 1:
        source = change(source, "OpDecorate %inv_rms NoContraction", "")
        source = change(
            source, "OpFDiv %f32 %f1 %rms", "OpFunctionCall %f32 %rn_reciprocal %rms"
        )
    return source


def main() -> None:
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        binary = Path(tmp) / "rms.spv"
        for mask in range(8):
            subprocess.run(
                ["spirv-as", "--target-env", "vulkan1.1", "-o", binary, "-"],
                input=variant(mask).encode(),
                check=True,
            )
            subprocess.run(
                ["spirv-val", "--target-env", "vulkan1.1", binary], check=True
            )
            digest = hashlib.sha256(binary.read_bytes()).hexdigest()
            if mask == 0 and digest != ORIGINAL:
                raise SystemExit("original binary changed, check the pinned tools")
            for d in (32, 96, 576):
                got = outputs([HARNESS, str(binary)], d)
                sparse = got[::d]
                if sum(bool(x) for x in got) != sum(bool(x) for x in sparse):
                    raise ValueError("unexpected nonzero outside column 0")
                wrong = sum(sparse[b] != stages(b + 1, d)[-1] for b in range(BATCH))
                words = " ".join(f"{sparse[i - 1]:08x}" for i in (11, 18, 41))
                print(f"FSR={mask:03b} d={d} wrong={wrong} probes={words} spv={digest}")
                if mask == 7 and wrong:
                    raise SystemExit("all three repairs were insufficient")


if __name__ == "__main__":
    main()
