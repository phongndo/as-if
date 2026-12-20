"""Live physical RADV RDNA 2 ISA pin for AsIf.GPU.AMDHypot.image.

Compiles build/hypot_lt_core.spv on the host's physical AMD RDNA 2 GPU via
Mesa RADV (MESA_SHADER_CACHE_DISABLE=true RADV_DEBUG=shaders), extracts the
emitted native gfx1036 machine-code words, and checks byte-for-byte equality
against the Lean constant AsIf.GPU.AMDHypot.image via Lean's kernel.
"""

import hashlib
import os
import re
import struct
import subprocess
import sys
from pathlib import Path


def main():
    icd_dir = os.environ.get("AS_IF_ICD_DIR")
    if not icd_dir:
        sys.exit("AS_IF_ICD_DIR not set; enter the Nix shell.")
    env = dict(os.environ)
    env["VK_DRIVER_FILES"] = str(Path(icd_dir) / "radeon_icd.x86_64.json")
    env["MESA_SHADER_CACHE_DISABLE"] = "true"
    env["RADV_DEBUG"] = "shaders"

    proc = subprocess.run(
        ["./build/test-vulkan-hypot", "build"],
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    blocks = proc.stderr.split("disasm:\n")[1:]
    if len(blocks) < 4:
        sys.exit(f"expected >= 4 RADV shader disasm blocks, found {len(blocks)}")
    # 4th pipeline created in test-vulkan-hypot is hypot_lt_core.spv
    s4 = blocks[3].split("MEM_ORDERED")[0]
    words = []
    for line in s4.splitlines():
        if ";" in line:
            for tok in line.split(";")[1].strip().split():
                if re.fullmatch(r"[0-9a-f]{8}", tok):
                    words.append(int(tok, 16))
    if not words:
        sys.exit("failed to parse RDNA 2 machine-code words from RADV_DEBUG=shaders")

    raw = b"".join(struct.pack("<I", w) for w in words)
    proof = Path("build/RadvHypotImage.lean")
    proof.write_text(
        f"import AsIf\n"
        f"example : AsIf.GPU.AMDHypot.image = {[w for w in words]} := by decide +kernel\n",
        encoding="utf-8",
    )
    subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(proof)], check=True
    )
    print(
        f"RADV live hypot_lt_core: {len(words)} dwords ({len(raw)} bytes), "
        f"SHA-256 {hashlib.sha256(raw).hexdigest()} matched AsIf.GPU.AMDHypot.image (kernel-verified)"
    )


if __name__ == "__main__":
    main()
