# SPDX-License-Identifier: (Apache-2.0 WITH LLVM-exception) OR MIT
"""From the exported root after make llm-smol gpu-smol, run python3 tools/compare-smol.py."""

import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

flags = [
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-O3",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-fno-lto",
    "-pthread",
    "-Itests/kernels",
]
outputs = []
with tempfile.TemporaryDirectory(dir="build") as tmp:
    for gpu in [False, True]:
        name = "vulkan_llm_smol" if gpu else "llm_smol"
        src = Path("tests/kernels", name + ".c").read_text()
        anchor = "    uint64_t h_tok    ="
        if src.count(anchor) != 1:
            raise SystemExit(f"Review output layout for changed {name} driver")
        buffers = (
            [("gen", "N_GEN"), ("b_log.mapped", "M.vocab")]
            if gpu
            else [
                ("gen_seq", "N_GEN"),
                ("logits_seq", "M.vocab"),
                ("K_seq", "kv_elems"),
                ("V_seq", "kv_elems"),
            ]
        )
        code = '    FILE *raw = fopen(argv[2], "wb"); if (!raw) return 7;\n'
        for buf, size in buffers:
            code += f"    if (fwrite({buf},4,{size},raw)!={size}) return 8;\n"
        if gpu:
            for buf in ["b_Kc", "b_Vc"]:
                code += f"    for (uint32_t j=0;j<NL;j++) if (fwrite((const uint8_t *){buf}.mapped+j*kv_layer_stride,4,kv_layer_elems,raw)!=kv_layer_elems) return 9;\n"
        code += "    if (fclose(raw)) return 10;\n"
        c = Path(tmp, name + ".c")
        c.write_text(src.replace(anchor, code + anchor))
        exe = Path(tmp, name)
        blob = Path(tmp, name + ".bin")
        env = os.environ.copy()
        env.pop("NIX_ENFORCE_NO_NATIVE", None)
        env["VK_DRIVER_FILES"] = env["AS_IF_ICD_DIR"] + "/radeon_icd.x86_64.json"
        subprocess.run(
            [
                "clang",
                *flags,
                c,
                "build/rmsnorm-x86_64.o",
                "-lm",
                "-lvulkan" if gpu else "-march=native",
                "-o",
                exe,
            ],
            check=True,
            env=env,
        )
        subprocess.run([exe, ".local/refs/smol-q4_0.gguf", blob], check=True, env=env)
        outputs.append(blob.read_bytes())
        print(
            name, len(outputs[-1]), hashlib.sha256(outputs[-1]).hexdigest(), flush=True
        )
    offset = 0
    for section, count in [
        ("tokens", 24),
        ("logits", 49152),
        ("keys", 374400),
        ("values", 374400),
    ]:
        end = offset + count * 4
        cpu, vk = [memoryview(b)[offset:end].cast("I") for b in outputs]
        if len(cpu) != count or len(vk) != count:
            raise SystemExit(f"Truncated {section}")
        if cpu != vk:
            i = next(i for i in range(count) if cpu[i] != vk[i])
            raise SystemExit(f"{section}[{i}] CPU {cpu[i]:08x} Vulkan {vk[i]:08x}")
        offset = end
    if any(len(b) != offset for b in outputs):
        raise SystemExit("Unexpected bytes after the value cache")
    print("Direct CPU and Vulkan comparison passed")
