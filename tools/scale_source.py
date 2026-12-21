"""Keep the same scale-down arithmetic in standalone CUDA and Metal files."""

from argparse import ArgumentParser
from pathlib import Path

SOURCE = Path("kernels/x86_64/scale_down.h")
KERNELS = [
    Path("kernels/cuda/asif_cuda_math.h"),
    Path("kernels/cuda/asif_smol_cuda.cu"),
    Path("kernels/metal/asif_llm.metal"),
    Path("kernels/metal/asif_transformer.metal"),
]
BEGIN = "// Begin generated scale helper (tools/scale_source.py)"
END = "// End generated scale helper"


def scale_source(*, metal=False, standalone=False):
    source = SOURCE.read_text()
    start = source.index("static inline uint32_t asif_scale_down_bits(")
    end = source.index("\n}", start) + 2
    body = source[start:end]
    if metal:
        body = body.replace("uint32_t", "uint")
    elif standalone:
        body = "ASIF_HD " + body
    else:
        body = body.replace("static inline", "ASIF_HD")
    return f"{BEGIN}\n{body}\n{END}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    # SPIR-V has a separate transcription. Require the two shaders
    # to share every instruction and constant in the helper.
    shaders = Path("kernels/vulkan")
    base = (shaders / "llm_mha_causal.spvasm").read_text()
    marker = "; Begin shared scale helper (tools/scale_source.py)"
    trailer = "; End shared scale helper"
    target = shaders / "llm_mha_pow2.spvasm"
    dest = target.read_text()
    for text in (base, dest):
        if text.count(marker) != 1 or text.count(trailer) != 1:
            raise ValueError("ambiguous SPIR-V scale helper boundaries")
    body = base[base.index(marker) : base.index(trailer)]
    updated = dest[: dest.index(marker)] + body + dest[dest.index(trailer) :]
    if updated != dest:
        if not args.write:
            raise SystemExit(f"run python3 tools/scale_source.py --write for {target}")
        target.write_text(updated)

    for path in KERNELS:
        text = path.read_text()
        if text.count(BEGIN) != 1 or text.count(END) != 1:
            raise ValueError(f"{path} has ambiguous scale helper boundaries")
        start = text.index(BEGIN)
        end = text.index(END, start) + len(END)
        body = scale_source(metal=path.suffix == ".metal")
        if text[start:end] != body:
            if not args.write:
                raise SystemExit(
                    f"run python3 tools/scale_source.py --write for {path}"
                )
            path.write_text(text[:start] + body + text[end:])


if __name__ == "__main__":
    main()
