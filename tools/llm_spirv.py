"""Expand the shared binary32 operations and check inference shader rounding sites."""

import argparse
import re
from pathlib import Path

INCLUDE = "; @include rn32.spvinc"
CONTROLS = ("DenormPreserve", "SignedZeroInfNanPreserve", "RoundingModeRTE")


def expand(path: Path) -> str:
    source = path.read_text()
    decorated = set(re.findall(r"OpDecorate (%\w+) NoContraction", source))
    operations = set(
        re.findall(
            r"(%\w+)\s*= (?:OpF(?:Mul|Sub|Add)|OpExtInst %f32 %ext Fma) ", source
        )
    )
    if operations != decorated:
        raise ValueError(
            f"{path}: check NoContraction {sorted(operations ^ decorated)}"
        )
    if "OpFDiv " in source or "%ext Sqrt " in source:
        raise ValueError(f"{path}: expected calls to rn32.spvinc")
    if "OpFunctionCall %f32 %rn_" in source:
        if source.count(INCLUDE) != 1:
            raise ValueError(f"{path}: expected one {INCLUDE}")
        source = source.replace(INCLUDE, path.with_name("rn32.spvinc").read_text())
    return source


def strict(source: str) -> str:
    """Build the Vulkan-KHR variant. The host must enable these capabilities."""
    capability = "OpCapability Shader"
    launch = "OpExecutionMode %main LocalSize"
    if source.count(capability) != 1 or source.count(launch) != 1:
        raise ValueError("expected one shader with a fixed local size")
    extensions = [capability, *(f"OpCapability {c}" for c in CONTROLS)]
    fma = "OpExtInst %f32 %ext Fma "
    if fma in source:
        extensions.extend(["OpCapability FMAKHR", 'OpExtension "SPV_KHR_fma"'])
        source = source.replace(fma, "OpFmaKHR %f32 ")
    extensions.append('OpExtension "SPV_KHR_float_controls"')
    source = source.replace(capability, "\n".join(extensions))
    modes = [f"OpExecutionMode %main {c} 32" for c in CONTROLS]
    return source.replace(launch, "\n".join([*modes, launch]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args()
    module = expand(args.source)
    print(strict(module) if args.strict else module, end="")
