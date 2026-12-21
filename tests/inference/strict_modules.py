"""Check the final strict inference binaries without calling the strict generator.

Undo only the permitted changes in raw-ID disassembly and compare the
result byte for byte to a fresh assembly of the ordinary sources. These
are unoptimized modules built by the pinned assembler, with stable IDs.
"""

import re
import subprocess
import sys
from pathlib import Path

# (separate mul/add/sub sites, fused sites) including expanded helpers.
SITES = {
    "e8m0_quant": (4, 0),
    "mha_causal": (43, 7),
    "mha_pow2": (58, 7),
    "q4_q8": (3, 0),
    "rmsnorm_32": (3, 2),
    "rope_kv": (36, 7),
    "softmax_pow2": (22, 7),
    "swiglu": (7, 7),
    "vec_add": (1, 0),
}
MODES = ("DenormPreserve", "SignedZeroInfNanPreserve", "RoundingModeRTE")
SRC = Path("kernels/vulkan")
ENV = ["--target-env", "vulkan1.1"]


def assemble(source):
    return subprocess.check_output(
        ["spirv-as", *ENV, "--preserve-numeric-ids", "-o", "-"], input=source.encode()
    )


def decode(data):
    return subprocess.check_output(
        ["spirv-dis", "--raw-id", "--no-indent", "--no-header", "-"], input=data
    ).decode()


def ordinary(name):
    text = (SRC / f"llm_{name}.spvasm").read_text()
    return assemble(
        text.replace("; @include rn32.spvinc", (SRC / "rn32.spvinc").read_text())
    )


def verify(name, text, reference):
    entry = re.findall(r'^OpEntryPoint GLCompute (%\d+) "main"', text, re.MULTILINE)
    scalar = re.findall(r"^(%\d+) = OpTypeFloat 32$", text, re.MULTILINE)
    if len(entry) != 1 or len(scalar) != 1:
        raise ValueError(f"{name}: expected one compute entry and float type")
    expected = {f"OpExecutionMode {entry[0]} {mode} 32" for mode in MODES}
    expected.update(f"OpCapability {mode}" for mode in MODES)
    expected.add('OpExtension "SPV_KHR_float_controls"')
    count, fused = SITES[name]
    if fused:
        expected.update(("OpCapability FMAKHR", 'OpExtension "SPV_KHR_fma"'))
    lines = text.splitlines()
    if any(lines.count(item) != 1 for item in expected):
        raise ValueError(f"{name}: missing or duplicate strict controls")
    separate = re.findall(r"^(%\d+) = OpF(?:Add|Mul|Sub) ", text, re.MULTILINE)
    sites = re.findall(rf"^(%\d+) = OpFmaKHR {scalar[0]} ", text, re.MULTILINE)
    protected = re.findall(r"^OpDecorate (%\d+) NoContraction$", text, re.MULTILINE)
    if (
        (len(separate), len(sites)) != (count, fused)
        or sorted(separate + sites) != sorted(protected)
        or re.search(r"= OpExtInst .* Fma |OpFDiv | Sqrt | InverseSqrt ", text)
    ):
        raise ValueError(f"{name}: unexpected floating-point operations or decorations")
    restored = "\n".join(line for line in lines if line not in expected)
    if fused:
        (glsl,) = re.findall(
            r'^(%\d+) = OpExtInstImport "GLSL.std.450"$', text, re.MULTILINE
        )
        restored = restored.replace(
            f"OpFmaKHR {scalar[0]} ", f"OpExtInst {scalar[0]} {glsl} Fma "
        )
    if assemble(restored) != reference:
        raise ValueError(f"{name}: changed instructions or stale inputs")


def reject(name, data, reference, reason):
    # Each corruption must be a valid Vulkan module. Generic rejection of
    # malformed binaries would not show that the extra checks did any work.
    subprocess.run(["spirv-val", *ENV, "-"], input=data, check=True)
    try:
        verify(name, decode(data), reference)
    except ValueError as err:
        if reason in str(err):
            return
        raise
    raise ValueError(f"{name}: accepted mutation, expected {reason}")


def main(paths):
    files = {f"llm_{key}.strict.spv": key for key in SITES}
    if sorted(paths) != sorted(Path("build") / name for name in files):
        raise ValueError("wrong strict inference module list")
    for p in paths:
        name = files[p.name]
        data = p.read_bytes()
        subprocess.run(["spirv-val", *ENV, "-"], input=data, check=True)
        text = decode(data)
        source = ordinary(name)
        verify(name, text, source)
        if assemble(text) != data:
            raise ValueError(f"{p}: loss of information in disassembly")
        reject(name, source, source, "strict controls")
        if name == "rmsnorm_32":
            for mode in MODES:
                changed = re.sub(
                    rf"^OpExecutionMode .* {mode} 32$", "", text, flags=re.MULTILINE
                )
                reject(name, assemble(changed), source, "strict controls")
            changed = text.replace("OpFMul ", "OpFSub ", 1)
            reject(name, assemble(changed), source, "changed instructions")
            changed = re.sub(
                r"^OpDecorate %\d+ NoContraction$",
                "",
                text,
                count=1,
                flags=re.MULTILINE,
            )
            reject(name, assemble(changed), source, "decorations")
            changed = re.sub(
                r"OpFmaKHR (%\d+) ", r"OpExtInst \1 %1 Fma ", text, count=1
            )
            reject(name, assemble(changed), source, "operations")
    print(
        "Strict SPIR-V verified 9 binaries, 37 fused sites and valid negative controls"
    )


if __name__ == "__main__":
    main(list(map(Path, sys.argv[1:])))
