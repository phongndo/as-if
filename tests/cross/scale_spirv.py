"""Call the SPIR-V scale, square root and reciprocal helpers on raw words."""

import argparse
import re
from pathlib import Path

HEADER = """OpCapability Shader
%ext = OpExtInstImport "GLSL.std.450"
OpMemoryModel Logical GLSL450
OpEntryPoint GLCompute %main "main" %id
OpExecutionMode %main LocalSize 64 1 1
OpDecorate %id BuiltIn GlobalInvocationId
OpDecorate %words ArrayStride 4
OpMemberDecorate %buf 0 Offset 0
OpDecorate %buf Block
OpDecorate %src DescriptorSet 0
OpDecorate %src Binding 0
OpDecorate %src NonWritable
OpDecorate %out DescriptorSet 0
OpDecorate %out Binding 1
OpDecorate %out NonReadable
%void = OpTypeVoid
%bool = OpTypeBool
%u32 = OpTypeInt 32 0
%s32 = OpTypeInt 32 1
%f32 = OpTypeFloat 32
%vec = OpTypeVector %u32 3
%pid = OpTypePointer Input %vec
%words = OpTypeRuntimeArray %u32
%buf = OpTypeStruct %words
%pb = OpTypePointer StorageBuffer %buf
%pw = OpTypePointer StorageBuffer %u32
%id = OpVariable %pid Input
%src = OpVariable %pb StorageBuffer
%out = OpVariable %pb StorageBuffer
%fn = OpTypeFunction %void
%shifts = OpConstant %u32 280
%zero = OpConstant %u32 0"""

CALLER = """%main = OpFunction %void None %fn
%entry = OpLabel
%ids = OpLoad %vec %id
%i = OpCompositeExtract %u32 %ids 0
%count = OpArrayLength %u32 %src 0
%valid = OpULessThan %bool %i %count
OpSelectionMerge %end None
OpBranchConditional %valid %run %end
%run = OpLabel
%address = OpAccessChain %pw %src %zero %i
%raw = OpLoad %u32 %address
%x = OpBitcast %f32 %raw
@OPERATION@
%res = OpBitcast %u32 %y
%target = OpAccessChain %pw %out %zero %i
OpStore %target %res
OpBranch %end
%end = OpLabel
OpReturn
OpFunctionEnd"""


def extract(path: Path, operation: str) -> None:
    print(HEADER)
    if operation != "scale2d":
        print(path.read_text())
        print(
            CALLER.replace(
                "@OPERATION@", f"%y = OpFunctionCall %f32 %rn_{operation} %x"
            )
        )
        return

    source = path.read_text()
    start = source.index("%fn_s2d")
    end = source.index("OpFunctionEnd", start) + len("OpFunctionEnd")
    body = source[start:end]
    used = set(re.findall(r"%\w+", body))
    for line in source[:start].splitlines():
        if "OpConstant " in line and line.split()[0] in used:
            print(line)
    print(body)
    print(
        CALLER.replace(
            "@OPERATION@",
            """%k = OpUMod %u32 %i %shifts
%shift = OpBitcast %s32 %k
%y = OpFunctionCall %f32 %scale2d %x %shift""",
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument(
        "--operation", choices=("scale2d", "sqrt", "reciprocal"), default="scale2d"
    )
    args = parser.parse_args()
    extract(args.path, args.operation)
