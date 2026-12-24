"""Compare the PTX semantics of AsIf/GPU/PTX64 with a GPU, instruction form by instruction form.

  python3 -B tests/isa/ptx_forms.py make DIR   write forms.ptx, forms.json and forms.list to DIR
  lake env lean --run tests/isa/PtxForms.lean DIR/forms.list DIR/expected.bin
                                               the words that the Lean semantics gives
  python3 -B tests/isa/ptx_forms.py pack DIR   compress expected.bin
  python3 ptx_forms.py run DIR                 on a machine with a GPU, beside ptx64_device.py: compile
                                               forms.ptx, run every test and compare
  python3 -B tests/isa/ptx_forms.py plant DIR  change one expected word of some tests, which `run`
                                               has to report

Every instruction form of kernels/ptx/*/library.ptx that computes in registers has a test, with
immediates from the text. Memory, parameters, tables and calls have tests written by hand. The inputs
are the products of lists of edge values, so this is a sample of the inputs and not a proof. A test of
rounded arithmetic, `neg` or `abs` accepts every NaN for a NaN. All other results must have equal bits.
"""

import json
import lzma
import re
import struct
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] if len(Path(__file__).resolve().parents) > 2 else None
TEXTS = ("math64/library.ptx", "math64/memory.ptx", "math32/library.ptx")
LIMIT = 23**3  # rows of a test

M64 = 2**64 - 1


def f64(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def f32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def noise(n, bits, seed):
    out, x = [], seed
    for _ in range(n):
        x = (x * 6364136223846793005 + 1442695040888963407) % 2**64
        out.append((x ^ x >> 29) % 2**bits)
    return out


def both(words, sign):
    return [w for x in words for w in (x, x | sign)]


LISTS = {
    "D": [0, 1, M64, 2**63, 2**63 - 1, 2**32, 2**32 - 1, 2**31, 2, 3, 2**52, 2**52 - 1, 2**64 - 2, 63,
          64, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 2**63 + 1, 2**33 + 5, 7, 8, 31, 2**62, 1023]
         + noise(12, 64, 7) + noise(4, 40, 9),
    # the upper half is noise that no 32-bit operation may see
    "R": [w | n << 32 for w, n in zip([0, 1, 2**32 - 1, 2**31, 2**31 - 1, 31, 32, 33, 63, 64, 65, 2, 3,
          2**32 - 32, 2**32 - 64, 2**32 - 31, 7, 8, 11, 12, 24, 52, 53, 127, 128, 255, 256, 1075, 2**16,
          0x55555555, 0xAAAAAAAA, 2**30] + noise(8, 32, 3), noise(40, 32, 5), strict=True)],
    "Df": both([f64(1.0), 0, 0x7FF0000000000000, 0x7FF8000000000000, f64(0.5), f64(1.5), f64(2.5),
          0x3FF0000000000001, 0x3FEFFFFFFFFFFFFF, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000,
          0x7FEFFFFFFFFFFFFF, f64(2.0**31), f64(2.0**31 - 0.5), f64(2.0**63), f64(2.0**52 + 0.5),
          f64(2.0**51 + 0.5), f64(2.0**64), 0x7FF0000000000001, 0x7FF8000000000123,
          # around the numbers and the bounds of binary32
          f64(1 + 2.0**-24), f64(1 + 2.0**-24 + 2.0**-52), f64(1 + 3 * 2.0**-24), 0x47EFFFFFEFFFFFFF,
          0x47EFFFFFF0000000, f64(2.0**-149), f64(2.0**-150), f64(3 * 2.0**-150), f64(2.0**-126)],
          2**63) + [w % 2**63 for w in noise(6, 64, 11)],
    "Rf": [w | n << 32 for w, n in zip(both([f32(1.0), 0, 0x7F800000, 0x7FC00000, f32(0.5), f32(1.5),
          f32(2.5), 0x3F800001, 0x3F7FFFFF, 1, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, f32(2.0**31),
          0x4EFFFFFF, f32(2.0**22 + 0.5), f32(2.0**23 + 1), 0x7F800001, 0x7FC00123, f32(3.0)], 2**31)
          + noise(8, 31, 13), noise(48, 32, 17), strict=True)],
    # for a*b + c with one rounding
    "Dfm": [f64(1.0), 0x3FF0000000000001, 0xBFF0000000000001, 0x3FEFFFFFFFFFFFFF, f64(-1.0), 0, 2**63,
          0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000001, 0x7FEFFFFFFFFFFFFF, 1, 2**63 + 1,
          f64(2.0**-537), f64(2.0**-53), f64(-(2.0**-54)), f64(3.0), f64(0.1), 0x000FFFFFFFFFFFFF,
          f64(2.0**600), f64(2.0**-600), 0x3CA0000000000001, f64(-(2.0**-106))],
    "Rfm": [f32(1.0), 0x3F800001, 0xBF800001, 0x3F7FFFFF, f32(-1.0), 0, 2**31, 0x7F800000, 0xFF800000,
          0x7FC00001, 0x7F7FFFFF, 1, 2**31 + 1, f32(2.0**-75), f32(2.0**-24), f32(-(2.0**-25)), f32(3.0),
          f32(0.1), 0x007FFFFF, f32(2.0**70), f32(2.0**-70), 0x33800001, f32(-(2.0**-48))],
    "P": [0, 1],
    "Dn": [1, 2, 3, 7, 8, 10, 2**32, 2**32 - 1, 2**63, M64, 2**52, 5, 1000003] + noise(6, 64, 19),
    "Rn": [1, 2, 3, 7, 8, 10, 2**31, 2**32 - 1, 2**31 - 1, 5, 1000003] + noise(6, 31, 21),
}  # fmt: skip
KIND = {"%rd": "D", "%r": "R", "%p": "P"}
SKIP = {"bra", "call", "ret", "exit", "trap", "ld", "st", "cvta"}
# The result is a number whose NaN has no defined bits.
FREE = {"add", "sub", "mul", "div", "fma", "rcp", "sqrt", "neg", "abs", "cvt"}


def forms():
    """The register forms of the texts: a template, the kinds of its operands, and immediates."""
    seen = {}
    for name in TEXTS:
        for line in (ROOT / "kernels/ptx" / name).read_text().split("\n"):
            m = re.match(r"\t([a-z][\w.]*)\s+(.*);$", line)
            if not m or m[1].split(".")[0] in SKIP or ".cc." in m[1]:
                continue
            op, rest = m[1], m[2]
            if re.search(r"[A-Za-z_$][\w$]*_[\w$]*|%SP|ASIF", re.sub(r"0[df][0-9A-F]+", "", rest)):
                continue  # names of variables
            kinds, numbers = [], []

            def swap(t, kinds=kinds, numbers=numbers):
                if t[1]:
                    kinds.append(KIND[t[1]])
                    return f"<{len(kinds) - 1}>"
                numbers.append(t[0])
                return f"#{len(numbers) - 1}#"

            shape = re.sub(r"(%rd|%r|%p)\d+|0[df][0-9A-F]+|-?\d+", swap, rest)
            seen.setdefault((op, shape, tuple(kinds)), Counter())[tuple(numbers)] += 1
    for (op, shape, kinds), numbers in sorted(seen.items()):
        order = [n for n, _ in numbers.most_common()]
        value = lambda n: [int(x[2:], 16) if x[:2] in ("0d", "0f") else int(x) for x in n]
        picks = dict.fromkeys([order[0], min(order, key=value), max(order, key=value), order[-1]])
        for n in picks:
            near = [(v + i) % 2**64 for v in value(n) for i in (-1, 0, 1)]
            yield op, re.sub(r"#(\d+)#", lambda m, n=n: n[int(m[1])], shape), kinds, near


HEAD = """\t.reg .pred \t%p<20>;
\t.reg .b32 \t%r<40>;
\t.reg .b64 \t%rd<40>;
"""


def function(name, body, words, local="", params=3):
    ps = ",\n".join(f"\t.param .b64 {name}_param_{i}" for i in range(params))
    result = f".param .align 8 .b8 func_retval0[{8 * words}]"
    return f".visible .func  ({result}) {name}(\n{ps}\n)\n{{\n{local}{HEAD}\n// %bb.0:\n{body}\tret;\n}}\n"


def register_test(name, op, shape, kinds):
    parts = op.split(".")
    outs = 2 if shape.startswith("{") else 1
    float_result = parts[0] in FREE and parts[1] not in ("lo", "hi", "wide") and parts[-1][0] == "f"
    if parts[0] == "cvt":
        float_result = parts[-2][0] == "f"
    body, regs, lists, inputs = "", [], [], 0
    for i, k in enumerate(kinds):
        reg = {"D": "%rd", "R": "%r", "P": "%p"}[k] + str(10 + i)
        regs.append(reg)
        if i < outs:
            continue
        body += f"\tld.param.b64 \t%rd{20 + i}, [{name}_param_{inputs}];\n"
        inputs += 1
        if k == "D":
            body += f"\tmov.b64 \t{reg}, %rd{20 + i};\n"
        elif k == "R":
            body += f"\tcvt.u32.u64 \t{reg}, %rd{20 + i};\n"
        else:
            body += f"\tand.b64 \t%rd{20 + i}, %rd{20 + i}, 1;\n\tsetp.ne.b64 \t{reg}, %rd{20 + i}, 0;\n"
        number = parts[-1][0] == "f" and k != "P"
        lists.append(k + ("f" if number else ""))
    if parts[0] == "rem":
        lists[-1] += "n"
    if parts[0] == "fma" and len(lists) == 3:
        lists = [k + "m" for k in lists]
    body += f"\t{op} \t" + re.sub(r"<(\d+)>", lambda m: regs[int(m[1])], shape) + ";\n"
    for i in range(outs):
        k, reg = kinds[i], regs[i]
        if k == "R":
            body += f"\tcvt.u64.u32 \t%rd{30 + i}, {reg};\n"
        elif k == "P":
            body += f"\tselp.b64 \t%rd{30 + i}, 1, 0, {reg};\n"
        else:
            body += f"\tmov.b64 \t%rd{30 + i}, {reg};\n"
        body += f"\tst.param.b64 \t[func_retval0+{8 * i}], %rd{30 + i};\n"
    free = {"D": "d", "R": "s"}.get(kinds[0], "") if float_result else ""
    return function(name, body, outs), outs, lists, free, f"{op} {shape}"


LOAD = "".join(f"\tld.param.b64 \t%rd{i + 1}, [NAME_param_{i}];\n" for i in range(3))
DEPOT = "\t.local .align 16 .b8 \t__local_depot0[48];\n\t.reg .b64 \t%SP;\n\t.reg .b64 \t%SPL;\n"
START = "\tmov.b64 \t%SPL, __local_depot0;\n\tcvta.local.u64 \t%SP, %SPL;\n"
OUT = "\tst.param.b64 \t[func_retval0+{}], {};\n"

HELPERS = """.weak .func  (.param .align 8 .b8 func_retval0[16]) helper_pair(
\t.param .align 8 .b8 helper_pair_param_0[16],
\t.param .b32 helper_pair_param_1
)
{
\t.reg .b32 \t%r<9>;
\t.reg .b64 \t%rd<9>;

\tld.param.b64 \t%rd1, [helper_pair_param_0];
\tld.param.b32 \t%r1, [helper_pair_param_0+8];
\tld.param.b32 \t%r2, [helper_pair_param_1];
\tsub.s32 \t%r3, %r1, %r2;
\tcvt.u64.u32 \t%rd2, %r3;
\tst.param.v2.b64 \t[func_retval0], {%rd2, %rd1};
\tret;
}
.weak .func helper_write(
\t.param .b64 helper_write_param_0,
\t.param .b64 helper_write_param_1
)
{
\t.reg .b64 \t%rd<9>;

\tld.param.b64 \t%rd1, [helper_write_param_0];
\tld.param.b64 \t%rd2, [helper_write_param_1];
\tst.b64 \t[%rd1], %rd2;
\tld.b64 \t%rd3, [%rd1+8];
\tnot.b64 \t%rd4, %rd3;
\tst.b64 \t[%rd1+8], %rd4;
\tret;
}
.weak .func  (.param .b64 func_retval0) helper_choose(
\t.param .b64 helper_choose_param_0,
\t.param .b64 helper_choose_param_1,
\t.param .b32 helper_choose_param_2
)
{
\t.reg .pred \t%p<9>;
\t.reg .b32 \t%r<9>;
\t.reg .b64 \t%rd<9>;

\tld.param.b32 \t%r2, [helper_choose_param_2];
\tsetp.eq.b32 \t%p1, %r2, 0;
\tmov.b64 \t%rd6, helper_choose_param_1;
\tmov.b64 \t%rd7, helper_choose_param_0;
\tselp.b64 \t%rd8, %rd7, %rd6, %p1;
\tld.param.b64 \t%rd5, [%rd8];
\tst.param.b64 \t[func_retval0], %rd5;
\tret;
}
.weak .func  (.param .b64 func_retval0) helper_taken(
\t.param .align 8 .b8 helper_taken_param_0[16]
)
{
\t.reg .b64 \t%rd<9>;

\tmov.b64 \t%rd1, helper_taken_param_0;
\tld.local.b64 \t%rd2, [%rd1];
\tld.local.s32 \t%rd3, [%rd1+8];
\txor.b64 \t%rd4, %rd2, %rd3;
\tst.param.b64 \t[func_retval0], %rd4;
\tret;
}
"""  # noqa: E501


def call(target, params, args, result=0):
    body = "\t{ // callseq 0, 0\n"
    body += "".join(f"\t.param {p}param{i}{n};\n" for i, (p, n) in enumerate(params))
    body += f"\t.param {result};\n" if result else ""
    body += args
    names = ", ".join(f"param{i}" for i in range(len(params)))
    return body + f"\tcall.uni {'(retval0), ' if result else ''}{target}, ({names});\n"


def hand_tests():
    """Name, body, words of the result, lists, memory in .local, and what the test is about."""
    b64 = (".b64 \t", "")
    yield "carry_add", LOAD + (
        "\tadd.cc.s64 \t%rd4, %rd1, %rd2;\n\taddc.cc.s64 \t%rd5, %rd3, %rd1;\n"
        "\taddc.cc.s64 \t%rd6, %rd2, -1;\n\taddc.cc.s64 \t%rd7, %rd3, 0;\n"
        + "".join(OUT.format(8 * i, f"%rd{4 + i}") for i in range(4))), 4, ["D", "D", "D"], "", "add.cc, addc.cc"  # fmt: skip
    yield "carry_sub", LOAD + (
        "\tsub.cc.s64 \t%rd4, %rd1, %rd2;\n\tsubc.cc.s64 \t%rd5, %rd3, %rd1;\n"
        "\tsubc.cc.s64 \t%rd6, %rd2, 0;\n\tsubc.cc.s64 \t%rd7, 0, %rd3;\n"
        + "".join(OUT.format(8 * i, f"%rd{4 + i}") for i in range(4))), 4, ["D", "D", "D"], "", "sub.cc, subc.cc"  # fmt: skip
    yield "carry_imm", LOAD + (
        "\tadd.cc.s64 \t%rd4, %rd1, -1;\n\taddc.cc.s64 \t%rd5, %rd2, -1;\n"
        "\tsub.cc.s64 \t%rd6, 0, %rd1;\n\tsubc.cc.s64 \t%rd7, %rd2, 0;\n"
        + "".join(OUT.format(8 * i, f"%rd{4 + i}") for i in range(4))), 4, ["D", "D", "D"], "", "carry with immediates"  # fmt: skip
    yield "local", LOAD + START + (
        "\tcvt.u32.u64 \t%r1, %rd3;\n"
        "\tst.local.b64 \t[%SPL], %rd1;\n\tst.local.b32 \t[%SPL+8], %r1;\n\tst.local.b32 \t[%SPL+12], -5;\n"
        "\tst.local.v2.b64 \t[%SPL+16], {%rd2, %rd3};\n\tst.local.v2.b32 \t[%SPL+32], {%r1, 7};\n"
        "\tst.local.b32 \t[%SPL+40], %rd1;\n\tst.local.b32 \t[%SPL+44], %rd2;\n"
        "\tadd.u64 \t%rd10, %SP, 16;\n\tcvta.to.local.u64 \t%rd11, %rd10;\n"
        "\tld.local.v2.b64 \t{%rd12, %rd13}, [%rd11];\n\tld.b64 \t%rd14, [%rd10+-8];\n"
        "\tld.local.s32 \t%rd15, [%SPL+8];\n\tld.local.b32 \t%rd16, [%SPL+4];\n"
        "\tld.local.b64 \t%rd17, [%SPL+32];\n\tld.b64 \t%rd18, [%rd10+24];\n"
        "\txor.b64 \t%rd12, %rd12, %rd17;\n\tadd.s64 \t%rd15, %rd15, %rd13;\n\tadd.s64 \t%rd14, %rd14, %rd18;\n"
        + OUT.format(0, "%rd12") + OUT.format(8, "%rd14") + OUT.format(16, "%rd15")
        + OUT.format(24, "%rd16")), 4, ["D", "D", "D"], DEPOT, "ld and st of .local memory, cvta"  # fmt: skip
    yield "struct", LOAD + (
        "\tcvt.u32.u64 \t%r1, %rd2;\n"
        + call("helper_pair", [(".align 8 .b8 \t", "[16]"), (".b32 \t", "")],
               "\tst.param.b32 \t[param1], %rd3;\n\tst.param.b32 \t[param0+8], %r1;\n"
               "\tst.param.b64 \t[param0], %rd1;\n", ".align 8 .b8 \tretval0[16]")
        + "\tld.param.v2.b64 \t{%rd4, %rd5}, [retval0];\n\t} // callseq 0\n"
        + OUT.format(0, "%rd4") + OUT.format(8, "%rd5")), 2, ["D", "R", "R"], "", "a struct as parameter and result, st.param.b32 of a 64-bit register"  # fmt: skip
    yield "pointer", LOAD + START + (
        "\tst.local.b64 \t[%SPL+8], %rd2;\n\tst.local.b64 \t[%SPL+16], %rd3;\n\tadd.u64 \t%rd4, %SP, 8;\n"
        + call("helper_write", [b64, b64], "\tst.param.b64 \t[param1], %rd1;\n\tst.param.b64 \t[param0], %rd4;\n")
        + "\t} // callseq 0\n\tld.local.b64 \t%rd5, [%SPL+8];\n\tld.local.b64 \t%rd6, [%SPL+16];\n"
        + OUT.format(0, "%rd5") + OUT.format(8, "%rd6") + OUT.format(16, "%rd2")), 3, ["D", "D", "D"], DEPOT, "a call that writes to memory of its caller"  # fmt: skip
    yield "choose", LOAD + (
        call("helper_choose", [b64, b64, (".b32 \t", "")],
             "\tst.param.b32 \t[param2], %rd3;\n\tst.param.b64 \t[param1], %rd2;\n"
             "\tst.param.b64 \t[param0], %rd1;\n", ".b64 \tretval0")
        + "\tld.param.b64 \t%rd4, [retval0];\n\t} // callseq 0\n" + OUT.format(0, "%rd4")), 1, ["D", "D", "P"], "", "ld.param with an address in a register"  # fmt: skip
    yield "taken", LOAD + (
        call("helper_taken", [(".align 8 .b8 \t", "[16]")],
             "\tst.param.v2.b64 \t[param0], {%rd1, %rd2};\n", ".b64 \tretval0")
        + "\tld.param.b64 \t%rd4, [retval0];\n\t} // callseq 0\n" + OUT.format(0, "%rd4")), 1, ["D", "D"], "", "ld.local from the address of a parameter"  # fmt: skip
    yield "table", LOAD + (
        "\tand.b64 \t%rd4, %rd1, 7;\n\tshl.b64 \t%rd5, %rd4, 3;\n\tmov.b64 \t%rd6, TEST_TABLE;\n"
        "\tadd.s64 \t%rd7, %rd6, %rd5;\n\tld.global.nc.b64 \t%rd8, [%rd7];\n"
        "\tld.global.nc.b32 \t%r1, [%rd7+4];\n\tcvta.global.u64 \t%rd9, %rd6;\n\tld.b64 \t%rd10, [%rd9+16];\n"
        "\tcvt.u64.u32 \t%rd11, %r1;\n"
        + OUT.format(0, "%rd8") + OUT.format(8, "%rd11") + OUT.format(16, "%rd10")), 3, ["D"], "", "ld.global.nc, cvta.global"  # fmt: skip
    yield "tmp", LOAD + (
        "\t{ .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd1; }\n\tcvt.u64.u32 \t%rd4, %r1;\n"
        + OUT.format(0, "%rd4")), 1, ["D"], "", "mov.b64 {tmp, R}, D with a register of the block"  # fmt: skip
    yield "loop", LOAD + (
        "\tand.b64 \t%rd4, %rd1, 15;\n$L__BB0_1:\n\t.pragma \"nounroll\";\n"
        "\tsetp.eq.b64 \t%p1, %rd4, 0;\n\t@%p1 bra \t$L__BB0_3;\n// %bb.2:\n"
        "\tmul.lo.s64 \t%rd2, %rd2, %rd2;\n\tadd.s64 \t%rd2, %rd2, %rd4;\n\tadd.s64 \t%rd4, %rd4, -1;\n"
        "\tsetp.gt.u64 \t%p2, %rd2, 1000;\n\t@!%p2 bra \t$L__BB0_1;\n\tbra.uni \t$L__BB0_1;\n"
        "$L__BB0_3:\n" + OUT.format(0, "%rd2")), 1, ["D", "D"], "", "branches"  # fmt: skip


TABLE = noise(8, 64, 23)

KERNEL = """.visible .entry NAME_run(
\t.param .u64 NAME_run_param_0,
\t.param .u64 NAME_run_param_1,
\t.param .u64 NAME_run_param_2,
\t.param .u64 NAME_run_param_3,
\t.param .u64 NAME_run_param_4,
\t.param .u64 NAME_run_param_5,
\t.param .u64 NAME_run_param_6
)
{
\t.reg .pred \t%p<4>;
\t.reg .b32 \t%r<8>;
\t.reg .b64 \t%rd<60>;

\tld.param.u64 \t%rd1, [NAME_run_param_0];
\tld.param.u64 \t%rd2, [NAME_run_param_1];
\tld.param.u64 \t%rd3, [NAME_run_param_2];
\tld.param.u64 \t%rd4, [NAME_run_param_3];
\tld.param.u64 \t%rd5, [NAME_run_param_4];
\tld.param.u64 \t%rd6, [NAME_run_param_5];
\tld.param.u64 \t%rd7, [NAME_run_param_6];
\tmov.u32 \t%r1, %ctaid.x;
\tmov.u32 \t%r2, %ntid.x;
\tmov.u32 \t%r3, %tid.x;
\tmad.lo.s32 \t%r4, %r1, %r2, %r3;
\tcvt.u64.u32 \t%rd10, %r4;
\tmul.lo.s64 \t%rd11, %rd2, %rd4;
\tmul.lo.s64 \t%rd11, %rd11, %rd6;
\tsetp.ge.u64 \t%p1, %rd10, %rd11;
\t@%p1 bra \t$L__BB1_9;
\trem.u64 \t%rd12, %rd10, %rd2;
\tdiv.u64 \t%rd13, %rd10, %rd2;
\trem.u64 \t%rd14, %rd13, %rd4;
\tdiv.u64 \t%rd15, %rd13, %rd4;
\tshl.b64 \t%rd12, %rd12, 3;
\tshl.b64 \t%rd14, %rd14, 3;
\tshl.b64 \t%rd15, %rd15, 3;
\tadd.s64 \t%rd12, %rd12, %rd1;
\tadd.s64 \t%rd14, %rd14, %rd3;
\tadd.s64 \t%rd15, %rd15, %rd5;
\tld.global.u64 \t%rd16, [%rd12];
\tld.global.u64 \t%rd17, [%rd14];
\tld.global.u64 \t%rd18, [%rd15];
\tmul.lo.s64 \t%rd19, %rd10, SIZE;
\tadd.s64 \t%rd19, %rd19, %rd7;
\t{
\t.param .b64 param0;
\t.param .b64 param1;
\t.param .b64 param2;
\t.param .align 8 .b8 retval0[SIZE];
\tst.param.b64 \t[param0], %rd16;
\tst.param.b64 \t[param1], %rd17;
\tst.param.b64 \t[param2], %rd18;
\tcall.uni (retval0), NAME, (param0, param1, param2);
BODY\t}
$L__BB1_9:
\tret;
}
"""


def lists_for(kinds, near):
    """The words `near` and a prefix of each list, so that the product has at most LIMIT rows."""
    lists = [LISTS[k] for k in kinds] + [[0]] * (3 - len(kinds))
    if kinds and near:
        lists[0] = list(dict.fromkeys(near + lists[0]))
    while len(lists[0]) * len(lists[1]) * len(lists[2]) > LIMIT:
        longest = max(range(3), key=lambda i: len(lists[i]))
        lists[longest] = lists[longest][:-1]
    return lists


def make(folder):
    folder.mkdir(parents=True, exist_ok=True)
    funcs, tests = [HELPERS], []

    def add(name, text, words, kinds, free, what, near=()):
        funcs.append(text)
        tests.append(dict(name=name, words=words, lists=lists_for(kinds, list(near)), free=free, what=what))

    for i, (op, shape, kinds, near) in enumerate(forms()):
        name = f"form{i}"
        text, words, inputs, free, what = register_test(name, op, shape, kinds)
        add(name, text, words, inputs, free, what, near)
    for name, body, words, kinds, local, what in hand_tests():
        name = "hand_" + name
        add(name, function(name, body.replace("NAME", name), words, local), words, kinds, "", what)
    table = f".global .align 8 .b64 TEST_TABLE[8] = {{{', '.join(map(str, TABLE))}}};\n"
    kernels = "".join(
        KERNEL.replace("NAME", t["name"]).replace("SIZE", str(8 * t["words"])).replace("BODY", "".join(
            f"\tld.param.b64 \t%rd{20 + i}, [retval0+{8 * i}];\n\tst.global.b64 \t[%rd19+{8 * i}], %rd{20 + i};\n"
            for i in range(t["words"]))) for t in tests)  # fmt: skip
    head = ".version 6.3\n.target sm_75\n.address_size 64\n\n"
    (folder / "forms.ptx").write_text(head + table + "".join(funcs) + kernels)
    (folder / "forms.json").write_text(json.dumps(tests, indent=0))
    # for Lean: the functions as numbers, and the tests
    lines = []
    for text in "".join(funcs).split("}\n.")[0:]:
        text = text if text.startswith(".") else "." + text
        text = text if text.endswith("}\n") else text + "}\n"
        uses = "TEST_TABLE" if "TEST_TABLE" in text else "-"
        lines.append(f"func {uses} {len(text)} {int.from_bytes(text.encode(), 'little')}")
    data = b"".join(x.to_bytes(8, "little") for x in TABLE)
    lines.append(f"table TEST_TABLE 64 {int.from_bytes(data, 'little')}")
    lines += [" ".join(["test", t["name"], str(t["words"]), *(",".join(map(str, x)) for x in t["lists"])]) for t in tests]
    (folder / "forms.list").write_text("\n".join(lines) + "\n")
    rows = sum(len(t["lists"][0]) * len(t["lists"][1]) * len(t["lists"][2]) for t in tests)
    print(f"{len(tests)} tests, {len(set(t['what'].split()[0] for t in tests))} instructions, {rows} rows")


def is_nan(w, free):
    return w % 2**63 > 0x7FF0000000000000 if free == "d" else w % 2**31 > 0x7F800000


def run(folder):
    import platform

    from ptx64_device import Device, fetch_tools, say, sha, tool

    fetch_tools()
    tests = json.loads((folder / "forms.json").read_text())
    want = lzma.decompress((folder / "expected.bin.xz").read_bytes())
    gpu = Device()
    info, _, _ = tool("nvidia-smi", "--query-gpu=name,compute_cap,driver_version", "--format=csv,noheader")
    ptxas, _, _ = tool("ptxas", "--version")
    say(device=gpu.name, arch=gpu.arch, driver=info.strip(), ptxas=ptxas.strip().splitlines()[-1],
        python=platform.python_version(), ptx=sha((folder / "forms.ptx").read_bytes()), expected=sha(want))  # fmt: skip
    cubin = folder / f"forms.{gpu.arch}.cubin"
    _, err, seconds = tool("ptxas", f"-arch={gpu.arch}", str(folder / "forms.ptx"), "-o", str(cubin))
    say(seconds=seconds, warnings=err.strip()[-500:], cubin=sha(cubin.read_bytes()))
    module, at, bad, rows = gpu.load(cubin), 0, 0, 0
    from ctypes import c_uint64

    for t in tests:
        count = len(t["lists"][0]) * len(t["lists"][1]) * len(t["lists"][2])
        size = 8 * count * t["words"]
        args = []
        for x in t["lists"]:
            place = gpu.memory(8 * len(x))
            gpu.put(place, struct.pack(f"<{len(x)}Q", *x))
            args += [place, c_uint64(len(x))]
        out = gpu.memory(size)
        gpu.clear(out, size)
        gpu.launch(module, t["name"] + "_run", count, *args, out)
        got = struct.unpack(f"<{size // 8}Q", gpu.get(out, size))
        exp = struct.unpack(f"<{size // 8}Q", want[at : at + size])
        for place in (args[0], args[2], args[4], out):
            gpu.free(place)
        at += size
        rows += count
        wrong = [i for i in range(size // 8) if got[i] != exp[i]
                 and not (t["free"] and is_nan(got[i], t["free"]) and is_nan(exp[i], t["free"]))]  # fmt: skip
        if wrong:
            bad += 1
            show = []
            for i in wrong[:4]:
                row, a = i // t["words"], t["lists"]
                x = (a[0][row % len(a[0])], a[1][row // len(a[0]) % len(a[1])], a[2][row // len(a[0]) // len(a[1])])
                show.append({"in": [f"{v:x}" for v in x], "word": i % t["words"], "gpu": f"{got[i]:x}", "lean": f"{exp[i]:x}"})
            say(test=t["name"], what=t["what"], wrong=len(wrong), of=size // 8, first=show)
    if at != len(want):
        raise SystemExit(f"expected.bin has {len(want)} bytes, the tests {at}")
    say(tests=len(tests), rows=rows, wrong_tests=bad, done=True)


def plant(folder):
    """Flip a bit of the last word of every 40th test."""
    tests = json.loads((folder / "forms.json").read_text())
    want = bytearray(lzma.decompress((folder / "expected.bin.xz").read_bytes()))
    at = planted = 0
    for i, t in enumerate(tests):
        at += 8 * t["words"] * len(t["lists"][0]) * len(t["lists"][1]) * len(t["lists"][2])
        if i % 40 == 0:
            want[at - 8] ^= 1
            planted += 1
    out = folder.with_name(folder.name + "-planted")
    out.mkdir(exist_ok=True)
    for name in ("forms.ptx", "forms.json"):
        (out / name).write_bytes((folder / name).read_bytes())
    (out / "expected.bin.xz").write_bytes(lzma.compress(bytes(want)))
    print(f"{planted} wrong tests in {out}")


def main():
    command, folder = sys.argv[1], Path(sys.argv[2])
    if command == "make":
        make(folder)
    elif command == "pack":
        data = (folder / "expected.bin").read_bytes()
        (folder / "expected.bin.xz").write_bytes(lzma.compress(data))
        print(f"{len(data)} bytes, {(folder / 'expected.bin.xz').stat().st_size} compressed")
    elif command == "plant":
        plant(folder)
    else:
        run(folder)


if __name__ == "__main__":
    main()
