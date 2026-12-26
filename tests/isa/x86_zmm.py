"""Compares instruction forms of AsIf/X86/ISA with a CPU that has AVX-512.

The forms are those that the tiles of kernels/x86_64/q4_columns.h need, with all that x86_isa.S
does not have. `record BINARY` chooses the inputs, runs x86_zmm.c and writes the records. Without an argument
the records are compared with the model, and `execute BINARY` first runs the same inputs on this CPU,
which has to give the same records.
"""

import hashlib
import platform
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).parent
RECORDS = HERE / "zen5-zmm.vectors"
REFUSED = HERE / "zen5-zmm.refused"
SHA = {
    RECORDS.name: "7e01c09059f20c101fc24d6aee6830be1aeb5e3de1b61dd1522b1b3c547dbe06",
    REFUSED.name: "d7d40b6d69f5838f8f55f0e912ac3f5a400a0df39cfce6c209ed9e7c7dfb2884",
}

DATA, PAGE, CODE = 0x20000000, 4096, 0x10000000
PLACE = DATA + PAGE - 256
FLAGS, ZMM, MEM = 16, 17, 273
GPR = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"]
GPR += [f"r{i}" for i in range(8, 16)]
LOW = {
    **{"e" + r[1:]: i for i, r in enumerate(GPR[:8])},
    **{r + "d": i + 8 for i, r in enumerate(GPR[8:])},
}
EDGES = [0, 1, 2, 7, 8, 0xF, 0x10, 0x1FFFFFFF, 0x20000000, 0x3FFFFFFF, 0x40000000]
EDGES += [0x7FFFFFFF, 0x80000000, 0x80000001, 0xE0000000, 0xFFFFFFF0, 0xFFFFFFFF]
EDGES64 = [
    0,
    1,
    2,
    0xF,
    0x10,
    0x100,
    2**31,
    2**32,
    2**63 - 1,
    2**63,
    2**63 + 1,
    2**64 - 1,
]

# What the four tiles for 1 and 8 tokens have
TILES = """
addq %r8, %rax
decq %rcx
movl -0x1c(%rsi,%rax), %r8d
movl (%rax,%r10), %ebx
movl (%rax,%r10), %r11d
movl (%rax,%r11), %ebx
movl (%rsi,%r9), %r11d
negl %ebx
negl %r11d
negl %r8d
popq %rbx
pushq %rbx
shll $0x3, %ebx
shll $0x3, %r11d
shll $0x3, %r8d
vmovaps 0x100(%rdi,%r9,8), %zmm9
vmovaps (%rdi,%rax,8), %zmm4
vmovaps (%rdi,%rax,8), %zmm9
vmovdqa64 -0x100(%rdi,%rax,8), %zmm2
vmovdqa64 0x40(%rdi,%r9,8), %zmm12
vmovdqa64 -0x40(%rdi,%rax,8), %zmm5
vmovdqa64 0x80(%rdi,%r9,8), %zmm14
vmovdqa64 -0x80(%rdi,%rax,8), %zmm4
vmovdqa64 0xc0(%rdi,%r9,8), %zmm16
vmovdqa64 -0xc0(%rdi,%rax,8), %zmm3
vmovdqa64 (%rdi,%r9,8), %zmm10
vpsrld $0x4, %zmm10, %zmm11
vpsrld $0x4, %zmm12, %zmm13
vpsrld $0x4, %zmm14, %zmm15
vpsrld $0x4, %zmm16, %zmm17
vpsrld $0x4, %zmm2, %zmm10
vpsrld $0x4, %zmm2, %zmm11
vpsrld $0x4, %zmm3, %zmm6
vpsrld $0x4, %zmm4, %zmm7
vpsrld $0x4, %zmm5, %zmm8
vpxord %xmm19, %xmm19, %xmm19
vpxor %xmm10, %xmm10, %xmm10
vpxor %xmm11, %xmm11, %xmm11
vpxor %xmm3, %xmm3, %xmm3
vpxor %xmm4, %xmm4, %xmm4
vxorps %xmm0, %xmm0, %xmm0
vxorps %xmm19, %xmm19, %xmm19
vxorps %xmm1, %xmm1, %xmm1
vxorps %xmm2, %xmm2, %xmm2
vxorps %xmm3, %xmm3, %xmm3
vxorps %xmm4, %xmm4, %xmm4
vxorps %xmm5, %xmm5, %xmm5
vxorps %xmm6, %xmm6, %xmm6
vxorps %xmm7, %xmm7, %xmm7
"""
# The same forms with other registers, counts and ways to write an address
MORE = """
addq %rax, %rcx
addq %r13, %r14
addq %rdi, %r9
addq %rdx, %rdx
decq %rax
decq %r15
movl (%rdx), %ecx
movl 0x7(%rbx), %eax
movl 0x1234(%rbp,%rsi,4), %edi
movl (%r12), %r12d
movl -0x4(%r13,%r14,2), %eax
negl %eax
negl %r15d
popq %rax
popq %rbp
popq %r12
pushq %rax
pushq %r9
.byte 0xc1, 0xe1, 1 # shll $0x1, %ecx
.byte 0x41, 0xc1, 0xe1, 1 # shll $0x1, %r9d
shll $0x1f, %edx
shll $0x10, %r14d
vmovaps (%rax), %zmm31
vmovaps 0x1fc0(%r8), %zmm17
vmovaps 0x1fff(%r8), %zmm18
vmovdqa32 0x40(%rcx,%rdx,2), %zmm7
vmovdqa32 -0x40(%r13), %zmm24
vpsrld $0x0, %zmm1, %zmm2
vpsrld $0x1, %zmm9, %zmm25
vpsrld $0x1f, %zmm30, %zmm0
vpsrld $0x20, %zmm3, %zmm4
vpsrld $0x24, %zmm3, %zmm4
vpsrld $0xff, %zmm20, %zmm21
vpxor %xmm1, %xmm2, %xmm3
vpxor %xmm9, %xmm10, %xmm11
vpxor %xmm12, %xmm4, %xmm5
vpxord %xmm17, %xmm26, %xmm8
vpxord %xmm3, %xmm12, %xmm30
vxorps %xmm1, %xmm2, %xmm3
vxorps %xmm15, %xmm8, %xmm9
vxorps %xmm20, %xmm5, %xmm29
"""
# Forms of the tiles that the model had before, most of them without a record until now
BEFORE = """
addq $0x4, %rsi
addq $0x28, %rax
addq $0x28, %r9
leaq (%rax,%rax,4), %rax
leaq (%r8,%r8,2), %rax
leaq (%r11,%rax), %r10
leaq (%rsi,%r9), %r10
leaq (,%rcx,8), %rax
leaq -0x8(%rdx), %rbx
movl $0x20, %eax
movl $0x80000000, %ecx
movq %r8, %rcx
movq %rdx, %r12
shlq $0x4, %rcx
.byte 0x49, 0xc1, 0xe2, 1 # shlq $0x1, %r10
shlq $0x3f, %rdx
testq %rcx, %rcx
testq %rax, %r9
xorl %r9d, %r9d
xorl %eax, %ecx
vaddps %zmm2, %zmm0, %zmm0
vaddps %zmm18, %zmm7, %zmm7
vcvtdq2ps %zmm2, %zmm2
vcvtdq2ps %zmm18, %zmm18
vfmadd231ps %zmm4, %zmm2, %zmm0
vfmadd231ps %zmm20, %zmm18, %zmm7
vmovups %zmm0, (%rdx)
vmovups %zmm2, (%rdx,%r8,4)
vmovups %zmm1, (%rdx,%rax)
vmovups %zmm30, 0x40(%r9)
vmulps %zmm2, %zmm3, %zmm2
vmulps -0x20(%rsi,%rax){1to16}, %zmm9, %zmm4
vmulps -0x4(%rax,%r11){1to16}, %zmm9, %zmm20
vpaddd %zmm3, %zmm10, %zmm2
vpaddd %zmm18, %zmm19, %zmm18
vpandq %zmm1, %zmm5, %zmm5
vpandq %zmm8, %zmm17, %zmm17
vpbroadcastd %r8d, %zmm10
vpbroadcastd %ebx, %zmm18
vpdpbusd %zmm1, %zmm2, %zmm3
vpdpbusd (%rsi,%rax){1to16}, %zmm2, %zmm4
vpdpbusd -0x18(%rsi,%rax){1to16}, %zmm2, %zmm10
vpdpbusd 0x20(%rax,%r10){1to16}, %zmm17, %zmm19
vpdpbusd 0x4(%rsi,%r9){1to16}, %zmm10, %zmm18
vzeroupper
"""
# Neighbours that the decoder must refuse: other lengths, masks, broadcasts, counts and operands
OTHERS = """
vmovaps (%rax), %zmm1 {%k1}
vmovaps (%rax), %zmm1 {%k1} {z}
vmovaps (%rax), %ymm1
vmovaps (%rax), %xmm17
vmovapd (%rax), %zmm1
vmovdqa64 (%rax), %zmm1 {%k2}
vmovdqa64 (%rax), %ymm18
vmovaps 0x40(%rip), %zmm1
vpsrld $0x4, %zmm1, %zmm2 {%k1}
vpsrld $0x4, %ymm1, %ymm2
vpsrld $0x4, (%rax), %zmm2
vpslld $0x4, %zmm1, %zmm2
vpsrad $0x4, %zmm1, %zmm2
vprord $0x4, %zmm1, %zmm2
vpsrlq $0x4, %zmm1, %zmm2
vpxord %xmm1, %xmm2, %xmm19 {%k1}
vpxorq %xmm1, %xmm2, %xmm19
vpxord %ymm1, %ymm2, %ymm19
vpxord (%rax){1to4}, %xmm2, %xmm19
vpxor %ymm1, %ymm2, %ymm3
vpxor (%rax), %xmm2, %xmm3
vxorps %ymm1, %ymm2, %ymm3
vxorps (%rax), %xmm2, %xmm3
vxorpd %xmm1, %xmm2, %xmm3
vandps %xmm1, %xmm2, %xmm3
vbroadcasti32x4 0x40(%rip), %zmm1 {%k1}
vbroadcasti32x4 0x40(%rip), %ymm1
vbroadcasti64x2 0x40(%rip), %zmm1
vbroadcasti32x4 0x40(%rax), %zmm1
vbroadcastf32x4 0x40(%rip), %zmm1
vpbroadcastq 0x40(%rip), %zmm1
movl 0x40(%rip), %eax
movq (%rax), %rcx
movw (%rax), %cx
movl %fs:(%rax), %ecx
movl (%eax), %ecx
negq %rax
negl (%rax)
notl %eax
decl %eax
decq (%rax)
addl %eax, %ecx
addq %rax, (%rcx)
shrl $0x3, %eax
sarl $0x3, %eax
roll $0x3, %eax
shlq $0x3, (%rax)
shll $0x3, (%rax)
pushq (%rax)
pushq %rsp
popq %rsp
pushw %ax
"""
# SHL by 0, by 32, and by 0 with REX, which leave the flags alone
RAW = ["c1e000", "c1e020", "41c1e000"]
RIP = [(k, DATA + PAGE + at) for k, at in ((1, 0), (8, -16), (17, 32), (30, -3))]
RIP += [(1, DATA + 2 * PAGE - 16), (1, DATA + 2 * PAGE - 15), (1, DATA - 16)]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def assemble(texts):
    """The bytes of each instruction, from Clang."""
    body = "".join(f'.section .t{i},"ax"\n{t}\n' for i, t in enumerate(texts))
    with tempfile.TemporaryDirectory() as d:
        src, obj = Path(d, "a.s"), Path(d, "a.o")
        src.write_text(body)
        target = ["--target=x86_64-linux-gnu", "-w", "-c", src, "-o", obj]
        subprocess.run(["clang", *target], check=True)
        dump = subprocess.check_output(["llvm-objdump", "-s", obj], text=True)
    code = {}
    for part in dump.split("Contents of section ")[1:]:
        name, _, rows = part.partition(":\n")
        if not re.fullmatch(r"\.t\d+", name):
            continue
        code[int(name[2:])] = "".join(
            "".join(row.split("  ")[0].split()[1:]) for row in rows.splitlines() if row
        )
    require(sorted(code) == list(range(len(texts))), "one section for each instruction")
    return [code[i] for i in range(len(texts))]


def address(text):
    """The parts of the address: displacement, base, index, scale, and size of the access."""
    if text.startswith("push"):
        return -8, 4, None, 1, 8
    if text.startswith("pop"):
        return 0, 4, None, 1, 8
    if text.startswith("lea"):
        return None
    found = re.search(r"(-?0x[0-9a-f]+)?\(%(\w+)(?:,%(\w+)(?:,(\d))?)?\)", text)
    if found is None or found[2] == "rip":
        return None
    disp, base, index, scale = found.groups()
    size = 4 if text.startswith("mov") or "{1to16}" in text else 64
    index = GPR.index(index) if index else None
    return int(disp or "0", 16), GPR.index(base), index, int(scale or 1), size


def targets(size):
    """Addresses inside of the known memory, and some that fault."""
    if size == 64:
        good = [PLACE + 64 * k for k in range(8)]
        bad = [PLACE + d for d in (1, 4, 8, 16, 32, 48, 63, 96, 224, 288)]
        return good + bad + [DATA - 64, DATA + 2 * PAGE, DATA + 2 * PAGE - 32, 64]
    good = [
        PLACE + k for k in (0, 4, 8, 13, 100, 247, 248, 249, 252, 253, 256, 300, 504)
    ]
    return good + [
        DATA - size,
        DATA - 1,
        DATA + 2 * PAGE - size + 1,
        DATA + 2 * PAGE,
        8,
    ]


def inputs(text, rng):
    """The changes to the state of a seed, one dictionary for each record."""
    mem = address(text)
    if mem:
        disp, base, index, scale, size = mem
        for goal in targets(size) * (2 if size < 64 else 1):
            change, at = {}, goal - disp
            if index is not None:
                change[index] = rng.choice([0, 1, 32, 72, 0x28 * rng.randrange(9)])
                at -= scale * change[index]
            change[base] = at % 2**64
            yield change
        return
    low = [LOW[r] for r in re.findall(r"%(\w+)", text) if r in LOW]
    wide = [GPR.index(r) for r in re.findall(r"%(\w+)", text) if r in GPR]
    for value in EDGES if low else ():
        yield {low[0]: value | rng.getrandbits(32) << 32, FLAGS: rng.randrange(32)}
    for value in EDGES64 if wide else ():
        for other in EDGES64 if len(set(wide)) == 2 else [value]:
            yield {wide[0]: other, wide[-1]: value, FLAGS: rng.randrange(32)}
    for _ in range(12):
        yield {}
    if text.startswith(("vadd", "vfmadd", "vmul", "vcvt")):
        for _ in range(12):
            yield floats(text, rng)


def floats(text, rng):
    """Numbers of similar size in all lanes, where rounding matters."""
    change = {}
    for z in {int(k) for k in re.findall(r"%zmm(\d+)", text)}:
        for q in range(8):
            halves = [
                rng.randrange(0x3F000000, 0x40800000) | rng.getrandbits(1) << 31
                for _ in range(2)
            ]
            change[ZMM + 8 * z + q] = halves[0] | halves[1] << 32
    return change


def questions():
    texts: list[str] = [t for t in (TILES + MORE + BEFORE).splitlines() if t]
    require(len(set(texts)) == len(texts), "an instruction twice")
    texts += [f"vbroadcasti32x4 {at - CODE - 10}(%rip), %zmm{k}" for k, at in RIP]
    lines = []
    for text, code in zip(texts, assemble(texts), strict=True):
        rng = random.Random(text)
        lines.append(f"# {text}")
        for change in inputs(text, rng):
            given = ",".join(f"{k}={v:x}" for k, v in sorted(change.items())) or "-"
            lines.append(f"{code} {rng.getrandbits(64):x} {given}")
    return lines


def run(binary, lines):
    """The records, with the comments in their places."""
    ask = "".join(line + "\n" for line in lines if not line.startswith("#"))
    done = subprocess.run(
        [binary.resolve()], input=ask, capture_output=True, text=True, check=True
    )
    answers = iter(done.stdout.splitlines())
    out = [line if line.startswith("#") else next(answers) for line in lines]
    require(next(answers, None) is None, "too many answers")
    for line, answer in zip(lines, out, strict=True):
        require(answer.startswith(line), f"another question: {answer}")
    return out


def record(binary):
    cpu = re.search(r"model name\s*: (.+)", Path("/proc/cpuinfo").read_text())
    if cpu is None:
        raise ValueError("missing model name in /proc/cpuinfo")
    out = run(binary, questions())
    RECORDS.write_text(
        f"## {cpu[1]}, Linux {platform.release()}\n" + "\n".join(out) + "\n"
    )
    texts = [t for t in OTHERS.splitlines() if t]
    refused = zip(texts, assemble(texts), strict=True)
    REFUSED.write_text(
        "".join(f"# {t}\n{c}\n" for t, c in refused)
        + "\n".join(["# shl by 0", *RAW])
        + "\n"
    )
    for path in (RECORDS, REFUSED):
        print(path.name, hashlib.sha256(path.read_bytes()).hexdigest())


def main():
    mode = sys.argv[1] if len(sys.argv) == 3 else None
    require(len(sys.argv) in (1, 3) and mode in (None, "record", "execute"), __doc__)
    if mode == "record":
        record(Path(sys.argv[2]))
        return
    for path in (RECORDS, REFUSED):
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(digest == SHA[path.name], f"{path.name} has changed")
    if mode == "execute":
        head, *old = RECORDS.read_text().splitlines()
        lines = [t if t.startswith("#") else " ".join(t.split(" ")[:3]) for t in old]
        require(
            run(Path(sys.argv[2]), lines) == old, f"other results than on {head[3:]}"
        )
        print("this CPU gives the same records")
    lean = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--run"]
    subprocess.run([*lean, HERE / "X86Zmm.lean", RECORDS, REFUSED], check=True)


if __name__ == "__main__":
    main()
