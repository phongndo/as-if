"""Generate fixed-pitch BF16 schedules for the decoded loop checker.

System V: (A in RDI, B in RSI, k in RDX) -> ZMM0. k must equal the
pitch in the symbol name. Return column-major results in the low lanes.
"""

from pathlib import Path

SHAPES = ((4, 2), (4, 3), (6, 2), (8, 1), (12, 1))
LENGTHS = (64, 576, 1536)


def functions():
    for rows, cols in SHAPES:
        for k in LENGTHS:
            yield f"as_if_bf16_{rows}x{cols}_{k}", rows, cols, k


def acc(i, parity):
    if i < 8:
        return i + 8 * parity
    return 18 + i - 8 + 4 * parity


def half(m, n, k, p):
    # Broadcast each A row to all n columns before reusing its register.
    for j in range(n):
        yield f"vmovups {2 * k * j + 64 * p}(%rsi,%rax), %zmm{26 + j}"
    for i in range(m):
        yield f"vmovups {2 * k * i + 64 * p}(%rdi,%rax), %zmm30"
        for j in range(n):
            yield f"vdpbf16ps %zmm{26 + j}, %zmm30, %zmm{acc(j * m + i, p)}"


def level(op, i, j, lo, hi):
    yield f"{op} ${lo:#x}, %zmm{j}, %zmm{i}, %zmm16"
    yield f"{op} ${hi:#x}, %zmm{j}, %zmm{i}, %zmm17"
    yield f"vaddps {{rn-sae}}, %zmm17, %zmm16, %zmm{i}"


def finish(size):
    for i in [*range(4), *range(8, 12)]:
        yield from level("vshuff32x4", i, i + 4, 0x44, 0xEE)
    for i in range(4):
        yield from level("vshuff32x4", i, i + 8, 0x88, 0xDD)
    for i in (0, 2):
        yield from level("vshufps", i, i + 1, 0x44, 0xEE)
    yield from level("vshufps", 0, 2, 0x88, 0xDD)
    if size == 8:
        yield "vextractf32x8 $1, %zmm0, %ymm1"
        yield "vxorps %zmm2, %zmm2, %zmm2"
        yield "vaddps {rn-sae}, %zmm2, %zmm0, %zmm0"
        yield "vaddps {rn-sae}, %zmm1, %zmm0, %zmm0"
        yield "vextractf32x8 $0, %zmm0, %ymm0"
    else:
        # Eight more trees. After the third level the four blocks hold
        # results 8/9 even, 8/9 odd, 10/11 even, 10/11 odd (two terms each).
        for i in range(18, 22):
            yield from level("vshuff32x4", i, i + 4, 0x44, 0xEE)
        for i in (18, 19):
            yield from level("vshuff32x4", i, i + 2, 0x88, 0xDD)
        yield from level("vshufps", 18, 19, 0x44, 0xEE)
        yield "vshuff32x4 $0xee, %zmm18, %zmm18, %zmm19"
        yield from level("vshufps", 18, 19, 0x88, 0xDD)
        yield "vshuff32x4 $0x04, %zmm18, %zmm0, %zmm16"
        yield "vshuff32x4 $0x5e, %zmm18, %zmm0, %zmm17"
        yield "vxorps %zmm2, %zmm2, %zmm2"
        yield "vaddps {rn-sae}, %zmm2, %zmm16, %zmm0"
        yield "vaddps {rn-sae}, %zmm17, %zmm0, %zmm0"


def assembly():
    yield ".text"
    for name, m, n, k in functions():
        yield ".p2align 6"
        yield f".globl {name}"
        yield f".type {name}, @function"
        yield f"{name}:"
        yield "xorl %eax, %eax"
        for r in sorted(acc(i, p) for i in range(m * n) for p in range(2)):
            yield f"vxorps %zmm{r}, %zmm{r}, %zmm{r}"
        yield "1:"
        yield from half(m, n, k, 0)
        yield from half(m, n, k, 1)
        yield "addq $128, %rax"
        yield "subq $64, %rdx"
        yield "jnz 1b"
        yield from finish(m * n)
        yield "ret"
        yield f".size {name}, .-{name}"
        yield f".globl {name}_end"
        yield f".hidden {name}_end"
        yield f"{name}_end:"
    yield '.section .note.GNU-stack,"",@progbits'


if __name__ == "__main__":
    Path("build/fixed.S").write_text("\n".join(assembly()) + "\n")
    Path("build/fixed.inc").write_text(
        "".join(f"FIXED({s}, {m}, {n}, {k})\n" for s, m, n, k in functions())
    )
