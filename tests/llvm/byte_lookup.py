"""LLVM byte lookup validation. No AVX instruction executes without --native.

For each program, enumerate all byte values at every output position
and solve for the table by literal cross-lane index, independently of
the pass's representative reduction. Test the largest legal suffix.
"""

import argparse
import ctypes as ct
import hashlib
import operator
import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

TRIPLE = 'target triple = "x86_64-unknown-linux-gnu"'
FLAGS = "+avx512f,+avx512bw,+avx512vl,+avx512vbmi"
FEATURES = f'"target-features"="{FLAGS}"'
SHUF = {
    16: "llvm.x86.ssse3.pshuf.b.128",
    32: "llvm.x86.avx2.pshuf.b",
    64: "llvm.x86.avx512.pshuf.b.512",
}
OPS = {"and": operator.and_, "or": operator.or_, "xor": operator.xor}
PASS = "as-if-byte-lookup"
PLUGIN = Path("build/ByteLookup.so")


def require(b, message):
    if not b:
        raise ValueError(message)


def run(*cmd, src=None):
    return subprocess.run(
        cmd, input=src, stdout=subprocess.PIPE, check=True, text=True
    ).stdout


def opt(src, pipeline=PASS):
    return run(
        "opt",
        f"-load-pass-plugin={PLUGIN}",
        "-verify-each",
        f"-passes={pipeline}",
        "-S",
        "-o",
        "-",
        src=src,
    )


def perm(n):
    return f"llvm.x86.avx512.permvar.qi.{n * 8}"


def ty(n):
    return f"<{n} x i8>"


def declare(symbol, n):
    v = ty(n)
    return f"declare {v} @{symbol}({v}, {v})\n"


def literal(buf):
    if all(b == buf[0] for b in buf):
        return f"splat (i8 {buf[0]})"
    return "<" + ", ".join(f"i8 {b}" for b in buf) + ">"


def point(i, x, table, ops):
    for op, mask in ops:
        x = OPS[op](x, mask[i])
    if x >= 128:
        return 0
    return table[i // 16 * 16 + x % 16]


@dataclass(frozen=True)
class Case:
    name: str
    table: bytes
    ops: tuple[tuple[str, bytes], ...]

    @property
    def n(self):
        return len(self.table)

    def source(self):
        n = self.n
        v = ty(n)
        body = [
            f"define void @{self.name}(ptr %in, ptr %out) {FEATURES} {{",
            f"  %x0 = load {v}, ptr %in, align 1",
        ]
        for j, (op, m) in enumerate(self.ops):
            x, y = f"%x{j}", literal(m)
            if j % 2:
                x, y = y, x
            body.append(f"  %x{j + 1} = {op} {v} {x}, {y}")
        body.extend(
            [
                f"  %r = call {v} @{SHUF[n]}({v} {literal(self.table)}, {v} %x{len(self.ops)})",
                f"  store {v} %r, ptr %out, align 1",
                "  ret void",
                "}\n",
            ]
        )
        return "\n".join(body)

    def solve(self):
        for start in range(max(0, len(self.ops) - 3), len(self.ops)):
            candidate = [set() for _ in range(self.n)]
            for i in range(self.n):
                for x in range(256):
                    candidate[x % self.n].add(point(i, x, self.table, self.ops[start:]))
            if all(len(v) == 1 for v in candidate):
                return start, bytes(next(iter(v)) for v in candidate)
        return len(self.ops), None


def cases(n):
    seq = bytes(range(n))

    def add(label, table, *ops):
        return Case(
            f"lookup_{n}_{label}",
            table,
            tuple((op, bytes([m]) * n if isinstance(m, int) else m) for op, m in ops),
        )

    def repeat(t):
        return bytes(t) * (n // 16)

    t = repeat((12, 13, 14, 15, 16, 18, 20, 24, 12, 11, 10, 9, 8, 6, 4, 0))
    yield add("nibble", t, ("and", 15))
    yield add("high", t, ("and", 143))
    yield add("id", seq, ("and", 127))
    yield add("zero", t, ("or", 128))
    yield add("rare", t, ("and", bytes([15]) * (n - 1) + b"\x8f"))
    yield add("wrap", seq, ("and", 0xFF), ("xor", 128))
    yield add("unaltered", t)
    yield add("suffix", t, ("xor", seq), ("and", 0xF))
    yield add("mixed", t, ("xor", 0xB8), ("and", 15), ("or", 1))
    yield add("partial", t, ("and", 7), ("xor", 0x40), ("or", 0x02), ("and", 0x7F))
    # Each 128-bit lane uses a different codebook and a compensating XOR.
    lane = bytes(3 * (i // 16) for i in seq)
    shifted = bytes(t[i ^ lane[i]] for i in seq)
    yield add("matched", shifted, ("xor", lane), ("and", 15))
    yield add("hole", shifted, ("xor", lane[:-1] + bytes([lane[-1] ^ 4])), ("and", 15))
    # All 256 possible constant AND masks. Include tables with repeated values.
    for m in range(256):
        yield add(f"m{m}", t, ("and", m))
    for j in range(20):
        raw = hashlib.shake_128(bytes([n, j])).digest(4 * n)
        a, b, c = (raw[i * n : (i + 1) * n] for i in range(3))
        table = repeat(raw[-16:])
        if j % 2:
            b = bytes((v & 0x70) | 13 for v in b)
            a = bytes(v & 0xF0 for v in a)
            c = bytes((v & 0x70) | 2 for v in c)
        yield add(f"bits{j}", table, ("xor", a), ("and", b), ("or", c))


def extract_table(text, n):
    if text == "zeroinitializer":
        return bytes(n)
    match = re.fullmatch(r"splat \(i8 (-?\d+)\)", text)
    if match:
        return bytes([int(match[1]) % 256]) * n
    require(
        re.fullmatch(r"<i8 -?\d+(?:, i8 -?\d+)*>", text), ("table syntax", text[:80])
    )
    return bytes(int(v) % 256 for v in re.findall(r"i8 (-?\d+)", text))


def inspect(case, original, body, expected):
    start, table = expected
    n, v = case.n, ty(case.n)
    require(
        len(re.findall(" = (and|or|xor) ", body)) == start, (case.name, "masks", start)
    )
    if table is None:
        require(body == original, (case.name, "expected no change"))
        return
    require(
        SHUF[n] not in body and body.count(perm(n)) == 1, (case.name, "replacement")
    )
    freeze = re.findall(rf"  (%\w+) = freeze {v} %x(\d+)", body)
    require(len(freeze) == 1 and freeze[0][1] == str(start), (case.name, "control"))
    # Compare unchanged input, surviving prefix and the final store to
    # the canonical opt rendering before the transform. No extra lines.
    before, after = original.splitlines(), body.splitlines()
    expected_freeze = f"  {freeze[0][0]} = freeze {v} %x{start}"
    src = after[-3]
    require(
        after == [*before[: 2 + start], expected_freeze, src, *before[-2:]],
        (case.name, "nonlocal change"),
    )
    head = f"  %r = call {v} @{perm(n)}({v} "
    tail = f", {v} {freeze[0][0]})"
    require(src.startswith(head) and src.endswith(tail), (case.name, "call"))
    require(
        extract_table(src[len(head) : -len(tail)], n) == table, (case.name, "literal")
    )


def functions(text):
    pairs = re.findall(
        r"^define void @(\w+)\([^\n]*\{(.*?)^\}", text, re.MULTILINE | re.DOTALL
    )
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate function")
    return result


def generate(suite):
    return (
        TRIPLE
        + "\n"
        + "".join(declare(symbol, n) for n, symbol in SHUF.items())
        + "".join(c.source() for c in suite)
    )


def adversarial():
    count = 0
    for n, symbol in SHUF.items():
        c = next(cases(n))
        v = ty(n)
        s = generate([c])
        mask = literal(bytes([15]) * n)
        op = f"%x1 = and {v} %x0, {mask}"
        call = f"%r = call {v} @{symbol}({v} {literal(c.table)}, {v} %x1)"
        # Each of these is otherwise exactly the passing nibble idiom.
        for a, b in [
            (TRIPLE, TRIPLE.replace("x86_64", "aarch64")),
            (TRIPLE, TRIPLE.replace("x86_64", "i386")),
            (FEATURES, ""),
            (FEATURES, "optsize " + FEATURES),
            (FEATURES, "noinline optnone " + FEATURES),
            (FLAGS, FLAGS.replace(",+avx512vbmi", "")),
            (FLAGS, FLAGS + ",-avx512vbmi"),
            (FLAGS, FLAGS + ",-avx512bw"),
            (FLAGS, FLAGS + ",-avx2"),
            (FLAGS, FLAGS + ",-evex512"),
            (FLAGS, FLAGS + ",-avx"),
            (op, op + f"\n  store volatile {v} %x1, ptr %out, align 1"),
            (op, op.replace("and", "or disjoint").replace(mask, "splat (i8 -128)")),
            (op, op.replace(mask, "%x0")),
            (op, op + ', !annotation !{!"keep"}'),
            (call, call.replace(literal(c.table), "%x0")),
            (call, call.replace(f"{v} %x1", f"{v} noundef %x1")),
            (call, call.replace(f"({v} ", f"({v} noundef ")),
            (call, call + " convergent"),
            (call, call + " nobuiltin"),
            (call, call + ' [ "deopt"(i32 7) ]'),
            (call, call + ', !annotation !{!"keep"}'),
            (call, f"%held = freeze {v} %x1\n  " + call.replace("%x1", "%held")),
        ]:
            require(s.count(a) == 1, (n, a))
            src = s.replace(a, b)
            require(opt(src) == opt(src, "no-op-module"), (n, b))
            count += 1
        for invalid in ("undef", "poison"):
            for a, b in [
                (mask, "<" + ", ".join(["i8 15"] * (n - 1) + [f"i8 {invalid}"]) + ">"),
                ("i8 12,", f"i8 {invalid},"),
            ]:
                src = s.replace(a, b, 1)
                require(src != s and opt(src) == opt(src, "no-op-module"), (n, a, b))
                count += 1
            # Free input bytes are different from constants used to specialize a table.
            src = s.replace(op, op.replace("%x0", invalid))
            out = opt(src)
            require(
                f"freeze {v} {invalid}" in out and "@" + perm(n) + "(" in out,
                (n, invalid),
            )
            count += 1
        # Leading freeze must survive. Preserve observable input uses.
        for extra in (f"freeze {v} %x0", f"or disjoint {v} %x0, {mask}"):
            src = s.replace(op, f"%held = {extra}\n  " + op.replace("%x0", "%held"))
            out = opt(src)
            require(
                extra in out and f"freeze {v} %held" in out and f"@{perm(n)}(" in out,
                (n, extra),
            )
            count += 1
        for flags in (FLAGS.replace(",+avx512vl", ""), FLAGS + ",-avx512vl"):
            src = s.replace(FLAGS, flags)
            require((f"@{perm(n)}(" in opt(src)) == (n == 64), (flags, n))
            count += 1
        # Two or more users of the lookup result are safe. Test an existing
        # declaration for the destination and a name clash with a global.
        src = s.replace("  ret void", f"  store volatile {v} %r, ptr %out\n  ret void")
        require(f"@{perm(n)}(" in opt(src + declare(perm(n), n)), (n, "two users"))
        count += 1
        src = s + f"@{perm(n)} = external global i8\n"
        require(opt(src) == opt(src, "no-op-module"), (n, "name clash"))
        count += 1
    return count


def corruption(c, original, body, answer):
    for a, b in [
        ("i8 12,", "i8 13,"),
        ("freeze", "bitcast"),
        (" %r, ptr %out", " %x0, ptr %out"),
        ("ptr %in,", "ptr %out,"),
        (f"@{perm(c.n)}(", f"@{SHUF[c.n]}("),
        (f"freeze {ty(c.n)} %x0", f"freeze {ty(c.n)} %x1"),
    ]:
        require(a in body, "missing fault site")
        try:
            inspect(c, original, body.replace(a, b, 1), answer)
        except ValueError:
            continue
        raise ValueError(("accepted corruption", a))


def oracle(suite, source):
    out = opt(source)
    require(opt(out) == out, "non-idempotent")
    f = functions(out)
    original = functions(opt(source, "no-op-module"))
    require(original.keys() == f.keys(), "lost a function")
    require(
        len(suite) == len(f) and set(f) == {c.name for c in suite}, "function coverage"
    )
    h = hashlib.sha256()
    hits = 0
    for c in suite:
        ans = c.solve()
        hits += ans[1] is not None
        h.update(c.name.encode() + bytes([ans[0]]) + (ans[1] or b""))
        inspect(c, original[c.name], f[c.name], ans)
        if c.name.endswith("_nibble"):
            corruption(c, original[c.name], f[c.name], ans)
    require(
        (len(f), hits, h.hexdigest())
        == (
            864,
            434,
            "17d39c77a241aeb4634c2c01f34c392c0c8a8fb6ef08a4d0951fb3b8bf7878e5",
        ),
        "oracle coverage",
    )
    return out


def make_objects(root, source, out):
    paths = []
    for tag, ir in (("original", source), ("mapped", out)):
        path = root / f"{tag}.o"
        run(
            "llc",
            "-verify-machineinstrs",
            "-O2",
            "-relocation-model=pic",
            "-filetype=obj",
            "-o",
            path,
            src=ir,
        )
        assembly = run("objdump", "-d", "-Mintel", "--no-show-raw-insn", path)
        for n, width in zip(SHUF, ("xmm", "ymm", "zmm"), strict=True):
            block = assembly.split(f"<lookup_{n}_nibble>:", 1)[1].split("\n\n", 1)[0]
            want = "vpshufb" if tag == "original" else "vpermb"
            require(re.search(rf"\b{want}\s+{width}", block), ("decoded", n, want))
        paths.append(path)
    return paths


def native(root, paths, suite):
    flags = [
        line.split(":", 1)[1].split()
        for line in Path("/proc/cpuinfo").read_text().splitlines()
        if line.startswith("flags")
    ]
    needed = {"avx512f", "avx512bw", "avx512vl", "avx512vbmi"}
    require(
        flags and all(needed <= set(row) for row in flags),
        "native requires AVX-512 VBMI and VL on every CPU",
    )
    libs = []
    for path in paths:
        so = root / f"{path.stem}.so"
        run("clang", "-shared", "-Wl,-z,defs", path, "-o", so)
        libs.append(ct.CDLL(str(so.resolve())))
    count = 0
    for c in suite:
        calls = [getattr(lib, c.name) for lib in libs]
        for fn in calls:
            fn.argtypes = (ct.c_void_p, ct.c_void_p)
            fn.restype = None
        n = c.n
        dst = (ct.c_ubyte * (n + 2))()
        for first in range(256):
            # A bijection at every position. Avoid all lanes being identical.
            src = bytes((first + 37 * i) % 256 for i in range(n))
            expected = bytes(point(i, x, c.table, c.ops) for i, x in enumerate(src))
            for fn in calls:
                dst[:] = b"\xa5" + bytes(x ^ 255 for x in expected) + b"\x5a"
                fn(src, ct.byref(dst, 1))
                require(bytes(dst) == b"\xa5" + expected + b"\x5a", (c.name, first, fn))
            count += n
    require(count == 8257536, ("byte count", count))
    print("ByteLookup native", count, "bytes per variant")


def clang_probe(root):
    # opt reparses the intrinsic declaration and can lose mustprogress.
    # Check the actual compiler pipeline on a C workload as well.
    for mode in ("X86", "LIFT"):
        for stage in ("base", "plugin", "no-vbmi", "o2"):
            path = root / f"{mode}-{stage}.o"
            args = [
                "clang",
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O2" if stage == "o2" else "-O3",
                "-fno-fast-math",
                "-ffp-contract=off",
                "-fno-lto",
                "-march=znver5",
                "-Ikernels",
                "-fPIC",
                f"-D{mode}",
                "-DARM=sample",
            ]
            if stage != "base":
                args.append(f"-fpass-plugin={PLUGIN}")
            if stage == "no-vbmi":
                args.append("-mno-avx512vbmi")
            run(*args, "-c", "benchmarks/nv_q8.c", "-o", path)
            asm = run("objdump", "-d", "-Mintel", "--no-show-raw-insn", path)
            lookup = len(re.findall(r"\bvpermb\b", asm))
            shuf = len(re.findall(r"\bvpshufb\b", asm))
            mask = len(re.findall(r"\bvpand[qd]\b", asm))
            dots = len(re.findall(r"\bvpdpbusd\b", asm))
            if stage == "plugin":
                require(
                    (lookup, shuf, mask, dots) == (16, 0, 0, 16),
                    (mode, stage, lookup, shuf, mask, dots),
                )
            elif stage == "o2":
                require(not lookup and shuf and mask and dots, (mode, stage))
            else:
                require(
                    (lookup, shuf, mask, dots) == (0, 16, 16, 16),
                    (mode, stage, lookup, shuf, mask, dots),
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    suite = [c for n in SHUF for c in cases(n)]
    src = generate(suite)
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        root = Path(tmp)
        if args.native:
            native(root, make_objects(root, src, opt(src)), suite)
        else:
            out = oracle(suite, src)
            require(adversarial() == 105, "guard coverage")
            make_objects(root, src, out)
            clang_probe(root)
            print(
                "ByteLookup 434 of 864 programs, 105 guards, three widths, Clang disassembly"
            )


if __name__ == "__main__":
    main()
