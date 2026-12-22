"""Show that the pinned LLVM still changes defined bits in `freeze bfloat`.

This is a known upstream defect, so the check passes while LLVM has it, and fails
when any count changes. After an LLVM update, a failure can mean that the
defect is fixed: then review the rule in llvm/Lowering.h and
docs/upstream/llvm-bf16-freeze.md.
"""

import subprocess
from pathlib import Path

HERE = Path(__file__).parent
SOURCE = HERE / "bf16_freeze.ll"
BROKEN = ("copy", "cmp", "bits")
PLAIN = tuple(f"{name}_plain" for name in BROKEN)
FLUSH = {"copy": (254, 126, 0), "cmp": (127, 0, 0), "bits": (254, 126, 0)}
QUIET = {"copy": (0, 126, 0), "cmp": (0, 0, 0), "bits": (0, 126, 0)}
# Code generation options, the round trip they give, the counts, and the CPU
# flag that the program needs.
CASES = (
    ("-mattr=+avx512bf16,+avx512vl", "vcvtneps2bf16", FLUSH, "avx512_bf16"),
    ("-mattr=+avxneconvert", "vcvtneps2bf16", FLUSH, "avx_ne_convert"),
    ("-mcpu=x86-64", "__truncsfbf2", QUIET, "sse2"),
)
# A plain copy compiles on these targets and a frozen one does not.
UNSUPPORTED = ("powerpc64le", "s390x", "mips64", "sparcv9", "wasm32")


def sh(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs)


def bodies(assembly):
    """The text of each function, found by its label."""
    found, name = {}, None
    for line in assembly.splitlines():
        label = line.split(":")[0]
        if label in BROKEN + PLAIN:
            name = label
            found[name] = ""
        elif line.startswith(".Lfunc_end"):
            name = None
        elif name:
            found[name] += line + "\n"
    if set(found) != set(BROKEN + PLAIN):
        raise SystemExit(f"functions missing: {sorted(found)}")
    return found


def expect(counts):
    rows = [
        f"{name} subnormal={s} signaling={q} other={o}"
        for name, (s, q, o) in counts.items()
    ]
    rows += [f"{name} subnormal=0 signaling=0 other=0" for name in PLAIN]
    return "\n".join(rows) + "\n"


def main():
    sh("opt", "-passes=verify", "-disable-output", str(SOURCE))
    cpu = Path("/proc/cpuinfo")
    flags = cpu.read_text().split("\n\n")[0].split() if cpu.exists() else []
    for option, trip, counts, needs in CASES:
        for level in ("-O0", "-O2"):
            text = bodies(sh("llc", level, option, str(SOURCE), "-o", "-").stdout)
            for name, body in text.items():
                if (trip in body) != (name in BROKEN):
                    raise SystemExit(f"{option} {level} {name} changed:\n{body}")
            if needs not in flags:
                print(f"{option} {level}: assembly only, this CPU lacks {needs}")
                continue
            out = Path("build/bf16-freeze")
            sh("llc", level, option, "-filetype=obj", "-relocation-model=pic",
               str(SOURCE), "-o", f"{out}.o")  # fmt: skip
            sh("clang", "-O2", "-Wall", "-Wextra", "-Werror",
               str(HERE / "bf16_freeze.c"), f"{out}.o", "-o", str(out))  # fmt: skip
            rows = sh(str(out.resolve())).stdout
            if rows != expect(counts):
                raise SystemExit(
                    f"{option} {level}: expected\n{expect(counts)}got\n{rows}"
                )
            print(f"{option} {level}: {rows.splitlines()[0]}")
    frozen = SOURCE.read_text().split("\n\n")[1]
    for target in UNSUPPORTED:
        for frozen_copy in (False, True):
            text = frozen
            if not frozen_copy:
                text = text.replace("  %y = freeze bfloat %x\n", "").replace("%y", "%x")
            done = subprocess.run(
                ["llc", "-O2", f"-mtriple={target}", "-o", "/dev/null"],
                input=text, capture_output=True, text=True, check=False,
            )  # fmt: skip
            failed = "Cannot select" in done.stderr and "fp_to_bf16" in done.stderr
            if failed != frozen_copy or bool(done.returncode) != frozen_copy:
                raise SystemExit(f"{target}: {done.returncode}\n{done.stderr}")
    print(f"{len(UNSUPPORTED)} targets compile the plain copy and not the frozen one")


if __name__ == "__main__":
    main()
