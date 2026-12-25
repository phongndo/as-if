"""Refuse a module that is not compiled and linked like the random kernels in PyTorch's wheel.

plain.py LIBTORCH_CPU FILE...   looks at the finished code, whatever the options were.

The compiler of Nix adds options that a release has not: frame pointers, checks of the stack and
of memory calls, registers cleared before a return, and another way to variables of a thread. And a newer glibc has
newer versions of libm's functions, with less work around the same results. The kernels also must not
start threads: then a child of fork() can wait for ever.
"""

import re
import subprocess
import sys

STACK = re.compile(r"%fs:0x28|__stack_chk_fail")
FRAME = re.compile(r"push %rbp\n(?:.*\n){0,12}?mov %rsp,%rbp$", re.MULTILINE)
# A function with vectors or aligned arrays on its stack needs a frame pointer, whatever the options are.
REALIGNED = re.compile(r"and \$0xf+[0-9a-f]0,%rsp")
# Not eax, which holds the answer 0 of many functions
CLEARED = re.compile(r"^xor %(?!eax)(\w+),%\1\n(?:xor %\w+,%\w+\n)*ret", re.MULTILINE)
# The two copies of DistributionKernels.cpp in the wheel, for SSE2 and for AVX2, lie between these.
KERNELS = re.compile(r"templates3cpu12_GLOBAL__N_1|12_GLOBAL__N_1\d+(?:uniform|normal|random|random_from_to|bernoulli_scalar)_kernelE")  # fmt: skip


def run(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True).stdout


def traces(text):
    """Counts of functions and of what the options leave in them, from objdump's output."""
    n = dict.fromkeys(("functions", "realigned stacks", "other frame pointers", "checks of the stack", "cleared registers", "fortified calls"), 0)  # fmt: skip
    for body in re.split(r"(?:^|\n)[0-9a-f]+ <", text)[1:]:
        name, _, code = body.partition(">:\n")
        if "ret" not in code or name.startswith("__do_global_dtors_aux"):
            continue
        code = re.sub(r"^ *[0-9a-f]+:\t", "", code, flags=re.MULTILINE)
        code = re.sub(r"[ \t]+", " ", code)
        n["functions"] += 1
        frame = bool(FRAME.search(code))
        aligned = bool(REALIGNED.search(code))
        n["realigned stacks"] += frame and aligned
        n["other frame pointers"] += frame and not aligned
        n["checks of the stack"] += bool(STACK.search(code))
        n["cleared registers"] += len(CLEARED.findall(code))
        n["fortified calls"] += len(re.findall(r"<__\w+_chk@", code))
    return n


def spans(listing):
    """The addresses from the first to the last kernel of each copy, from `nm -S`. The compiler puts
    paths that never return somewhere else, and those are left out."""
    found = []
    for line in listing.splitlines():
        start, *size, _, name = line.split()
        if size and KERNELS.search(name) and not name.endswith(".cold"):
            found.append((int(start, 16), int(start, 16) + int(size[0], 16)))
    copies = []
    for start, end in sorted(found):
        if copies and start - copies[-1][1] < 1 << 20:
            copies[-1][1] = end
        else:
            copies.append([start, end])
    return copies


def versions(listing):
    """The version of each name that a file takes from a library, from `nm -D`."""
    names = (line.split()[-1] for line in listing.splitlines() if " U " in line)
    return {n: v.strip("@") for n, _, v in (x.partition("@") for x in names)}


def faults(wheel, own, there, here):
    """What the module (traces OWN, imports HERE) has and the wheel (WHEEL, THERE) has not."""
    found = [f"{n} {k}" for k, n in own.items()
             if k not in ("functions", "realigned stacks", "other frame pointers") and n and not wheel[k]]  # fmt: skip
    pointers = "other frame pointers"
    if own[pointers] * wheel["functions"] > 1.5 * wheel[pointers] * own["functions"]:
        found.append(f"{own[pointers]} {pointers}")
    if not own["functions"]:
        found.append("no code")
    for name, version in sorted(here.items()):
        if version != there.get(name, version):
            found.append(f"{name}@{version} and not {there[name]}")
        if name.startswith(("GOMP_", "omp_")):
            found.append(f"threads: {name}")
    return found


def main(wheel, *files):
    copies = spans(run("nm", "-S", "--defined-only", wheel))
    if len(copies) != 2 or not files:
        raise SystemExit(f"{len(copies)} copies of the kernels in the wheel")
    seen = [traces(run("objdump", "-d", "--no-show-raw-insn", f"--start-address={a}",
                       f"--stop-address={b}", wheel)) for a, b in copies]  # fmt: skip
    total = {k: sum(n[k] for n in seen) for k in seen[0]}
    print(f"wheel, both copies: {', '.join(f'{v} {k}' for k, v in total.items())}")
    there, bad = versions(run("nm", "-D", wheel)), False
    for file in files:
        own = traces(run("objdump", "-d", "--no-show-raw-insn", file))
        listing = run("nm", "-D", file)
        found = faults(total, own, there, versions(listing))
        if "TLSDESC" in run("objdump", "-R", file):
            found.append("descriptors for variables of a thread")
        bad |= bool(found)
        print(f"{file}: {', '.join(f'{v} {k}' for k, v in own.items())}: {', '.join(found) or 'like the wheel'}")  # fmt: skip
    if bad:
        raise SystemExit("not the code of a release build")


if __name__ == "__main__":
    main(*sys.argv[1:])
