"""Refuse a module that is not compiled and linked like the one in SciPy's wheel.

plain.py WHEEL FILE...   looks at the finished modules, whatever the options were.

The compiler of Nix adds options that a release has not: frame pointers, checks of the stack and
of memory calls, registers cleared before a return, and another way to variables of a thread. And SciPy's build exports one function
and links the versions of libm's functions that old systems have. An own build without that
calls its own functions through a table.
"""

import re
import subprocess
import sys

TRACES = {
    "frame pointers": re.compile(r"^push %rbp\n(?:.*\n)?mov %rsp,%rbp$", re.MULTILINE),
    "checks of the stack": re.compile(r"%fs:0x28|__stack_chk_fail"),
    # Not eax, which holds the answer 0 of many functions
    "cleared registers": re.compile(
        r"^xor %(?!eax)(\w+),%\1\n(?:xor %\w+,%\w+\n)*ret", re.MULTILINE
    ),
}
# SciPy's wheels are built on a system with this version of glibc, 2.28.
GLIBC = 28


def run(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True).stdout


def traces(code):
    """How often each trace is in this output of objdump."""
    if "ret" not in code:
        raise SystemExit("no code")
    # The compiler links this function into every module as it is.
    code = re.sub(r"<__do_global_dtors_aux>:\n(?:.+\n)*", "", code)
    code = re.sub(r"^ *[0-9a-f]+:\t", "", code, flags=re.MULTILINE)
    code = re.sub(r"[ \t]+", " ", code)
    return {name: len(re.findall(p, code)) for name, p in TRACES.items()}


def symbols(listing):
    """What `nm -D` lists: the names that a file exports, and the version of each one that it
    takes from a library ("" without one)."""
    exports, imports = set(), {}
    for line in listing.splitlines():
        *_, kind, name = line.split()
        if kind in "Uwv":
            name, _, version = name.partition("@")
            imports[name] = version.strip("@")
        else:
            exports.add(name)
    return exports, imports


def faults(wheel, file):
    """What a file has that the wheel has not. Both are the output of objdump, of nm -D, and the
    list of relocations."""
    found = [f"{n} {name}" for name, n in traces(file[0]).items() if n]
    (exports, versions), (own, imports) = symbols(wheel[1]), symbols(file[1])
    if "TLSDESC" in file[2]:
        found.append("descriptors for variables of a thread")
    if own != exports:
        found.append(f"exports {len(own)} names and not {len(exports)}")
    for name, version in sorted(imports.items()):
        minor = re.fullmatch(r"GLIBC_2\.(\d+)(?:\.\d+)?", version)
        if version != versions.get(name, version):
            found.append(f"{name}@{version} and not {versions[name]}")
        elif minor and int(minor[1]) > GLIBC:
            found.append(f"{name}@{version}, newer than 2.{GLIBC}")
        if name.endswith("_chk") and name not in versions:
            found.append(name)
    return found


def main(wheel, *files):
    seen = [
        (
            run("objdump", "-d", "--no-show-raw-insn", f),
            run("nm", "-D", f),
            run("objdump", "-R", f),
        )
        for f in (wheel, *files)
    ]
    bad = False
    for file, listing in zip((wheel, *files), seen, strict=True):
        found = faults(seen[0], listing)
        bad |= bool(found)
        print(f"{file}: {', '.join(found) or 'like a release'}")
    if bad:
        raise SystemExit("not the code of a release build")


if __name__ == "__main__":
    main(*sys.argv[1:])
