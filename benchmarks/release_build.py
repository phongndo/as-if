"""The compiler options of a release of llama.cpp, and a check that a finished program was compiled with them.

release_build.py flags       print the options for the compiler
release_build.py link        print those for the linker
release_build.py check FILE...  read the machine code and the headers. An error if they are not what these options give

The release job of llama.cpp (.github/workflows/release.yml, ubuntu-cpu) sets no options of its own, so a release has the defaults of Ubuntu's GCC,
for x86-64 of GCC 11.4 on Ubuntu 22.04 and for arm64 of GCC 14 on Ubuntu 24.04. This file is for x86-64: checks of the stack and of memory calls, jump targets marked with endbr64, and programs that can be loaded anywhere. The compilers of
Nix add others when a shell sets NIX_HARDENING_ENABLE, as ours does: they clear registers before every return and define signed overflow. And they always
keep the frame pointer. That overflow is not defined cannot be read from the machine code. For that a build has to set the variable to nothing.
A program with a call for every element pays for that, so a comparison of two such builds can differ from one of two releases.
"""

import re
import subprocess
import sys

# The first line takes back what the compilers of Nix always add. The last word counts
FLAGS = (
    "-fomit-frame-pointer -momit-leaf-frame-pointer -mtls-dialect=gnu "
    "-fstack-protector-strong -fstack-clash-protection -fcf-protection "
    "-U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2 -fPIC"
)
LINK = "-pie -Wl,-z,relro,-z,now"
# A stack that is aligned for vectors, or whose size is known only at run time, needs the frame pointer in a release too
NEEDED = re.compile(
    r"and \$0xf+[0-9a-f]*,%rsp|sub %r\w+,%rsp|lea .*,%rsp$|mov %r\w+,%rsp"
)


def traces(text):
    """What the output of objdump -d --no-show-raw-insn shows, as counts of functions and returns."""
    n = dict.fromkeys(("functions", "frame pointers", "returns", "cleared", "marked"), 0)  # fmt: skip
    for body in re.split(r"(?:^|\n\n)[0-9a-f]+ <", text)[1:]:
        lines = [x.split("\t", 1)[1] for x in body.splitlines()[1:] if "\t" in x]
        code = [re.sub(r"\s+", " ", x).strip() for x in lines]
        if not code:
            continue
        n["functions"] += 1
        n["marked"] += code[0] == "endbr64"
        head = " ; ".join(code[:12])
        if re.search(r"push %rbp ; (?:[^;]* ; )?mov %rsp,%rbp", head):
            n["frame pointers"] += not any(NEEDED.match(x) for x in code)
        for i, x in enumerate(code):
            if x.startswith("ret"):
                n["returns"] += 1
                # Not eax, which holds the answer 0 of many functions
                j = i
                while j and re.fullmatch(r"xor %(?!eax)(\w+),%\1", code[j - 1]):
                    j -= 1
                n["cleared"] += i - j >= 2
    return n


def faults(n, symbols):
    """Why this is not the code of a release. SYMBOLS is the output of nm -D.
    The limits hold for four libraries of the official release b13691 of 2026-12-24, from GCC 11.4: at most 3.3% of the functions keep a
    frame pointer, because llama.cpp compiles some without optimization, no return is cleared, and at least 71% of the functions are marked."""
    return [
        fault
        for fault, there in (
            ("no code", n["functions"] < 1000),
            ("frame pointers", n["frame pointers"] > n["functions"] / 20),
            ("registers cleared before returns", n["cleared"] > n["returns"] / 100),
            ("no check of the stack", "__stack_chk_fail" not in symbols),
            ("no check of memory calls", not re.search(r"__\w+_chk\b", symbols)),
            ("no marked jump targets", n["marked"] < n["functions"] / 2),
        )
        if there
    ]


def link_faults(headers):
    """The same for the linker. HEADERS is the output of readelf -hldW. A library may be bound late, as those of the release b13691 are."""
    program = re.search(r"^ +INTERP ", headers, re.MULTILINE)
    now = re.search(r"\(FLAGS\).*\bBIND_NOW\b|\(FLAGS_1\).*\bNOW\b", headers)
    return [
        fault
        for fault, there in (
            ("one fixed address", not re.search(r"^ +Type: +DYN ", headers, re.MULTILINE)),
            ("no relro", not re.search(r"^ +GNU_RELRO ", headers, re.MULTILINE)),
            ("not bound at the start", program and not now),
        )
        if there
    ]  # fmt: skip


def main(command, *files):
    if command in ("flags", "link") and not files:
        print({"flags": FLAGS, "link": LINK}[command])
        return
    if command != "check" or not files:
        raise SystemExit(__doc__)
    bad = False
    for file in files:
        text, symbols, headers = (
            subprocess.run([*c, file], check=True, capture_output=True, text=True).stdout
            for c in (("objdump", "-d", "--no-show-raw-insn"), ("nm", "-D"), ("readelf", "-hldW"))
        )  # fmt: skip
        n = traces(text)
        wrong = faults(n, symbols) + link_faults(headers)
        bad |= bool(wrong)
        print(f"{file}: {', '.join(f'{v} {k}' for k, v in n.items())}: {', '.join(wrong) or 'the code of a release'}")  # fmt: skip
    if bad:
        raise SystemExit("not the code of a release")


if __name__ == "__main__":
    main(*sys.argv[1:])
