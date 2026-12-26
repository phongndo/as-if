"""Show that the pinned LLVM reads a parameter with ld.param through an address from selp on NVPTX.

The PTX manual puts the address of a parameter that `mov` takes into the state space .local, so we
read this as undefined PTX. The check passes while LLVM writes it, and fails when the instructions
change. After an LLVM update, a failure can mean that it is fixed: then review
docs/upstream/llvm-nvptx-selp-param.md. It runs nothing on a GPU.
"""

import re
import subprocess
from pathlib import Path

HERE = Path(__file__).parent
SOURCE = HERE / "nvptx_selp_param.ll"
TARGETS = ("sm_75", "ptx63"), ("sm_90", "ptx78"), ("sm_100", "ptx86")
# mov takes the addresses of the parameters 0 and 1, selp chooses one, ld.param reads through it.
CHOICE = re.compile(
    r"mov\.b64 (%rd\d+), word_param_0; mov\.b64 (%rd\d+), word_param_1; "
    r"selp\.b64 (%rd\d+), \2, \1, %p\d+; ld\.param\.b64 %rd\d+, \[\3\];"
)


# Without the combines of the instruction selection each parameter is read by its name.
VALUES = re.compile(
    r"(?=.*ld\.param\.b64 (%rd\d+), \[word_param_0\];)(?=.*ld\.param\.b64 (%rd\d+), \[word_param_1\];)"
    r".*selp\.b64 %rd\d+, \2, \1, %p\d+;"
)


def sh(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def check(name, text, right=False):
    text = " ".join(re.sub(r"//.*", "", text).split())
    if bool(CHOICE.search(text)) == right or bool(VALUES.search(text)) != right:
        raise SystemExit(f"{name}: other instructions\n{text}")
    print(
        name, "selp of two values" if right else "ld.param through the result of selp"
    )


def main():
    sh("opt", "-passes=verify", "-disable-output", str(SOURCE))
    for cpu, features in TARGETS:
        options = [f"-mcpu={cpu}", f"-mattr=+{features}"]
        check(f"llc {cpu}", sh("llc", *options, str(SOURCE), "-o", "-"))
        for more in ("-O0", "--debug-counter=dagcombine=0"):
            text = sh("llc", *options, more, str(SOURCE), "-o", "-")
            check(f"llc {cpu} {more}", text, right=True)
    # the compiler itself, because the wrapper of Nix has flags for the host
    folder = re.search(r"^InstalledDir: (.+)$", sh("clang", "--version"), re.MULTILINE)
    if folder is None:
        raise SystemExit("clang --version did not report InstalledDir")
    options = [
        "--target=nvptx64-nvidia-cuda",
        "-march=sm_75",
        "-nostdlibinc",
        "-S",
        "-o",
        "-",
    ]
    for level in ("-O1", "-O2"):
        text = sh(f"{folder[1]}/clang", *options, level, str(SOURCE.with_suffix(".c")))
        check(f"clang {level}", text)


if __name__ == "__main__":
    main()
