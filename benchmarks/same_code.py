"""Find the functions that two builds compile to the same instructions.

A pass that declines a loop leaves its code as it was. Such a loop is a control: a difference in
its time comes from where the linker puts it, and is no gain or loss of the pass.
"""

import re
import subprocess


def functions(path):
    """The instructions of each function, without addresses. None if they use a constant."""
    text = subprocess.run(
        ["objdump", "-dr", "--no-show-raw-insn", "--no-addresses", str(path)],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    found = {}
    for block in text.split("\n\n"):
        head, _, body = block.strip("\n").partition("\n")
        if name := re.fullmatch(r"<([\w.]+)>:", head):
            # A constant in memory has a local label, and its value is not in this text. So
            # such code counts as changed. A call to memset names its target.
            alone = not re.search(r"R_X86_64_\w+\s+\.", body)
            found[name[1]] = body.replace(f"<{name[1]}", "<") if alone else None
    if not found:
        raise ValueError(f"no functions in {path}")
    return found


def controls(old, new, names):
    """Those keys of NAMES whose two functions, one in each object, have equal instructions."""
    a, b = functions(old), functions(new)
    return sorted(k for k, (x, y) in names.items() if a[x] is not None and a[x] == b[y])
