"""Check actual MXCSR bracketing in the pinned x86 endpoint drivers."""

import argparse
import re
import subprocess
from pathlib import Path

ENDPOINTS = b"NV Q8 shifted endpoints=3072\n"
CALLS = ["probe_late", "probe_split", "probe_matrix", "probe_mode"]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def run(path):
    p = subprocess.run([path, "shifted"], capture_output=True, check=True)
    require(not p.stderr and p.stdout == ENDPOINTS, (path, p.stderr, p.stdout))


def check(path):
    """Detect scheduling across the mode change. This is an instruction
    inventory and ordering check, with no dataflow or ABI proof."""
    asm = subprocess.check_output(
        ["objdump", "-d", "-Mintel", "--no-show-raw-insn", path], text=True
    )
    inspect(asm, path)
    removed, count = re.subn(r"(?m)^.*\bcall\s+[0-9a-f]+ <probe_late>$", "", asm)
    require(count == 1, "late call site")
    try:
        inspect(removed, path)
    except ValueError as exc:
        require(exc.args[0][0] == "MXCSR scope", str(exc))
    else:
        raise ValueError("missing in-scope late call accepted")


def inspect(asm, path):
    bodies = {}
    name = None
    for line in asm.splitlines():
        if match := re.fullmatch(r"[0-9a-f]+ <([^>]+)>:", line):
            name = match[1]
            require(name not in bodies, ("duplicate", name))
            bodies[name] = []
        elif name and (match := re.fullmatch(r"\s*[0-9a-f]+:\s+(.+)", line)):
            bodies[name].append(match[1])
    (body,) = [v for k, v in bodies.items() if k.split(".")[0] == "scale_one"]
    controls = [i for i, inst in enumerate(body) if "mxcsr" in inst]
    require(
        [body[i].split()[0] for i in controls]
        == ["vstmxcsr", "vldmxcsr", "vstmxcsr", "vldmxcsr"],
        ("MXCSR count", path),
    )
    calls = []
    for inst in body[controls[1] + 1 : controls[2]]:
        require(not inst.startswith(("j", "loop", "ret")), ("branch", path, inst))
        if inst.startswith("call"):
            calls.append(inst.split()[-1])
    require(calls == [f"<{k}>" for k in CALLS], ("MXCSR scope", path, calls))
    for key in CALLS:
        chunk = bodies[key]
        # GCC may tail call the constant-propagated matrix implementation.
        if key == "probe_matrix" and chunk[0].startswith("jmp"):
            target = chunk[0].split()[-1].strip("<>")
            require(target.startswith("asif_nv_q8_scaled."), ("target", target))
            chunk = bodies[target]
        require(
            not any("mxcsr" in s or s.startswith(("call", "jmp")) for s in chunk),
            ("unexpected probe control", key),
        )
        if key == "probe_mode":
            require(any(s.startswith("vmul") for s in chunk), "no mode control")
        else:
            for op in ("vcvtph2ps", "vpdpbusd", "vfmadd"):
                require(sum(s.startswith(op) for s in chunk) == 2, (path, key, op))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("objects", "run"))
    if parser.parse_args().action == "objects":
        for suffix in ("", "-gcc"):
            check(Path("build/nvq8-direct" + suffix))
        print(
            "NV Q8 MXCSR scopes checked with missing-call controls (Clang and GCC, no execution)"
        )
    else:
        for suffix in ("", "-gcc", "-sanitize"):
            path = Path("build/nvq8-direct" + suffix)
            run(path)
            print(path, ENDPOINTS.decode().strip(), flush=True)
