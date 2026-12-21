"""Check actual MXCSR bracketing in the pinned x86 endpoint drivers."""

import argparse
import re
import subprocess
from pathlib import Path

ENDPOINTS = b"NV Q8 shifted endpoints=8192\n"
CALLS = [
    "probe_late",
    "probe_split",
    "probe_matrix",
    "probe_interleave",
    "probe_grouped",
    "probe_mode",
]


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


def disassembled(asm):
    bodies, labels = {}, {}
    address = None
    for line in asm.splitlines():
        if match := re.fullmatch(r"([0-9a-f]+) <([^>]+)>:", line):
            address = int(match[1], 16)
            require(address not in bodies, ("duplicate address", address))
            bodies[address] = []
            labels[address] = match[2]
        elif address is not None and (
            match := re.fullmatch(r"\s*[0-9a-f]+:\s+(.+)", line)
        ):
            bodies[address].append(match[1])
    return bodies, labels


def inspect(asm, path):
    bodies, labels = disassembled(asm)
    (body,) = [bodies[a] for a, k in labels.items() if k.split(".")[0] == "scale_one"]

    def target(inst):
        jump = re.fullmatch(r"(?:call|jmp)\s+([0-9a-f]+) <([^>]+)>", inst)
        if not jump:
            raise ValueError(("indirect call", inst))
        addr = int(jump[1], 16)
        require(labels.get(addr) == jump[2], ("target", path, inst))
        return addr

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
            calls.append(target(inst))
    require([labels[a] for a in calls] == CALLS, ("MXCSR scope", path, calls))
    for address in calls:
        key = labels[address]
        chunk = bodies[address]
        # Local symbols from different objects can have identical names.
        if key in {"probe_matrix", "probe_grouped"} and chunk[0].startswith("jmp"):
            addr = target(chunk[0])
            require(
                labels[addr].startswith(
                    ("asif_nv_scale_matrix.", "asif_nv_q8_scaled.")
                ),
                ("target", labels[addr]),
            )
            chunk = bodies[addr]
        require(
            not any("mxcsr" in s or s.startswith(("call", "jmp")) for s in chunk),
            ("unexpected probe control", key),
        )
        if key == "probe_mode":
            require(any(s.startswith("vmul") for s in chunk), "no mode control")
        else:
            inventory = (2, 5, 8) if key == "probe_grouped" else (2, 2, 2)
            for op, n in zip(
                ("vcvtph2ps", "vpdpbusd", "vfmadd"), inventory, strict=True
            ):
                require(sum(s.startswith(op) for s in chunk) == n, (path, key, op))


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
