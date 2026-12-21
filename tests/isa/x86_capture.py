"""Compare the pinned ISA cases to the linked text and run Lean on their outputs."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

FIXTURE = Path("tests/isa/zen5.vectors")
SHA = "e42216ebb4d2bfbaf803795b5b36bd2ccfc0d9e13f9ba0f0a36b5faca20acca1"
ALIASES = {
    "vcvtpd2ps_edge": "vcvtpd2ps",
    "vcvtpd2ps_std": "vcvtpd2ps",
    "vcvtps2pd_lo": "vcvtps2pd",
    "vcvtps2pd_hi": "vcvtps2pd",
}
RESULT = b"x86-isa: 206 observations, 9364 output bytes matched the model\n"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def inventory(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SHA, "changed Zen 5 observations")
    corpus = {}
    for row in raw.decode("ascii").splitlines():
        name, _, _, code, *fields = row.split(" ")
        key = "isa_" + ALIASES.get(name, name)
        data = bytes.fromhex(code)
        require(len(fields) == 4 and corpus.setdefault(key, data) == data, key)
    require(len(corpus) == len(set(corpus.values())) == 134, "symbol census")
    return raw, corpus


def linked(elf):
    [obj] = json.loads(
        subprocess.check_output(
            [
                "llvm-readobj",
                "--elf-output-style=JSON",
                "--sections",
                "--symbols",
                elf,
            ]
        )
    )
    require(obj["FileSummary"]["Format"] == "elf64-x86-64", "ELF format")
    [text] = [
        r["Section"] for r in obj["Sections"] if r["Section"]["Name"]["Name"] == ".text"
    ]
    require(
        text["Flags"]["Value"] == 6 and text["Type"]["Name"] == "SHT_PROGBITS",
        "text flags",
    )
    data = elf.read_bytes()[text["Offset"] :][: text["Size"]]
    require(len(data) == text["Size"], "truncated text")
    offsets = {}
    for r in obj["Symbols"]:
        sym = r["Symbol"]
        name = sym["Name"]["Name"]
        if name.startswith("isa_"):
            require(name not in offsets, f"duplicate {name}")
            require(sym["Section"]["Value"] == text["Index"], f"wrong section {name}")
            offsets[name] = sym["Value"] - text["Address"]
    starts = [s for s in offsets if not s.endswith("_end")]
    require(set(offsets) == set(starts) | {s + "_end" for s in starts}, "end symbols")
    kernels = {}
    for name in starts:
        a, b = offsets[name], offsets[name + "_end"]
        require(0 <= a < b <= len(data), f"bad extent {name}")
        kernels[name] = data[a:b]
    return kernels


def simulate(data, expected_error=None):
    result = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "tests/isa/X86ISA.lean",
        ],
        input=data,
        capture_output=True,
        check=False,
    )
    if expected_error is None:
        if result.returncode != 0:
            raise ValueError((result.stdout + result.stderr).decode(errors="replace"))
        require(result.stdout == RESULT, "absent or incomplete model result")
    else:
        require(
            result.returncode != 0 and expected_error in result.stderr + result.stdout,
            f"failed mutation control {expected_error!r}",
        )


def controls(raw):
    first, tail = raw.split(b"\n", 1)
    simulate(b"", b"short stream at 0")
    simulate(b"\n" + raw, b"wrong instruction case at 0")
    simulate(b"probe 1 0000 c3 00 00 00 aa\n", b"wrong instruction case at 0")
    simulate(first + b"\n" + raw, b"wrong instruction case at 1")
    simulate(first + b"\n", b"short stream at 1")
    bad = b"0" if first[-1:] != b"0" else b"1"
    simulate(first[:-1] + bad + b"\n" + tail, b"MISMATCH in vaddps")
    # The historical vsubps sign error on the NaN in lane 12.
    rows = raw.splitlines()
    i = next(i for i, row in enumerate(rows) if row.startswith(b"vsubps "))
    head, output = rows[i].rsplit(b" ", 1)
    require(output[96:104] == b"0900c07f", "lost vsubps sign case")
    rows[i] = head + b" " + output[:96] + b"0900c0ff" + output[104:]
    simulate(b"\n".join(rows) + b"\n", b"MISMATCH in vsubps")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--execute", action="store_true")
    args = p.parse_args()
    raw, expected = inventory(FIXTURE)
    require(linked(args.binary) == expected, "linked code differs from capture")
    if args.execute:
        observations = subprocess.check_output([args.binary.resolve()])
        label = "new local process"
    else:
        controls(raw)
        observations = raw
        label = "recorded Zen 5 outputs, no AVX-512 execution"
    simulate(observations)
    print(label, RESULT.decode().strip())


if __name__ == "__main__":
    main()
