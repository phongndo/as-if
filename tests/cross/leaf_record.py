"""Replay linked-leaf results offline. No emulation, compilation or ELF execution.

The live run uses LLVM to check each code change. This reader locates each
function from ELF tables, reconstructs each changed file from the original
and the one edited word, then checks its hash and the raw driver output.
"""

import gzip
import json
import re
import sys
from datetime import UTC, datetime
from hashlib import sha256
from pathlib import Path

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.cross import leaf_elf, leaf_run, leaves

PATH = Path("tests/cross/leaves.json.gz")
DIGEST = "a69d822308b2a41d9ad5fc11bb6e71e9ecb79a3f897a5f7d7b2771f77b4268ae"
REVISION = "28e87ecdf65c8f41f826d7d0707e5e29caf36892"
LABELS = re.findall(
    r"\bX\((\w+), \d+, [01]\)", Path("tests/cross/leaves.c").read_text()
)
LABELS.extend(["quantdot", "packed_gemm", "hypot_lt"])

# Match everything except the three register fields, including the RVV
# mask bit and the NEON lane arrangement used by these functions.
MASKS = {"riscv64": 0xFE00707F, "aarch64": 0xFFE0FC00}
OPCODES = {
    "vfadd.vv": 0x02001057,
    "vfsub.vv": 0x0A001057,
    "vfmul.vv": 0x92001057,
    "vfmacc.vv": 0xB2001057,
    "vfnmsac.vv": 0xBE001057,
    "vfdiv.vv": 0x82001057,
    "vwmul.vv": 0xEE002057,
    "vwmulu.vv": 0xE2002057,
    "vmflt.vf": 0x6E005057,
    "vmfle.vf": 0x66005057,
    "vmfgt.vf": 0x76005057,
    "fadd": 0x4E20D400,
    "fsub": 0x4EA0D400,
    "fmul": 0x6E20DC00,
    "fmla": 0x4E20CC00,
    "fmls": 0x4EA0CC00,
    "fdiv": 0x6E20FC00,
    "sdot": 0x4E809400,
    "udot": 0x6E809400,
    "fcmgt": 0x6EA0E400,
    "fcmge": 0x6E20E400,
}


def require(ok, observation):
    if not ok:
        raise ValueError(observation)


def load():
    raw = PATH.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "cross archive digest")
    return json.loads(gzip.decompress(raw))


def metadata(record):
    require(
        record["sources"] == leaf_run.sources(leaves.TARGETS),
        "assembly or driver drift",
    )
    old = record["baseline"]
    require(
        old["revision"] == leaf_run.BASELINE
        and sha256(old["source"].encode()).hexdigest() == leaf_run.ORIGINAL,
        "previous driver",
    )
    start, end = (datetime.fromisoformat(record[k]) for k in ("started", "finished"))
    require(start.tzinfo == end.tzinfo == UTC and start < end, "clock")
    require(
        record["revision"] == REVISION
        and record["command"] == leaf_run.COMMAND
        and record["system"] == "Linux"
        and record["architecture"] == "x86_64"
        and record["cpu"] == "AMD Ryzen 9 9950X 16-Core Processor"
        and record["python"] == "3.14.10",
        "run identity",
    )
    require(set(record["versions"]) == set(leaf_run.TOOLS), "tool inventory")
    for tool, version in record["versions"].items():
        want = "11.1.2" if tool.startswith("qemu-") else "23.1.5"
        require(want in " ".join(version).split(), f"{tool} version")
    require(
        record["link"] == ["ld.lld", "--no-relax", "-static"]
        and record["flags"]
        == {k: v["flags"].split() + leaves.COMMON for k, v in leaves.TARGETS.items()},
        "build commands",
    )


def lengths(index):
    """For the recorded CPU order derive the two endpoints independently."""
    capacity = 4 << (index // 2)
    out = []
    for n in range(33):
        hi = min(capacity, n)
        lo = hi if n <= capacity else min(capacity, (n + 1) // 2)
        out.append(lo if index % 2 else hi)
    return bytes(out)


def report(run, failed, vector=None):
    output = run["stdout"]
    if vector is not None:
        trace = (vector * (4096 // len(vector) + 1))[:4096]
        suffix = "hypot_vl " + trace.hex() + "\n"
        require(output.endswith(suffix), "norm return trace")
        output = output[: -len(suffix)]
    # Check the actual row order as well as the set of failed leaves.
    labels = LABELS
    rows = output.splitlines(keepends=True)
    require(len(rows) == len(labels) == 41, "driver coverage")
    for label, row in zip(labels, rows, strict=True):
        require(
            re.fullmatch(label + r" [0-9a-f]{8}\n", row)
            and (int(row[-9:-1], 16) != 0) == (label == failed),
            f"blame for {label}",
        )
    require(
        type(run["status"]) is int and run["status"] == int(failed is not None),
        "driver status",
    )
    return output


def variant(code, key):
    """Return the exact expected change for each width or return control."""
    if key == "width-axpby":
        return bytes.fromhex("11436373d3009a86") + code
    if key == "width-rmsnorm_sq":
        if code.startswith(bytes.fromhex("d772060d")):
            return bytes.fromhex("d772760d") + code[4:]
        return code.replace(bytes.fromhex("a1ffff54"), bytes.fromhex("1f2003d5"))
    instruction = {"truncate": "3335a000", "identity": "13050500"}[key]
    return code[:-2] + bytes.fromhex(instruction) + code[-2:]


def images_for(arch, rows, images):
    """Check all 41 symbols in each executable, including historical controls."""
    cases = {"leaves": None}
    if arch == "riscv64":
        cases.update(identity="as_if_hypotf_lt_rvv", truncate="as_if_hypotf_lt_rvv")
    cases.update(
        {"width-" + label: sym for label, _, sym, _, _ in leaves.WIDTH_CONTROLS[arch]}
    )
    by_name = {}
    for generation in ("", "previous-"):
        prefix = arch + "-" + generation
        for case, changed in cases.items():
            name = prefix + case
            data = images[name]
            table = leaf_elf.symbols(data, arch)
            require(set(table) == set(rows), f"{name}: symbol coverage")
            for sym, leaf in table.items():
                if sym == changed:
                    base = by_name[prefix + "leaves"][sym].code
                    require(
                        base != leaf.code == variant(base, case),
                        f"{name}: wrong control",
                    )
                else:
                    rows[sym].check_code(sym, leaf.code)
            by_name[name] = table
        if arch == "riscv64":
            name = prefix + "identity"
            leaf = by_name[name]["as_if_hypotf_lt_rvv"]
            start = leaf.offset + len(leaf.code) - 6
            expected = (
                images[name][:start]
                + bytes.fromhex("3335a000")
                + images[name][start + 4 :]
            )
            require(
                images[prefix + "truncate"] == expected,
                "return control also changed driver",
            )
    return by_name


def edit_sites(arch, code, swap):
    """Enumerate eligible opcodes from the original linked function in order."""
    eligible = {OPCODES[name]: name for name in swap}
    pc = 0
    while pc < len(code):
        if arch == "riscv64":
            require(pc + 2 <= len(code), "truncated halfword")
            require(code[pc] & 31 != 31, "unsupported RISC-V instruction length")
            if code[pc] & 3 != 3:
                pc += 2
                continue
        require(pc + 4 <= len(code), "truncated instruction")
        word = int.from_bytes(code[pc : pc + 4], "little")
        if name := eligible.get(word & MASKS[arch]):
            yield pc, name
        pc += 4


def edited_image(run, job, new_opcode, original, leaf, arch, site):
    change = run["change"]
    pos = change["offset"]
    require(type(pos) is int, "noninteger edit offset")
    rel = pos - leaf.offset
    require(
        site == (rel, job.opcode),
        f"{job.symbol}: edit outside expected instruction",
    )
    before = original[pos : pos + 4]
    registers = int.from_bytes(before, "little") & ~MASKS[arch]
    after = (registers | OPCODES[new_opcode]).to_bytes(4, "little")
    require(
        change
        == {
            "symbol": job.symbol,
            "source": str(job.source),
            "line": job.line,
            "from": job.opcode,
            "to": new_opcode,
            "address": leaf.address + rel,
            "offset": pos,
            "before": before.hex(),
            "after": after.hex(),
        },
        f"{job.symbol}: changed instruction",
    )
    return original[:pos] + after + original[pos + 4 :]


def verify(record):
    metadata(record)
    runs = {(item["image"], item["cpu"]): item for item in record["runs"]}
    require(len(runs) == len(record["runs"]) == 407, "run inventory")
    images = {k: bytes.fromhex(s) for k, s in record["images"].items()}
    require(len(images) == 14, "image inventory")
    checks = set()
    traces = []
    passes = set()

    def take(name, cpu, changed=False):
        require((name, cpu) in runs, f"missing {name} on {cpu}")
        item = runs.pop((name, cpu))
        keys = {"image", "cpu", "sha256", "status", "stdout"}
        require(set(item) == (keys | {"change"} if changed else keys), "trial fields")
        return item

    def identity(item, data):
        digest = sha256(data).hexdigest()
        require(item["sha256"] == digest, f"{item['image']}: ELF identity")
        checks.add(digest)

    for arch, plan in leaves.TARGETS.items():
        rows, jobs = leaves.mutations(arch, plan)
        cpus = plan["cpus"]
        tables = images_for(arch, rows, images)
        widths = {
            f"width-{label}": (i, label) for label, i, *_ in leaves.WIDTH_CONTROLS[arch]
        }
        for name in tables:
            previous = name.startswith(arch + "-previous-")
            case = name.removeprefix(arch + "-").removeprefix("previous-")
            indices = [widths[case][0]] if case in widths else range(len(cpus))
            for i in indices:
                item = take(name, cpus[i])
                identity(item, images[name])
                vector = None
                if arch == "riscv64" and not previous:
                    vector = bytes([0] + [1] * 32) if case == "truncate" else lengths(i)
                failed = widths[case][1] if case in widths and not previous else None
                projection = report(item, failed, vector)
                if failed is None:
                    passes.add(projection)
                if name == "riscv64-leaves":
                    traces.append(
                        bytes.fromhex(item["stdout"].split("hypot_vl ")[1])[:33]
                    )
        base = arch + "-leaves"
        sites = {
            name: edit_sites(arch, leaf.code, plan["swap"])
            for name, leaf in tables[base].items()
        }
        for job in jobs:
            item = take(f"{arch}-{job.source.stem}-{job.line}", cpus[0], True)
            leaf = tables[base][job.symbol]
            site = next(sites[job.symbol], None)
            data = edited_image(
                item, job, plan["swap"][job.opcode], images[base], leaf, arch, site
            )
            identity(item, data)
            report(item, job.label, lengths(0) if arch == "riscv64" else None)
        require(
            len(jobs) == plan["edits"]
            and all(next(it, None) is None for it in sites.values()),
            "mutation coverage",
        )
    require(not runs and len(checks) == 377 and len(passes) == 1, "run coverage")
    return traces


def main():
    traces = verify(load())
    print(
        "QEMU archive checked 407 runs and 377 ELF images, 363 opcode changes and 3 strip controls"
    )
    print(
        f"RVV checked {len(traces)} configurations with 4096 returns each, reproduced 6 missed truncations"
    )


if __name__ == "__main__":
    main()
