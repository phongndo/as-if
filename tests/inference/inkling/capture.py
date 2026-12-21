"""Read private M5 Pro captures. No model execution or numpy dependency."""

import hashlib
import heapq
import math
import re
import struct

import experts
import layers
from state import layout, require

VOCAB = 200058
CHOICES = (198, 68014)
HEADER = [
    "device MTL0 Apple M5 Pro",
    "device CPU Apple M5 Pro",
    "model params=26070390272 size=17615983616 layers=48 dim=2304 vocab=200058",
    "meta general.architecture len=13 val=inkling2_loop",
    "meta general.name len=14 val=Inkling 2 Mini",
    "meta inkling2_loop.block_count len=2 val=24",
    "meta inkling2_loop.expert_count len=3 val=128",
    "meta inkling2_loop.expert_used_count len=1 val=8",
    "ids " + " ".join(map(str, struct.unpack("<18i", experts.TOKENS))),
    "piece 14 2f",
    "piece 22 37",
    "piece 198 0a",
    "piece 68014 0a0a",
]


def manifest(directory):
    """Bind relative names and complete file bytes, excluding volatile startup logs.

    Check the transport digest even for init.log. The separate result pin
    is over a canonical ordering, so generating the manifest in any order works.
    """
    files = {}
    for line in (directory / "manifest").read_text().splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([a-zA-Z0-9_][a-zA-Z0-9_.-]*)", line)
        if match is None:
            raise ValueError("manifest entry")
        digest, name = match.groups()
        path = directory / name
        require(name not in files and not path.is_symlink(), ("manifest file", name))
        with path.open("rb") as f:
            require(hashlib.file_digest(f, "sha256").hexdigest() == digest, name)
        files[name] = digest
    require(
        {p.name for p in directory.iterdir()} == {*files, "manifest"}, "unlisted files"
    )
    require({"trace.log", "init.log", "tokens.i32"} <= files.keys(), "missing logs")
    record = "".join(f"{k} {files[k]}\n" for k in sorted(files) if k != "init.log")
    return hashlib.sha256(record.encode()).hexdigest()


def finite(data, size):
    require(len(data) == size * 4, "wrong tensor size")
    values = layers.values(data)
    require(all(map(math.isfinite, values)), "nonfinite")
    return values


def logits(data, row, n=VOCAB):
    _, name, count, count_finite, top, value = row.split()
    require(count == f"count={n}" and count_finite == f"finite={n}", row)
    values = finite(data, n)
    # Like strict > in trace.cpp, retain the first maximum, including zeros.
    i = values.index(max(values))
    require(top == f"top={i}" and value.startswith("value="), row)
    require(float.fromhex(value[6:]).hex() == values[i].hex(), row)
    return name, i


def ordered(u):
    """Number of adjacent finite encodings. Count -0 and +0 separately."""
    return u ^ (0xFFFFFFFF if u >> 31 else 0x80000000)


def compare(a, b, n=VOCAB):
    """Compare every word. Probability statistics use binary64 at temperature one."""
    x, y = (finite(buf, n) for buf in (a, b))
    top = [heapq.nlargest(5, range(n), key=v.__getitem__) for v in (x, y)]
    winners = [ids[0] for ids in top]
    gaps = [v[ids[0]] - v[ids[1]] for v, ids in zip((x, y), top, strict=True)]
    count, steps, absolute, relative = 0, 0, 0.0, 0.0
    words = (struct.unpack(f"<{n}I", buf) for buf in (a, b))
    for u, v, l, r in zip(*words, x, y, strict=True):
        if u != v:
            count += 1
            steps = max(steps, abs(ordered(u) - ordered(v)))
            diff = abs(l - r)
            absolute = max(absolute, diff)
            if diff:
                relative = max(relative, diff / max(abs(l), abs(r)))

    def probs(v):
        m = max(v)
        exps = [math.exp(t - m) for t in v]
        s = math.fsum(exps)
        return (z / s for z in exps)

    tv = math.fsum(abs(p - q) for p, q in zip(probs(x), probs(y), strict=True)) / 2
    return {
        "changed": count,
        "max_steps": steps,
        "max_abs": absolute,
        "max_rel": round(relative, 10),
        "tv": round(tv, 12),
        "top1": winners,
        "gaps": gaps,
        "top5_same_order": top[0] == top[1],
        "top5_common": len(set(top[0]) & set(top[1])),
    }


class Run:
    def __init__(self, directory, device):
        self.directory = directory
        self.pin = manifest(directory)
        self.device = device
        require(self.raw("tokens.i32") == experts.TOKENS, "token bytes")
        self.rows = (directory / "trace.log").read_text().splitlines()
        init = (directory / "init.log").read_text().splitlines()
        offload = {"MTL0": 49, "CPU": 0}[device]
        require(
            [r for r in init if "offloaded " in r]
            == [f"load_tensors: offloaded {offload}/49 layers to GPU"],
            "offload",
        )
        require(
            self.rows[: len(HEADER)] == HEADER
            and self.rows[-1] == "pilot complete"
            and self.rows.count("pilot complete") == 1,
            directory,
        )
        self.top = {}
        for row in self.lines("output"):
            name, i = logits(self.raw(row.split()[1] + ".f32"), row)
            require(name not in self.top, ("duplicate output", name))
            self.top[name] = i
        require(self.top, "empty trace")
        for p in directory.glob("*.state"):
            label = p.stem
            n = 18 if label.endswith("-d1") else 17 if label.endswith("-d0") else 16
            layout(p.read_bytes(), n)

    def lines(self, kind):
        return [r for r in self.rows if r.startswith(kind + " ")]

    def raw(self, name):
        return (self.directory / name).read_bytes()

    def data(self, label):
        require(label in self.top, ("unreported", label))
        return self.raw(label + ".f32")

    def gap(self, label):
        data = self.data(label)
        x, y = (struct.unpack_from("<f", data, i * 4)[0] for i in CHOICES)
        require(self.top[label] == (198 if x > y else 68014) and x != y, label)
        return x - y

    def state(self, label):
        return self.raw(label + ".state")

    def same(self, label, other, key):
        experts.agree(self.directory, label, other.directory, key)
