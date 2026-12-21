"""Test sufficiency and reversibility of one cached key, on a fixed Q4 model.

One greedy transition establishes the common prefix. The third input is
teacher forced. --search verifies discovery order only for the measured build.
"""

import argparse
import math
import struct
import subprocess
import sys
from array import array
from contextlib import contextmanager
from pathlib import Path
from typing import TYPE_CHECKING

import replay as r

if TYPE_CHECKING:
    from tests.cross import attention_word as ref
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cross"))
    import attention_word as ref

START, FIRST, FORCED = 49151, 281, 155
KEY = ((20 * 3 + 0) * 2 + 1) * 64 + 30
STRICT, FUSED = 0x40079A66, 0x40079A65
INPUTS = (0x4007B9D8, 0x3ED66800, 0x3F7FFF54, 0x3B947D8D)
HASHES = (
    "80f0a67abbfe50a881cd5adf503fe25f585c2fd55c1b037522bfdc76e01c3520",
    "6dd851ce9beeaefb84dabe69b027772b7299658503bec163703243a7596083d2",
)
BIN = Path("build")


def require(condition, what):
    if not condition:
        raise ValueError(what)


def differences(a, b):
    return [i for i, (x, y) in enumerate(zip(a, b, strict=True)) if x != y]


def replace(key, word):
    copy = array("I", key)
    copy[KEY] = word
    return copy


def execute(model, ids, count, *, policy=None, fast=False):
    stride = len(ids) + count - 1
    plan = r.request(ids, count, stride)
    if policy is None:
        data = r.run(model, plan, BIN / ("smol-fast" if fast else "smol-words"))
        side = None
    else:
        blob = subprocess.check_output(
            [BIN / ("smol-ifast" if fast else "smol-intervene"), model, str(policy)],
            input=plan,
        )
        header = struct.unpack_from("<6I", blob)
        require(header[:4] == INPUTS, "RoPE inputs changed")
        expected = ref.rotations(*header[:4])
        require(expected == (STRICT, FUSED, STRICT), "rotation oracle changed")
        if fast:
            word = STRICT if fast == "m5" else FUSED
            require(
                header[4:] == (word, STRICT if policy == 6 else word),
                "unexpected fast key",
            )
        else:
            mode = (0, 1, 2, 1, 0)[policy]
            require(header[4:] == (expected[0], expected[mode]), "wrong key rotation")
        split = 24 + (4 * 576 * 4 + 18 * 36 if stride == 3 else 0)
        side, data = blob[24:split], blob[split:]
    r.controls(data, count, stride)
    return r.planes(data, count, stride), side


def split(fields):
    """Separate the appended row from an ordinary stride-three forward."""
    last = bytearray(fields["tokens"][-1:])
    last.extend(fields["logits"][-r.VOCAB :].cast("B"))
    prefix = {}
    for name in ("K", "V"):
        rows = fields[name]
        old = array("I")
        for h in range(90):
            i = 3 * 64 * h
            old.extend(rows[i : i + 128])
            last.extend(rows[i + 128 : i + 192].cast("B"))
        prefix[name] = old
    return prefix, bytes(last)


@contextmanager
def decoder(model):
    proc = subprocess.Popen(
        [BIN / "smol-resume", model], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    )
    writer, reader = proc.stdin, proc.stdout
    if writer is None or reader is None:
        raise RuntimeError("missing pipe")

    def step(token, key, value):
        require(len(key) == len(value) == 2 * 90 * 64, "prefix length")
        writer.write(struct.pack("<II", 2, token) + key.tobytes() + value.tobytes())
        writer.flush()
        size = 4 * (1 + r.VOCAB + 2 * 90 * 64)
        result = reader.read(size)
        require(len(result) == size, "short resume output")
        return result

    try:
        yield step
    finally:
        writer.close()
        extra = reader.read()
        reader.close()
        require(proc.wait() == 0 and not extra, "resume framing")


def recorded(side, fields):
    """Check the actual cache and quantizer, including contracted builds."""
    words = memoryview(side).cast("I")
    require(len(words) == 4 * 576 + 18 * 9, "layer trace size")
    q, k, v, out = (words[i : i + 576] for i in range(0, 4 * 576, 576))
    for name, observed in (("K", k), ("V", v)):
        require(observed == fields[name][20 * 576 : 21 * 576], f"wrong layer {name}")
    blocks = ref.q8(out)
    require(blocks == side[4 * 576 * 4 :], "Q8 mismatch")
    return q, k, v, out, blocks


def attention(side, fields):
    """Reconstruct the entire strict layer-20 tile, including unaltered heads."""
    q, k, v, out, blocks = recorded(side, fields)
    reconstructed = []
    details = []
    for head in range(9):
        i = head // 3 * 192
        column, stages = ref.attend(
            q[64 * head : 64 * head + 64], k[i : i + 192], v[i : i + 192]
        )
        reconstructed.extend(column)
        details.append(stages)
    require(list(out) == reconstructed, "attention mismatch")

    return q, k, v, out, blocks, details


def probe(model):
    base, _ = execute(model, [START], 2)
    require(list(base["tokens"]) == [FIRST, 260], "prefix greedies")
    require(base["K"][KEY] == STRICT, "strict key")
    forced, _ = execute(model, [START, FIRST, FORCED], 1)
    prefixes, rows, tiles = [], [], []
    for policy in range(5):
        fused = policy in (1, 3)
        earlier, _ = execute(model, [START], 2, policy=policy)
        for name in base:
            want = replace(base["K"], FUSED) if fused and name == "K" else base[name]
            require(
                list(earlier[name]) == list(want), f"earlier {name}, policy {policy}"
            )
        full, side = execute(model, [START, FIRST, FORCED], 1, policy=policy)
        require(policy != 0 or forced == full, "trace changed the result")
        old, row = split(full)
        for name in old:
            require(list(earlier[name]) == list(old[name]), f"prefix changed {name}")
        variant = int(policy in (1, 4))
        require(r.controls(row, 1, 1) == HASHES[variant], f"new step, policy {policy}")
        if policy < 2:
            prefixes.append(earlier)
            tiles.append(attention(side, full))
            rows.append(row)
        else:
            require(row == rows[variant], "incorrect downstream restoration")
            require(
                attention(side, full) == tiles[int(fused)], "incorrect upstream change"
            )
    a, b = tiles
    require(a[0] == b[0] and a[2] == b[2], "Q or V changed")
    require(differences(a[1], b[1]) == [94], "wrong local K intervention")
    require(len(differences(a[3], b[3])) == 18, "attention word count")
    require(differences(a[4], b[4]) == [36 + 4 + 8], "wrong Q8 bytes")
    for i, tile in enumerate(tiles):
        require(tile[3][40] == 0xBE3C0000 - i, "attention lane 40")
        require(struct.unpack_from("<I", tile[4], 36)[0] == 0x3C000000, "changed scale")
        require(struct.unpack_from("<b", tile[4], 48)[0] == -24 + i, "wrong Q8 code")
        dot, t, weight, den, inv = tile[5][0]
        require(
            (dot[1], t[1], weight[1], den, inv)
            == (
                0xC034ECCE + 4 * i,
                0xBF028283 + 3 * i,
                0x3CB3CB1B - 2 * i,
                0x3F91C59B,
                0x3F60CA20,
            ),
            "reconstructed stages changed",
        )
        print(
            "head 0, middle key",
            *(f"{x:08x}" for x in (dot[1], t[1], weight[1], den, inv, tile[3][40])),
            "code",
            -24 + i,
        )
    # A downstream error and a malformed frame must each fail independently.
    for broken in (side[:-4], side[:-1] + bytes([side[-1] ^ 1])):
        try:
            attention(broken, full)
        except ValueError:
            continue
        raise ValueError("accepted corrupt layer trace")
    return prefixes, rows


def compare(model, step, base, other, rows, search):
    require(base["V"] == other["V"], "V differs")
    for name in ("tokens", "logits"):
        require(base[name] == other[name], f"prefix mismatch {name}")
    delta = differences(base["K"], other["K"])
    require(KEY in delta and other["K"][KEY] == FUSED, "missing key")
    require(all(j // 64 % 2 == 1 for j in delta), "position zero differs")
    print("identical prefix scores", len(base["logits"]), "different keys", len(delta))
    _, greedy = split(execute(model, [START], 3)[0])
    for i, prefix in enumerate([base, other]):
        require(step(260, prefix["K"], base["V"]) == greedy, "ordinary continuation")
        require(step(FORCED, prefix["K"], base["V"]) == rows[i], "resume")
        swap = replace(prefix["K"], (FUSED, STRICT)[i])
        require(step(FORCED, swap, base["V"]) == rows[1 - i], "reverse swap")
    if search:
        for token in range(FORCED):
            u, v = (step(token, p["K"], base["V"]) for p in [base, other])
            require(u == v, f"earlier divergence for token {token}")
        print("first unequal resumed row in ascending search", FORCED)


def scores(rows):
    a, b = (r.planes(row, 1, 1) for row in rows)
    for name in a:
        diff = differences(a[name], b[name])
        want = {"tokens": 1, "logits": r.VOCAB, "K": 1728, "V": 1727}[name]
        require(len(diff) == want, f"new step {name}")
        if name in ("K", "V"):
            require(diff[0] == 21 * 192, "wrong propagation depth")
    p = []
    for fields, token in zip([a, b], [248, 250], strict=True):
        x = fields["logits"].cast("B").cast("f")
        top = sorted(range(len(x)), key=x.__getitem__, reverse=True)[:2]
        require(top == [token, 498 - token], "wrong score order")
        print("top two", [(t, x[t]) for t in top])
        w = [math.exp(v - x[token]) for v in x]
        z = math.fsum(w)
        p.append([v / z for v in w])
    print(
        "softmax TV (binary64 estimate)", math.fsum(abs(x - y) for x, y in zip(*p)) / 2
    )


def contracted(model, target, step, base, rows, search):
    arm = target == "m5"
    fast, _ = execute(model, [START], 2, fast=target)
    diff = [len(differences(base[name], fast[name])) for name in base]
    require(diff == [0, 0, 326 if arm else 733, 0], f"fast differences {diff}")
    if arm:
        require(fast["K"][KEY] == STRICT, "changed arm key")
        require(
            step(FORCED, fast["K"], fast["V"]) == rows[0], "arm cache in strict decoder"
        )
    else:
        compare(model, step, base, fast, rows, search)
    print("contracted prefix differences", diff)
    ids = [START, FIRST, FORCED]
    full, _ = execute(model, ids, 1, fast=target)
    prev, _ = split(full)
    for name in prev:
        require(list(prev[name]) == list(fast[name]), "fast prefix changed")
    require(full["logits"] == r.planes(rows[1], 1, 1)["logits"], "contracted logits")
    baseline, before = execute(model, ids, 1, fast=target, policy=0)
    # The probe itself can change optimization decisions. Expose this.
    hook = {n: differences(full[n], baseline[n]) for n in full}
    print("contracted probe effect", hook)
    require(
        not any(hook[n] for n in ("tokens", "V", "logits"))
        and hook["K"] == ([11593, 11597] if arm else []),
        "changed measurement effect",
    )
    q0, k0, v0, _, codes = recorded(before, baseline)
    for policy in (6, 5):
        altered, side = execute(model, ids, 1, fast=target, policy=policy)
        q, k, v, _, actual = recorded(side, altered)
        require(
            q0 == q and v0 == v and codes == actual and codes[48] == 233,
            "fast inputs or Q8 codes",
        )
        require(
            differences(k0, k) == ([94] if not arm and policy == 6 else []),
            "fast tile key",
        )
        x = memoryview(side).cast("I")[3 * 576 + 40]
        require(
            x == (0xBE3BFFFE if arm or policy == 6 else 0xBE3BFFFD), "fast attention"
        )
        if policy == 6:
            expected = [] if arm else [(20 * 3 * 3 + 1) * 64 + 30]
            require(
                differences(altered["K"], baseline["K"]) == expected
                and altered["V"] == baseline["V"]
                and altered["logits"] == baseline["logits"],
                "fast key restoration",
            )
        else:
            require(
                before == side
                and altered["logits"] == r.planes(rows[0], 1, 1)["logits"],
                "fast code restoration",
            )


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--model", type=Path, default=r.MODEL)
    arg.add_argument(
        "--fast", choices=("zen5", "m5"), help="check a specific observed Clang build"
    )
    arg.add_argument("--search", action="store_true")
    args = arg.parse_args()
    r.check_weight(args.model)
    prefixes, rows = probe(args.model)
    scores(rows)
    with decoder(args.model) as step:
        compare(args.model, step, *prefixes, rows, args.search and args.fast != "zen5")
        for flip in (1, 2):
            require(
                step(FORCED, replace(prefixes[0]["K"], STRICT ^ flip), prefixes[0]["V"])
                == rows[flip - 1],
                f"single bit {flip}",
            )
        if args.fast:
            contracted(args.model, args.fast, step, prefixes[0], rows, args.search)
    print("reversible intervention verified")


if __name__ == "__main__":
    main()
