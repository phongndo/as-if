"""Recover every partition of 16 shifted rows using the stock SciPy call.

A probe consists of one binary label per input row. For a prescribed
partition, apply one uniform_filter1d call to each block, writing one
row ahead in the same allocation. Read all returned pixels. Test each
pattern with one full-width call and with each partition at width five.
The certificate for this target coincides with the low bit plane, recorded
twice. Reuse the probes on shifted views of one file to test whether
changing the virtual mapping changes the result. Replay needs only Python.
"""

import argparse
import base64
import gzip
import json
import mmap
import os
import re
from hashlib import sha256
from importlib import import_module
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryFile

import activity_check
import paired_evidence as paired
from record import require, unique_fields
from scipy_ndimage import plan
from trial import command

N = 16
PARTITIONS = 1 << (N - 1)
TARGET = 1 << (N - 2)
ARCHIVE = Path(__file__).with_name("evidence") / "ndimage-line-codes.json"


def labels(n, target):
    """Digit i of the target marks the cut just after row i."""
    prior = 0
    bits = [0]
    for j in range(1, n):
        bits.append(1 - prior)
        if not (target >> (j - 1)) & 1:
            prior = bits[-1]
    return bits


def probes():
    return [labels(N, TARGET), *([(j >> b) & 1 for j in range(N)] for b in range(4))]


def blocks(cuts):
    start = 0
    for end in range(1, N + 1):
        if end == N or cuts & (1 << (end - 1)):
            yield start, end
            start = end


def mapped(fn, np, separate):
    """Run each image once on shifted views, using one or two mappings."""
    width = 2000
    size = (N + 1) * width * 4
    raw = bytearray()
    with TemporaryFile() as backing:
        backing.truncate(size)
        with (
            mmap.mmap(backing.fileno(), size) as a,
            mmap.mmap(backing.fileno(), size) as b,
        ):
            mem = np.ndarray((N + 1, width), np.float32, a)
            src = mem[:-1]
            dst = np.ndarray(
                src.shape, src.dtype, b if separate else a, offset=mem.strides[0]
            )
            for bits in probes():
                mem[:-1] = np.array(bits, dtype=np.float32)[:, None]
                mem[-1].fill(-1)
                require(
                    np.shares_memory(src, dst) != separate
                    and dst.tobytes() == mem[1:].tobytes(),
                    "incorrect alias setup",
                )
                result = fn(src, size=5, axis=1, output=dst, mode="reflect")
                column = dst[:, 0].view(np.uint32)
                require(
                    result is dst
                    and dst.tobytes() == mem[1:].tobytes()
                    and (mem[0].view(np.uint32) == 0).all()
                    and ((column == 0) | (column == 0x3F800000)).all()
                    and (dst.view(np.uint32) == column[:, None]).all(),
                    "invalid mapped image",
                )
                raw.extend(np.packbits(column != 0, bitorder="little").tobytes())
            del src, dst, mem, result, column
    return raw.hex()


def extensions():
    """Test both storage layouts in every extension with the same public call."""
    from scipy_ndimage import bindings

    data = plan.fixture()
    build = bindings.build_record()
    require(
        build == data["build"] and bindings.software() == data["python"],
        "changed build",
    )
    fn = import_module("scipy.ndimage").uniform_filter1d
    np = import_module("numpy")
    results = {}
    with bindings.staged(sorted(build["images"]), build) as links:
        copies = bindings.verify(links, data)
        for key, link in links.items():
            link.select()
            results[key] = {
                "copy": copies[key],
                "shared": mapped(fn, np, False),
                "separate": mapped(fn, np, True),
            }
            link.check()
        require(bindings.verify(links, data) == copies, "changed binding")
    return results


def native():
    """Record one full call per probe and every controlled partition."""
    from scipy_ndimage import bindings

    require(bindings.software() == plan.fixture()["python"], "wrong Python environment")
    np = import_module("numpy")
    fn = import_module("scipy.ndimage").uniform_filter1d
    wheel = import_module("scipy.ndimage._nd_image")
    require(bindings.filters()._nd_image is wheel, "public call must use stock wheel")
    require(
        sha256(Path(str(wheel.__file__)).read_bytes()).hexdigest() == plan.WHEEL,
        "wrong wheel",
    )

    def run(width, schedules):
        raw = bytearray()
        for bits in probes():
            image = np.empty((N + 1, width), dtype=np.float32)
            original = np.array(bits, dtype=np.float32)
            for parts in schedules:
                image[:-1] = original[:, None]
                image[-1].fill(-1)
                for a, b in parts:
                    dst = image[a + 1 : b + 1]
                    result = fn(image[a:b], size=5, axis=1, output=dst, mode="reflect")
                    require(result is dst, "unexpected new array")
                column = image[1:, 0].view(np.uint32)
                require(
                    image[0].tobytes() == original[0].tobytes() * width
                    and ((column == 0) | (column == 0x3F800000)).all()
                    and (image[1:].view(np.uint32) == column[:, None]).all(),
                    f"wrong pixel word for {parts}",
                )
                raw.extend(np.packbits(column != 0, bitorder="little").tobytes())
        return bytes(raw)

    # One full-width call per probe. At width five every block fits in
    # the buffer, so the partition is under control of the outer caller.
    stock = run(2000, [[(0, N)]])
    raw = run(5, [list(blocks(c)) for c in range(PARTITIONS)])
    require(bindings.filters()._nd_image is wheel, "wrong final module")
    return stock, raw


def check(stock, raw):
    """Recover the most recent fresh row without simulating the filter."""
    inputs = probes()
    require(
        inputs[0] == inputs[1]
        and all(
            [int(b) for b in reversed(f"{j:04b}")] == [x[j] for x in inputs[1:]]
            for j in range(N)
        ),
        "unexpected input row codes",
    )
    stride = 2 * PARTITIONS
    require(len(stock) == 10 and len(raw) == 5 * stride, "missing or extra response")
    require(
        all(
            raw[b * stride + 2 * TARGET : b * stride + 2 * TARGET + 2]
            == stock[b * 2 : b * 2 + 2]
            for b in range(5)
        ),
        "single call disagrees with the prescribed split",
    )
    matching = []
    for mask in range(PARTITIONS):
        words = [
            int.from_bytes(
                raw[b * stride + 2 * mask : b * stride + 2 * mask + 2], "little"
            )
            for b in range(5)
        ]
        if words[0] == int.from_bytes(stock[:2], "little"):
            matching.append(mask)
        # Row zero is always fresh. A zero in the cut mask adds a
        # fresh source. Every row reads the last such source at or below it.
        fresh = (~mask << 1) | 1
        decoded = 0
        for j in range(N):
            source = (fresh & ((1 << (j + 1)) - 1)).bit_length() - 1
            require(
                (words[0] >> j) & 1 == inputs[0][source],
                f"certificate response {mask}/{j}",
            )
            label = sum(((word >> j) & 1) << i for i, word in enumerate(words[1:]))
            require(label == source, f"row code response {mask}/{j}")
            if label != j:
                decoded |= 1 << (j - 1)
        require(decoded == mask, f"decoded partition {mask}")
    require(matching == [TARGET], "certificate failed to isolate the stock split")


def check_mappings(images, stock, raw):
    """Classify the two observed response patterns by the controlled runs."""
    names = plan.fixture()["build"]["images"]
    keys = {f"{name}-s{seed}" for name in names for seed in plan.SEEDS}
    require(isinstance(images, dict) and images.keys() == keys, "missing mapped case")
    one = b"".join(raw[j : j + 2] for j in range(0, len(raw), 2 * PARTITIONS))
    require(one != stock, "no distinguishing observation")
    copies = set()
    for key, value in images.items():
        require(
            isinstance(value, dict)
            and value.keys() == {"copy", "shared", "separate"}
            and re.fullmatch("[0-9a-f]{64}", value["copy"])
            and value["copy"] not in copies,
            "mapped copy identity",
        )
        copies.add(value["copy"])
        previous = key.startswith(("previous-", "gccprevious-"))
        expect = one if previous else stock
        require(
            value["shared"] == stock.hex() and value["separate"] == expect.hex(),
            f"unexpected mapped results for {key}",
        )


def receipt(revision, hardware, stock, raw, images):
    return {
        "revision": revision,
        "program": sha256(Path(__file__).read_bytes()).hexdigest(),
        "environment": plan.FIXTURE_SHA,
        "wheel": plan.WHEEL,
        "hardware": hardware,
        "stock": stock.hex(),
        "mappings": images,
        "responses": base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii"),
    }


def verify(data):
    plan.fixture()
    require(
        isinstance(data, dict)
        and set(data)
        == {
            "revision",
            "program",
            "environment",
            "wheel",
            "hardware",
            "stock",
            "mappings",
            "responses",
        },
        "archive schema",
    )
    require(re.fullmatch("[0-9a-f]{40}", data["revision"]), "source revision")
    require(
        data["program"] == sha256(Path(__file__).read_bytes()).hexdigest(),
        "changed reader or acquisition",
    )
    require(
        data["environment"] == plan.FIXTURE_SHA
        and data["wheel"] == plan.WHEEL
        and paired.checksum(data["hardware"]) == paired.HARDWARE,
        "experiment identity",
    )
    require(re.fullmatch("[0-9a-f]{20}", data["stock"]), "stock observation")
    with gzip.GzipFile(
        fileobj=BytesIO(base64.b64decode(data["responses"], validate=True)), mode="rb"
    ) as stream:
        stock = bytes.fromhex(data["stock"])
        raw = stream.read(10 * PARTITIONS + 1)
    check(stock, raw)
    check_mappings(data["mappings"], stock, raw)


def save():
    require(not command("jj", "diff", "--summary"), "acquire on clean study revision")
    revision = command("jj", "log", "-r", "@-", "--no-graph", "-T", "commit_id")
    os.sched_setaffinity(0, {11})
    hardware = activity_check.check_machine(11)
    stock, raw = native()
    data = receipt(revision, hardware, stock, raw, extensions())
    verify(data)
    require(
        not command("jj", "diff", "--summary")
        and revision
        == command("jj", "log", "-r", "@-", "--no-graph", "-T", "commit_id"),
        "study revision changed during acquisition",
    )
    with ARCHIVE.open("x") as stream:
        stream.write(json.dumps(data, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    if parser.parse_args().save:
        save()
    verify(json.loads(ARCHIVE.read_bytes(), object_pairs_hook=unique_fields))
    print(
        f"Stock SciPy: 1 image isolates 15+1, 4 images decode all {PARTITIONS} partitions of {N} rows"
    )
    print(
        "Two mappings of one file changed the response in 12 earlier patch copies and 0 of 33 other copies"
    )


if __name__ == "__main__":
    main()
