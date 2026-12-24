"""Keep the runs of the binary32 images on all inputs, and check that they are about the images of today.

  python3 -B tests/isa/image32_record.py --arch x86|arm64       check the record, and build that image
  python3 -B tests/isa/image32_record.py --write ARCH DEVICE LINKER START END LOG [START END LOG ...]

The runs are those of `tests/isa/image64_test.py sweep`. It calls each of the 101 functions of a library
on all 2^32 inputs and prints a digest of the results, which tests/isa/image32.c describes. The run on
x86 has five parts, since the machine is shared. When the time of a part was over, the function that was
not finished went into the next one. The check
repeats no run. It fails unless

- the library that it builds has the sha256 of the one that ran, with the same flags;
- the program that made the digests is the one that ran;
- each image has one row for each of the 101 functions, without a wrong result;
- 100 digests are those that tests/oracle/evidence/ports-full.json has for the x86-64 build that the
  interval oracle checked, and that build had the same math_core_cr.h as today;
- sincosf, which that file does not have, was compared with sinf and cosf of the same image, and these
  two are right;
- a library with one wrong bit in a table gave another digest in each part of a run;
- each wrong copy of the record is refused, such as one with a changed digest.

A host builds only one of the two images: x86 needs Linux and arm64 a Mac. Without `--arch` the check
builds none and says so.
"""

import argparse
import copy
import hashlib
import json
import re
import sys
import tempfile
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import image64

RECORD = ROOT / "tests/isa/math32-image.json"
ORACLE = ROOT / "tests/oracle/evidence/ports-full.json"
PROGRAM = ("tests/isa/image32.c", "tests/sweep_threads.h")
ROW = re.compile(r"(\w+) inputs=4294967296 wrong=(\d+) digest=([0-9a-f]{16})")
PLANTED = "with a wrong table: "
# The function without a digest, and the ones that it is compared with.
COMPARED = {"sincosf": ["sinf", "cosf"]}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def words(target):
    return [str(flag) for flag in target.flags]


def archived():
    """The digests of the build that the interval oracle checked."""
    record = json.loads(ORACLE.read_text())["x86-64"]
    source = str(image64.WIDTHS[32].headers)
    if record["sources"][source] != sha(ROOT / source):
        raise ValueError(f"the oracle checked another {source}")
    rows = [re.fullmatch(r"(\w+) .* scalar=(\w+)", row) for row in record["results"]]
    return {image64.sure(row)[1]: image64.sure(row)[2] for row in rows}


def verify(record, wanted):
    """Fail unless the runs in the record are complete and right."""
    if record["program"] != {path: sha(ROOT / path) for path in PROGRAM}:
        raise ValueError("the program that made the digests is not the one that ran")
    if record["compared"] != COMPARED or set(COMPARED) & set(wanted):
        raise ValueError("another function has no digest")
    if set(record["images"]) != set(image64.ARCHES):
        raise ValueError("not one entry for each image")
    names = {
        name[6:-3]
        for name in image64.boundary(image64.Target("x86", 32))
        if name.startswith("as_if_")
    }
    if names != set(wanted) | set(COMPARED):
        raise ValueError("the image has other functions than the archive")
    for arch, image in record["images"].items():
        if image["flags"] != words(image64.Target(arch, 32)):
            raise ValueError(f"{arch}: other flags")
        found = {}
        for part in image["parts"]:
            if datetime.fromisoformat(part["start"]) >= datetime.fromisoformat(
                part["end"]
            ):
                raise ValueError(f"{arch}: a part ends before it starts")
            planted = ROW.fullmatch(part["planted"])
            if not planted or planted[3] == wanted[planted[1]]:
                raise ValueError(f"{arch}: a wrong table was not found")
            for row in part["results"]:
                match = ROW.fullmatch(row)
                if not match or int(match[2]):
                    raise ValueError(f"{arch}: a wrong result: {row}")
                if match[1] in found:
                    raise ValueError(f"{arch}: {match[1]} twice")
                found[match[1]] = match[3]
        # The program prints zeros where it compares.
        if found != wanted | dict.fromkeys(COMPARED, "0" * 16):
            other = {n for n in names if found.get(n) != wanted.get(n, "0" * 16)}
            raise ValueError(f"{arch}: no digest or a wrong one: {sorted(other)}")


def corrupted(record):
    """Wrong copies of the record."""

    def changed(*path, value):
        bad = copy.deepcopy(record)
        place = bad
        for key in path[:-1]:
            place = place[key]
        assert place[path[-1]] != value
        place[path[-1]] = value
        return bad

    yield "another program", changed("program", PROGRAM[0], value="0" * 64)
    yield "nothing compared", changed("compared", value={})
    for arch, image in record["images"].items():
        first = ("images", arch, "parts", 0)
        rows = image["parts"][0]["results"]
        digit = "1" if rows[0][-1] == "0" else "0"
        yield (
            f"{arch}: a changed digest",
            changed(*first, "results", 0, value=rows[0][:-1] + digit),
        )
        yield (
            f"{arch}: a wrong result",
            changed(*first, "results", 0, value=rows[0].replace("wrong=0", "wrong=1")),
        )
        yield f"{arch}: a function less", changed(*first, "results", value=rows[1:])
        yield (
            f"{arch}: a function twice",
            changed(*first, "results", value=[*rows, rows[0]]),
        )
        yield f"{arch}: no planted defect", changed(*first, "planted", value=rows[0])
        yield f"{arch}: another flag", changed(*first[:2], "flags", value=["-O3"])
        last = image["parts"][-1]["results"]
        assert last[-1].startswith("sincosf ")
        yield (
            f"{arch}: a sincosf that differs",
            changed(
                *first[:3], -1, "results", -1, value=last[-1].replace("=0 ", "=1 ")
            ),
        )


def same_library(record, target, library):
    """Fail unless this library is the one that ran."""
    digest = sha(library)
    if digest != record["images"][target.arch]["sha256"]:
        raise ValueError(f"{target}: the library that ran is not this one, {digest}")


def refused(what, action):
    try:
        action()
    except ValueError:
        return
    sys.exit(f"NOT refused: {what}")


def write(arch, device, linker, parts):
    """Put the logs of one image into the record."""
    record: dict = {"images": {}}
    if RECORD.exists():
        record = json.loads(RECORD.read_text())
    target = image64.Target(arch, 32)
    found, libraries = [], set()
    for start, end, log in zip(parts[::3], parts[1::3], parts[2::3], strict=True):
        lines = [line.strip() for line in Path(log).read_text().splitlines()]
        head = [line for line in lines if line.startswith(f"{target}: ")]
        libraries.add(image64.sure(re.search(r"[0-9a-f]{64}$", head[0]))[0])
        planted = [line for line in lines if line.startswith(PLANTED)]
        results = [line for line in lines if ROW.fullmatch(line)]
        found.append(
            {
                "start": start,
                "end": end,
                "planted": planted[0].removeprefix(PLANTED),
                "results": results,
            }
        )
    [library] = libraries
    record["what"] = (
        "Each function of each image ran on all 2^32 inputs on the device. A digest is"
        " of all results, with quiet NaNs counted as one. sincosf has no digest: its two"
        " results were compared with those of sinf and cosf in the same image."
    )
    record["program"] = {path: sha(ROOT / path) for path in PROGRAM}
    record["compared"] = COMPARED
    record["images"][arch] = {
        "library": target.library,
        "sha256": library,
        "compiler": f"clang {image64.CLANG}",
        "flags": words(target),
        "linker": linker,
        "device": device,
        "parts": found,
    }
    RECORD.write_text(json.dumps(record, indent=1) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--arch", choices=sorted(image64.ARCHES))
    parser.add_argument("--library", type=Path, help="this library and no new build")
    parser.add_argument("--write", nargs="+")
    options = parser.parse_args()
    if options.write:
        arch, device, linker, *parts = options.write
        return write(arch, device, linker, parts)
    record, wanted = json.loads(RECORD.read_text()), archived()
    verify(record, wanted)
    bad = dict(corrupted(record))
    for what, one in bad.items():
        refused(what, lambda one=one: verify(one, wanted))
    built = "NO image built"
    if options.arch:
        target = image64.Target(options.arch, 32)
        with tempfile.TemporaryDirectory() as scratch:
            library = options.library or image64.make(target, Path(scratch)).path
            same_library(record, target, library)
            other = Path(scratch) / "other"
            other.write_bytes(library.read_bytes()[:-1] + b"?")
            refused("another library", lambda: same_library(record, target, other))
        given = "given" if options.library else "new"
        built = f"the {given} library for {options.arch} is the one that ran"
    print(
        f"binary32 images: {len(wanted)} digests and sincosf in {len(record['images'])}"
        f" runs on all inputs, {len(bad)} wrong records refused, {built}"
    )


if __name__ == "__main__":
    main()
