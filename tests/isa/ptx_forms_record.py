"""Keep the run of ptx_forms.py on an NVIDIA GPU, and compare it with the test of today.

  python3 -B tests/isa/ptx_forms_record.py                      check the record
  python3 -B tests/isa/ptx_forms_record.py DIR                  and DIR/expected.bin, which PtxForms.lean
                                                                writes from DIR/forms.list
  python3 -B tests/isa/ptx_forms_record.py --write LOG PLANTED  the logs of the two runs

The GPU compared its results with the words that the Lean semantics gave, and printed the hashes of
the PTX and of these words. The check makes the tests again and compares the hashes. Without DIR it does
not look at the semantics in AsIf/GPU/PTX64 as it is now. It also fails if a test had a wrong result,
if the second run did not name each planted wrong word, or if a corrupted copy of the record passes.
It needs no GPU.
"""

import copy
import hashlib
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/isa"))
from ptx_forms import make

RECORD = ROOT / "tests/isa/ptx-forms-t4.json"
SCRIPT = "tests/isa/ptx_forms.py"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rows(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()]


def verify(record, now):
    """Fail unless the runs in the record are runs of the tests `now`."""
    if record["script"] != now["script"]:
        raise ValueError(f"{SCRIPT} is not the one that ran")
    for name in ("run", "planted"):
        [device, compiled, *found, last] = record[name]
        if device["ptx"] != now["ptx"]:
            raise ValueError("the PTX of the tests is not the one that ran")
        if not compiled.get("cubin") or compiled["warnings"]:
            raise ValueError("ptxas did not take the tests")
        want = [t["name"] for t in now["tests"][::40]] if name == "planted" else []
        if [r["test"] for r in found] != want or any(r["wrong"] != 1 for r in found):
            raise ValueError(f"wrong results in {name}: {[r['test'] for r in found]}")
        total = {
            "tests": len(now["tests"]),
            "rows": now["rows"],
            "wrong_tests": len(want),
        }
        if last != {**total, "done": True}:
            raise ValueError(f"{name} is not complete")
    [first, second] = record["run"][0], record["planted"][0]
    if first["expected"] == second["expected"]:
        raise ValueError("nothing was planted")
    if now["expected"] not in (None, first["expected"]):
        raise ValueError(
            "the Lean semantics gives other words than those that the GPU confirmed"
        )


def corrupted(record):
    """Wrong copies of the record."""
    for path, value in (
        (("script",), "0" * 64),
        (("run", 0, "ptx"), "0" * 64),
        (("run", -1, "wrong_tests"), 1),
        (("run", -1, "rows"), record["run"][-1]["rows"] - 1),
        (("planted", 2, "wrong"), 2),
        (("planted", 0, "expected"), record["run"][0]["expected"]),
    ):
        bad = copy.deepcopy(record)
        place = bad
        for key in path[:-1]:
            place = place[key]
        place[path[-1]] = value
        yield path, bad
    bad = copy.deepcopy(record)
    del bad["planted"][4]
    yield "a planted defect that the GPU did not see", bad
    bad = copy.deepcopy(record)
    bad["run"].insert(2, record["planted"][2])
    yield "a wrong test", bad


def rejects(record, now):
    try:
        verify(record, now)
    except ValueError:
        return True
    return False


def main():
    args = sys.argv[1:]
    with tempfile.TemporaryDirectory() as folder:
        make(Path(folder))
        tests = json.loads((Path(folder) / "forms.json").read_text())
        lists = (Path(folder) / "forms.list").read_bytes()
        now = {
            "script": sha((ROOT / SCRIPT).read_bytes()),
            "ptx": sha((Path(folder) / "forms.ptx").read_bytes()),
            "tests": tests,
            "rows": sum(
                len(a) * len(b) * len(c) for a, b, c in (t["lists"] for t in tests)
            ),
            "expected": None,
        }
    if args[:1] == ["--write"]:
        record = {
            "script": now["script"],
            "run": rows(args[1]),
            "planted": rows(args[2]),
        }
        verify(record, now)
        RECORD.write_text(json.dumps(record, indent=1) + "\n")
        return
    record = json.loads(RECORD.read_text())
    if args:
        if (Path(args[0]) / "forms.list").read_bytes() != lists:
            sys.exit(
                f"{args[0]}/forms.list is not that of today's test: run `ptx_forms.py make`"
            )
        now["expected"] = sha((Path(args[0]) / "expected.bin").read_bytes())
    verify(record, now)
    count = 0
    for name, bad in corrupted(record):
        if not rejects(bad, now):
            sys.exit(f"the check takes a corrupted record: {name}")
        count += 1
    if args:
        if not rejects(record, {**now, "expected": "0" * 64}):
            sys.exit("the check does not look at the words of the Lean semantics")
        count += 1
    gpu = record["run"][0]
    print(
        f"{len(tests)} tests, {now['rows']} rows: no wrong word on {gpu['device']} ({gpu['arch']})"
    )
    print(
        "the words are those of the Lean semantics now"
        if args
        else "expected.bin was not compared"
    )
    print(f"{count} of {count} corrupted records are rejected")


if __name__ == "__main__":
    main()
