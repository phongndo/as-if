"""The plan, the drivers and the reader of the audit's losses agree, and the reader refuses a changed record."""

import contextlib
import copy
import csv
import io
import json
import random
import shutil
import statistics
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import audit_losses as driver
import audit_losses_evidence as reader
import record
from audit_losses import CALLS, PARTS, TABLES, plan
from pandas_corr_cells import new_code, title
from trial import digest

EVIDENCE = Path(__file__).with_name("evidence")
REVISION = "a" * 40
SLOW = {("corr-2520x20-front17", "stock"), (CALLS[0], "register")}


def timed(key, slow):
    """The statistics and the CSV file of a comparison. If slow, the new arm takes 1.25 times as long."""
    seed = int(key.rpartition("-s")[2])
    base, new = key.rpartition("-s")[0].split("-vs-")
    names = base.rpartition("-")[2], new
    rng, rows = random.Random(f"{seed}:{key}"), []
    for block in range(30):
        order = [0, 1]
        rng.shuffle(order)
        old = 4000 + block
        times = old, old * 5 // 4 if slow else old // 2
        fields = block, *times, "0" * 64, "0" * 64, names[order[0]], 4
        rows.append(dict(zip(record.HEADER, map(str, fields), strict=True)))
    stats = record.summarize(rows) | {
        "input_sha256": "1" * 64,
        "output_sha256": "0" * 64,
        "seed": seed,
        "units": 10,
        "repetitions": 4,
    }
    for arm in ("baseline", "candidate"):
        middle = statistics.median(int(r[f"{arm}_ns"]) for r in rows)
        stats[f"{arm}_ns_per_unit"] = middle / 4 / 10
    file = io.StringIO(newline="")
    table = csv.DictWriter(file, record.HEADER)
    table.writeheader()
    table.writerows(rows)
    return stats, file.getvalue().encode()


def write(path, files):
    with tarfile.open(path, "w:gz") as tar:
        for name, data in files.items():
            item = tarfile.TarInfo(name)
            item.size = len(data)
            tar.addfile(item, io.BytesIO(data))


def made_up(suite, cpu):
    """The files of a session with the host, the build and the versions of the study."""
    study = []
    with tarfile.open(EVIDENCE / reader.STUDY[suite].replace("-11.", f"-{cpu}.")) as t:
        for item in t:
            if item.name.endswith("/manifest.json"):
                member = t.extractfile(item)
                if member is None:
                    raise ValueError(f"unreadable study manifest {item.name}")
                with member:
                    study.append(json.load(member))
    library = {Path(p).name: (p, e) for m in study for p, e in m["libraries"].items()}
    files = {"rejected.json": b"[]"}
    for part in range(PARTS[suite]):
        names = [f"{name}-s{seed}.so" for name, seed in reader.libraries(suite, part)]
        m = study[0] | {
            "revision": REVISION,
            "programs": driver.programs(suite),
            "libraries": dict(library[name] for name in names),
            "controls": [],
            "memory": reader.accumulate_evidence.MEMORY,
            "runs": {},
        }
        for key, name, base, _ in reader.schedule(suite, part):
            m["runs"][key], files[f"{part}/{key}.csv"] = timed(
                key, (name, base) in SLOW
            )
            if suite == "accumulate":
                arms = reader.accumulate_evidence.split(key)[2]
                m["runs"][key]["faults"] = {arm: [0] * 30 for arm in arms}
        files[f"{part}/manifest.json"] = json.dumps(m).encode()
    return files


class Plan(unittest.TestCase):
    def test_small(self):
        self.assertEqual((len(set(TABLES)), len(set(CALLS))), (12, 12))
        for suite, count in PARTS.items():
            whole = [k for i in range(count) for k, *_ in reader.schedule(suite, i)]
            self.assertEqual(len(whole), 12 * 2 * reader.CELLS)
            self.assertEqual(len(set(whole)), len(whole))
            self.assertEqual([plan(suite, i)[0] for i in range(count)], plan(suite))

    def test_every_table_is_wide_enough_for_the_new_functions(self):
        for _, cells in plan("corr"):
            for cell in cells:
                self.assertTrue(new_code(cell), title(cell))

    def test_short_columns(self):
        for mask, want in {
            "front3": ([0, 1, 2], [3]),
            "back3": ([3, 2, 1], [0]),
            "mixed3": ([2, 0, 3], [1]),
        }.items():
            self.assertEqual(driver.order(4, mask, [2, 0, 3, 1]), want)
        for rows, columns, mask in TABLES:
            short, others = driver.order(columns, mask, list(range(columns)))
            self.assertEqual(sorted(short + others), list(range(columns)))
            self.assertTrue(short and others)
            self.assertLess(max(rows // 50, 5) + len(short), rows)

    def test_the_drivers_get_the_cells(self):
        for suite, name in (("corr", "pandas_corr"), ("accumulate", "accumulate")):
            study = mock.MagicMock()
            with (
                mock.patch.dict(sys.modules, {name: study}),
                mock.patch.object(sys, "argv", ["audit_losses.py", suite, "--check"]),
            ):
                driver.main()
                study.main.assert_called_once_with()
                first = () if suite == "corr" else (suite,)
                self.assertEqual(study.plan(*first, 0), plan(suite, 0))
                self.assertEqual(sys.argv, ["audit_losses.py", *first, "--check"])


class Verdict(unittest.TestCase):
    def test_words_of_the_plan(self):
        for lost, want in (
            ((0, 0), ""),
            ((1, 0), "single run below 0.95"),
            ((1, 1), "single run below 0.95"),
            ((2, 0), "loses in one session"),
            ((1, 6), "loses in one session"),
            ((2, 2), "LOSES"),
        ):
            rows = [
                {"median_speedup": 0.949 if i < n else 0.95}
                for n in lost
                for i in range(6)
            ]
            self.assertEqual(reader.judge(rows), want, lost)


class Record(unittest.TestCase):
    """The reader on made-up sessions, and on the same with one change each."""

    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.root = Path(folder.name) / "evidence"
        cls.root.mkdir()
        cls.files, cls.study, cls.found = {}, {}, {}
        for suite in PARTS:
            shutil.copy(EVIDENCE / reader.STUDY[suite], cls.root)
            for cpu in reader.CPUS:
                name = f"audit-losses-{suite}-{cpu}.tar.gz"
                cls.files[name] = made_up(suite, cpu)
                write(cls.root / name, cls.files[name])
        cls.inventory()
        for suite in PARTS:
            cls.study[suite] = reader.studied(suite, cls.root)
            cls.found[suite] = list(reader.sessions(suite, cls.root))

    @classmethod
    def inventory(cls):
        lines = [f"{digest(p.read_bytes())}  {p.name}\n" for p in cls.root.iterdir()]
        (cls.root.parent / "archives.sha256").write_text("".join(lines))

    def test_the_whole_reader(self):
        text = io.StringIO()
        with (
            mock.patch.object(sys, "argv", ["reader", "--root", str(self.root)]),
            mock.patch.object(reader, "REVISION", REVISION),
            contextlib.redirect_stdout(text),
        ):
            reader.main()
        found = text.getvalue()
        lost = {tuple(x.split()[:2]) for x in found.splitlines() if "LOSES" in x}
        self.assertEqual(lost, SLOW)
        self.assertEqual(found.count("1 of 24 comparisons lose in both sessions"), 2)

    def test_a_changed_file(self):
        """One time, one summary or a whole part, in an archive that is listed or not."""

        def time(files):
            name = next(n for n in files if n.endswith(".csv"))
            files[name] = files[name].replace(b"4007", b"9007")

        def summary(files):
            m = json.loads(files["1/manifest.json"])
            next(iter(m["runs"].values()))["median_speedup"] = 1.0
            files["1/manifest.json"] = json.dumps(m).encode()

        def part(files):
            for name in [n for n in files if n.startswith("0/")]:
                del files[name]

        for name, files in self.files.items():
            suite, path = name.split("-")[2], self.root / name
            old = path.read_bytes()
            for change in time, summary, part:
                spoiled = dict(files)
                change(spoiled)
                write(path, spoiled)
                with self.subTest(change.__name__, name=name):
                    with self.assertRaisesRegex(ValueError, "inventory"):
                        list(reader.sessions(suite, self.root))
                    self.inventory()
                    with self.assertRaisesRegex(ValueError, "time|median|missing"):
                        list(reader.sessions(suite, self.root))
                path.write_bytes(old)
                self.inventory()

        # A reference must match its digest. Even a newly listed study must
        # describe one build, regardless of which manifest appears last.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder) / "evidence"
            root.mkdir()
            path = root / reader.STUDY["corr"]
            inventory = root.parent / "archives.sha256"

            def manifest(sha="a", address=1):
                return json.dumps(
                    {
                        "artifacts": {"a.so": sha * 64},
                        "packages": {},
                        "libraries": {"corr-pass-s11.so": {"text": f"{address} 4 t f"}},
                    }
                ).encode()

            for other, why in (
                (manifest(sha="b"), "study parts differ in build"),
                (manifest(address=2), "corr-pass differs in study"),
            ):
                files = {
                    "0/manifest.json": manifest(),
                    "1/manifest.json": other,
                    "rejected.json": b"[]",
                }
                write(path, files)
                inventory.write_text(f"{'0' * 64}  {path.name}\n")
                with self.assertRaisesRegex(ValueError, "inventory"):
                    reader.studied("corr", root)
                inventory.write_text(f"{digest(path.read_bytes())}  {path.name}\n")
                with self.assertRaisesRegex(ValueError, why):
                    reader.studied("corr", root)

    def refuses(self, suite, change, why):
        found = copy.deepcopy(self.found[suite])
        change(found[1][1][1])
        with (
            self.subTest(change.__name__, suite=suite),
            self.assertRaisesRegex(ValueError, why),
        ):
            reader.read(suite, found, REVISION, self.study[suite])

    def test_a_changed_manifest(self):
        def revision(m):
            m["revision"] = "b" * 40

        def rehearsal(m):
            m["exploratory"] = True

        def program(m):
            m["programs"]["audit_losses.py"] = "2" * 64

        def data(m):
            next(iter(m["runs"].values()))["input_sha256"] = "3" * 64

        def order(m):
            first = next(iter(m["runs"]))
            m["runs"][first] = m["runs"].pop(first)

        def exchanged(m):
            one, *_, other = m["libraries"].values()
            one["sha256"], other["sha256"] = other["sha256"], one["sha256"]

        def dropped(m):
            m["libraries"].popitem()

        def versions(m):
            stamp = m["packages"] if "packages" in m else m["python"]
            stamp.clear()

        for suite in PARTS:
            for change, why in (
                (revision, "wrong revision"),
                (rehearsal, "wrong session"),
                (program, "other programs"),
                (data, "outputs"),
                (order, "runs or order"),
                (exchanged, "not that of the build"),
                (dropped, "libraries of the part"),
                (versions, "other versions"),
            ):
                self.refuses(suite, change, why)

        def code(m):
            """One function of the new module at another address."""
            for path, entry in m["libraries"].items():
                if "corr-pass" in path:
                    entry["text"] = entry["text"].replace(" t ", "0 t ", 1)

        def controls(m):
            m["controls"] = ["corr-500x40-front28"]

        def faults(m):
            for blocks in next(iter(m["runs"].values()))["faults"].values():
                blocks[:4] = [65] * 4

        def waited(m):
            m["workers"]["wait_ns"] = m["workers"]["elapsed_ns"]

        self.refuses("corr", code, "other code symbols")
        build, _ = self.study["corr"]
        with self.assertRaisesRegex(ValueError, "other code symbols"):
            reader.read("corr", self.found["corr"], REVISION, (build, {}))
        self.refuses("corr", controls, "never reached")
        self.refuses("accumulate", faults, "page faults")
        self.refuses("accumulate", waited, "waited for the CPU")

    def test_another_build(self):
        """All parts agree on it, and it holds what was timed. It is not the study's."""
        for suite, name in (("corr", "algos-stock"), ("accumulate", "numpy-both")):
            found = copy.deepcopy(self.found[suite])
            for m in (m for _, parts, _ in found for m in parts):
                build = m["artifacts"] if suite == "corr" else m["build"]
                path = next(p for p in build if p.endswith(f"{name}.so"))
                build[path] = "4" * 64
                for p, entry in m["libraries"].items():
                    if Path(p).name.startswith(f"{name}-s"):
                        entry["sha256"] = "4" * 64
            with self.assertRaisesRegex(ValueError, "not the build of the study"):
                reader.read(suite, found, REVISION, self.study[suite])


if __name__ == "__main__":
    unittest.main()
