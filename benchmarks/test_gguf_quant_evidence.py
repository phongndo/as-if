import contextlib
import copy
import csv
import io
import json
import tarfile
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

import gguf_quant_evidence as evidence
import gguf_quant_time as driver
from gguf_quant_time import (  # fmt: skip
    ARMS,
    CELLS,
    CONTROL,
    IQ_ARMS,
    IQ_CELLS,
    MATRIX,
    MODEL,
    NEW,
    ORDERS,
    PARTS,
    PRIMARY,
    SEEDS,
    STOCK,
    baseline,
    inputs_of,
    plan,
    programs_of,
    signature,
)
from llama_batch_time import PLACES
from trial import team_activity

gguf_quant = driver.gguf_quant  # benchmarks/gguf_quant is a folder
gguf_quant_iq = driver.gguf_quant_iq
SECONDS = {arm: 7.0 / (i + 1) for i, arm in enumerate(ARMS)}
IQ_SECONDS = {arm: 7.0 / (i + 1) for i, arm in enumerate(IQ_ARMS)}


def part(cell, i, seconds=60):
    """A part as the driver writes it, on a quiet host, with stock 2 times slower than the patch."""
    cpus, controller = PLACES[CELLS[cell][1]]
    others = [n + 16 for n in cpus]
    ticks = {f"cpu{n}": [100 * seconds, 100 * seconds - 100 if n in cpus else seconds // 3] for n in range(32)}  # fmt: skip
    load = team_activity(ticks, cpus, others) | {"elapsed_ns": seconds * 10**9, "wait_ns": 0}  # fmt: skip
    load = {k: float(v) if k in ("foreign", "peak", "sibling") else v for k, v in load.items()}  # fmt: skip
    iq = cell in IQ_CELLS
    programs = {name: f"{i:064x}" for i, name in enumerate(programs_of(cell))}
    built = {f"{name}/llama-quantize": sha for name, sha in programs.items()}
    if iq:  # as iq/build.sh does
        built |= {f"built-{cc}.txt": "c" * 64 for cc in gguf_quant.COMPILERS}
    manifest = {
        "status": "complete", "exploratory": False, "changes": "", "revision": "0" * 40, "schedstat": "thread-self",
        "utc_start": "2026-12-22T10:00:00Z", "utc_end": f"2026-12-22T10:{seconds // 60:02}:{seconds % 60:02}Z",
        "team_cpus": cpus, "team_siblings": others, "controller_cpu": controller,
        "observed_cpus": list(ticks), "cpu_ticks_total_busy": ticks, "windows": [load], "activity": load,
        "libraries": {f"build/gguf-quant/{name}/llama-quantize": {"sha256": sha, "text": ""} for name, sha in programs.items()},
        "artifacts": gguf_quant.sources(release=not iq) | (gguf_quant_iq.sources() if iq else {}) | built,
        "runs": {cell: {"output_sha256": "a" * 64}}, "cell": cell, "part": i, "plan": signature(cell, i),
        "model_sha256": inputs_of(cell)[0][1], "matrix_sha256": MATRIX[1], "inputs_read_again": 0,
    }  # fmt: skip
    if cell == CONTROL and i == 0:
        manifest["control_sha256"] = "a" * 64
    rows = [
        {"block": b, "seed": s, "link": o, "arm": arm, "ns": int((IQ_SECONDS if iq else SECONDS)[arm] * 1e9), "cpu_ns": 1, "sha256": "a" * 64}
        for b, s, o, arms in plan(cell, i) for arm in arms
    ]  # fmt: skip
    return copy.deepcopy(manifest), rows


def pack(found, path, **more):
    """Write an archive of these parts."""
    files = {"rejected.json": b"[]"} | more
    for i, (m, rows) in enumerate(found):
        text = io.StringIO()
        w = csv.DictWriter(text, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
        files[f"{i}/manifest.json"] = json.dumps(m).encode()
        files[f"{i}/{m['cell']}.csv"] = text.getvalue().encode()
    with tarfile.open(path, "w:gz") as tar:
        for name, data in files.items():
            item = tarfile.TarInfo(name)
            item.size = len(data)
            tar.addfile(item, io.BytesIO(data))


class Parts(unittest.TestCase):
    CELL = "q5_k_m"

    def read(self, found, **more):
        """The reader's answer for an archive of these parts."""
        with tempfile.TemporaryDirectory() as t:
            path = Path(t, "all.tar.gz")
            pack(found, path, **more)
            return evidence.read(self.CELL, path)

    def parts(self):
        return [part(self.CELL, i) for i in range(PARTS[self.CELL])]

    def refused(self, found, why):
        with self.assertRaisesRegex(ValueError, why):
            self.read(found)

    def test_complete(self):
        found = self.read(self.parts())
        new = found["results"][NEW]
        self.assertEqual((new["blocks"], new["median_speedup"]), (30, 2))
        self.assertEqual((found["sha"], found["excluded"]), ("a" * 64, 0))
        self.assertEqual(found["ns"], 60 * 10**9 * PARTS[self.CELL])

    def test_every_cell(self):
        for cell in CELLS:
            with self.subTest(cell):
                self.CELL = cell
                results = self.read(self.parts())["results"]
                self.assertEqual(set(results), set(CELLS[cell][2]))
                self.assertTrue(all(r["blocks"] == 30 for arm, r in results.items() if arm != baseline(cell)))  # fmt: skip

    def test_pooled_rule(self):
        def refused(change, why):
            rows = [{k: str(v) for k, v in r.items()} for _, part in self.parts() for r in part]  # fmt: skip
            self.assertEqual(evidence.pooled(self.CELL, rows)[NEW]["blocks"], 30)
            change(rows)
            with self.assertRaisesRegex(ValueError, why):
                evidence.pooled(self.CELL, rows)

        refused(lambda rows: rows.pop(), "missing")
        refused(lambda rows: rows.__delitem__(slice(8, 10)), "missing")
        refused(lambda rows: rows.extend(rows[8:10]), "twice")
        refused(
            lambda rows: rows[8].update(seed="11" if rows[8]["seed"] != "11" else "29"),
            "seeds",
        )
        refused(lambda rows: rows[8].update(sha256="b" * 64), "files differ")

    def test_link_orders(self):
        self.CELL = PRIMARY[0]
        rows = [{k: str(v) for k, v in r.items()} for _, part in self.parts() for r in part]  # fmt: skip
        for r in rows:  # the second order makes the patch slower
            if r["arm"] == NEW and r["link"] == ORDERS[1]:
                r["ns"] = str(int(r["ns"]) * 5 // 4)
        first, second = evidence.pooled(self.CELL, rows)[NEW]["orders"]
        self.assertAlmostEqual(first, 2, 6)
        self.assertAlmostEqual(second, 1.6, 6)
        # One order only, and fifteen pairs in each order but not five for each seed
        for second in (set(), {("11", b) for b in range(30)} | {("29", b) for b in range(15)}):  # fmt: skip
            bad = [r | {"link": ORDERS[(r["seed"], int(r["block"])) in second]} for r in rows]  # fmt: skip
            with self.assertRaisesRegex(ValueError, "link orders"):
                evidence.pooled(self.CELL, bad)
        # The other cells have one order
        self.CELL = "q5_k_m"
        rows = [{k: str(v) for k, v in r.items()} for _, part in self.parts() for r in part]  # fmt: skip
        rows[0]["link"] = rows[1]["link"] = ORDERS[1]
        with self.assertRaisesRegex(ValueError, "link orders"):
            evidence.pooled(self.CELL, rows)

    def test_missing_pair(self):
        found = self.parts()
        self.refused(found[:-1], "parts")
        for drop in (slice(0, 1), slice(0, 2)):  # one run, one pair
            found = self.parts()
            del found[3][1][drop]
            self.refused(found, "blocks or their order")

    def test_doubled_pair(self):
        found = self.parts()
        found[3][1].extend(found[3][1][:2])
        self.refused(found, "blocks or their order")
        found = self.parts()
        found[3] = found[4]
        self.refused(found, "parts")
        # Also if the copy claims to be the other part
        found[3] = (found[4][0] | {"part": 3, "plan": signature(self.CELL, 3)}, found[4][1])  # fmt: skip
        self.refused(found, "blocks or their order")

    def test_another_build(self):
        name = f"{NEW}/llama-quantize"

        def rebuilt(m):
            m["libraries"][f"build/gguf-quant/{name}"]["sha256"] = "b" * 64
            m["artifacts"][name] = "b" * 64

        for change in (
            rebuilt,
            lambda m: m["libraries"].popitem(),
            lambda m: m.update(revision="1" * 40),
            lambda m: m["artifacts"].update({"src/lanes/ggml-quants.c": "b" * 64}),
        ):
            found = self.parts()
            change(found[-1][0])
            self.refused(found, "differ in their build")

    def test_stale_build(self):
        # In every part alike, so only a comparison with the stamp and with the committed files can see it
        name = f"{NEW}/llama-quantize"
        for change, why in (
            (lambda m: m["libraries"][f"build/gguf-quant/{name}"].update(sha256="b" * 64), "another program"),
            (lambda m: m["artifacts"].pop(name), "another program"),
            (lambda m: m["artifacts"].update({"lanes.patch": "b" * 64}), "committed sources"),
            (lambda m: m["artifacts"].pop("build.sh"), "committed sources"),
            (lambda m: m["artifacts"].update({"more.patch": "b" * 64}), "committed sources"),
            (lambda m: m["artifacts"].update({"release_build.py": "b" * 64}), "committed sources"),
            (lambda m: m["artifacts"].pop("release_build.py"), "committed sources"),
            # Made by build.sh alone, so with the options of the shell that called it
            (lambda m: [m["artifacts"].pop(p.name) for p in gguf_quant.RELEASE], "not built by release.sh"),
        ):  # fmt: skip
            found = self.parts()
            for m, _ in found:
                change(m)
            with self.subTest(why):
                self.refused(found, why)

    def test_driver_refuses_a_stale_build(self):
        def stamp(built, home):
            """What build.sh and release.sh do at their ends"""
            for cc in gguf_quant.COMPILERS:
                files = [*sorted(home.iterdir()), *sorted(built.glob(f"*-{cc}/*"))]
                lines = [f"{gguf_quant.sha256(f)}  {f.name if f.parent == home else f.relative_to(built)}\n" for f in files]  # fmt: skip
                (built / f"built-{cc}.txt").write_text("".join(lines))

        spoils = {
            "": lambda built, home: None,
            "no .*built-clang": lambda built, home: (built / "built-clang.txt").unlink(),
            "lanes-gcc.* is not the file": lambda built, home: (built / "lanes-gcc/llama-quantize").write_text("old"),
            "a source has changed": lambda built, home: (home / "lanes.patch").write_text("new"),
            "a source has changed ": lambda built, home: (home / "more.patch").write_text("new"),
            "different sources": lambda built, home: (built / "built-gcc.txt").write_text(
                (built / "built-gcc.txt").read_text().replace(gguf_quant.sha256(home / "build.sh"), "b" * 64)),
            "not built by release.sh": lambda built, home: [f.write_text("".join(
                x for x in f.read_text().splitlines(True) if "release" not in x)) for f in built.glob("built-*.txt")],
        }  # fmt: skip
        for why, spoil in spoils.items():
            with tempfile.TemporaryDirectory() as t, self.subTest(why):
                built, home = Path(t, "built"), Path(t, "home")
                home.mkdir()
                for name in ("build.sh", "lanes.patch", "release.sh", "release_build.py"):  # fmt: skip
                    (home / name).write_text(name)
                for arm in ("lanes-gcc", "lanes-clang"):
                    (built / arm).mkdir(parents=True)
                    (built / arm / "llama-quantize").write_text(arm)
                stamp(built, home)
                spoil(built, home)
                with (
                    mock.patch.object(gguf_quant, "SOURCES", home),
                    mock.patch.object(
                        gguf_quant,
                        "RELEASE",
                        (home / "release.sh", home / "release_build.py"),
                    ),
                    mock.patch.object(driver, "BUILD", built),
                    mock.patch.object(driver, "inputs", side_effect=StopIteration),
                    mock.patch("sys.argv", ["x", "--check"]),
                ):
                    # The step after the check is never reached with a stale build
                    if why:
                        self.assertRaisesRegex(ValueError, why.strip(), driver.main)
                    else:
                        self.assertRaises(StopIteration, driver.main)

    def test_inputs_are_in_the_page_cache(self):
        # Never, not at first but after reading, and always in the cache
        with ThreadPoolExecutor(1) as pool, tempfile.TemporaryDirectory() as t:
            path = Path(t, "model")
            path.write_text("model")
            both = [(path.name, driver.sha256(path))] * 2
            with (
                mock.patch.multiple(
                    driver, MODELS=Path(t), MODEL=both[0], MATRIX=both[1]
                ),
                mock.patch.object(driver, "resident") as resident,
            ):
                resident.return_value = 4
                self.assertRaisesRegex(ValueError, "does not stay", driver.warm, pool)
                resident.side_effect = [4, 4, 5, 5, 5, 5]
                self.assertEqual(driver.warm(pool), 2)
                resident.side_effect = [5, 5, 5, 5]
                self.assertEqual(driver.warm(pool), 0)
                path.write_text("other")
                resident.side_effect = [4, 5, 5]
                self.assertRaisesRegex(ValueError, "has changed", driver.warm, pool)

    def test_control_needs_its_proof(self):
        self.CELL = CONTROL
        for change in (
            lambda m: m.pop("control_sha256"),
            lambda m: m.update(control_sha256="b" * 64),
        ):
            found = self.parts()
            change(found[0][0])
            self.refused(found, "nothing shows")

    def test_losses(self):
        def medians(cell, lost):
            """The medians of a session in which the patch is slower in some cells"""
            self.CELL = cell
            rows = [{k: str(v) for k, v in r.items()} for _, part in self.parts() for r in part]  # fmt: skip
            for r in rows:
                if r["arm"] == NEW and (r["link"], int(r["seed"])) in lost:
                    r["ns"] = str(int(SECONDS[STOCK] * 1.1e9))
            return evidence.pooled(cell, rows)[NEW]["cells"]

        first, second = ORDERS
        a, b, c = SEEDS
        one, other = {(first, a)}, {(second, c)}
        for cell, sessions, want in (
            (PRIMARY[0], (set(), set()), ""),
            (PRIMARY[0], (one, set()), "accident"),
            (PRIMARY[0], (one, one), "accident"),  # one in each session
            (PRIMARY[0], (one, other), "accident"),
            (PRIMARY[0], (one | other, set()), "BLOCKS"),  # two in one session
            (PRIMARY[1], (set(), {(second, a), (second, b)}), "BLOCKS"),
            ("q6_k", (one, set()), "accident"),
            ("q6_k", (set(), {(first, b), (first, c)}), "BLOCKS"),
            (CONTROL, (set(), set()), ""),
            (CONTROL, (one | {(first, b)}, one), "control"),
        ):
            found = [medians(cell, lost) for lost in sessions]
            self.assertEqual([len(m) for m in found], [6 if cell in PRIMARY else 3] * 2)
            self.assertEqual(evidence.judge(cell, found), want, (cell, sessions))

    def test_another_file(self):
        found = self.parts()
        found[2][1][0]["sha256"] = "b" * 64
        self.refused(found, "q5_k_m 2: files differ")
        # A part that agrees with itself but not with the others
        found = self.parts()
        found[2][0]["runs"][self.CELL]["output_sha256"] = "b" * 64
        for r in found[2][1]:
            r["sha256"] = "b" * 64
        self.refused(found, "q5_k_m: files differ")

    def test_sessions_do_not_overlap(self):
        first = {"start": "2026-12-22T10:00:00Z", "end": "2026-12-22T11:00:00Z"}
        later = {"start": "2026-12-23T10:00:00Z", "end": "2026-12-23T11:00:00Z"}
        evidence.separate([first], [later])
        for second in ([first], [later, first]):
            with self.assertRaisesRegex(ValueError, "overlap"):
                evidence.separate([first], second)

    def test_sessions_on_two_days(self):
        """The days are those of the host, eight hours behind UTC."""
        for ended, started, good in (
            ("2026-12-25T06:30:00Z", "2026-12-25T13:00:00Z", True),  # 22:30, then 05:00
            ("2026-12-25T06:30:00Z", "2026-12-25T12:30:00Z", True),  # six hours
            ("2026-12-25T06:30:00Z", "2026-12-25T12:29:59Z", False),
            ("2026-12-25T06:30:00Z", "2026-12-25T08:30:00Z", False),  # after midnight
            ("2026-12-24T18:00:00Z", "2026-12-25T07:59:59Z", False),  # one day
            ("2026-12-24T18:00:00Z", "2026-12-24T18:00:00Z", False),
        ):
            first, second = (
                [{"start": ended, "end": ended}],
                [{"start": started, "end": started}],
            )
            with self.subTest(started):
                if good:
                    evidence.separate(first, second)
                else:
                    with self.assertRaisesRegex(ValueError, "two days"):
                        evidence.separate(first, second)

    def test_minutes_of_a_session(self):
        """A rejected part counts like the longest accepted one, and a late cell takes all later ones with it."""
        found = [part(self.CELL, i, 50) for i in range(PARTS[self.CELL])]
        found[3] = part(self.CELL, 3, 58)
        many = [{"part": 1, "try": t, "reason": "competing CPU activity in window: {}"} for t in range(3)]  # fmt: skip
        read = self.read(found, **{"rejected.json": json.dumps(many).encode()})
        self.assertEqual(read["ns"], (50 * (PARTS[self.CELL] - 1) + 58) * 10**9)
        self.assertEqual(read["used"] - read["ns"], 3 * 58 * 10**9)
        minutes = 60 * 10**9
        for one, other, want in (
            ((20, 25), (20, 25), [True, True]),
            ((20, 25), (20, 25.01), [True, False]),
            ((20, 25.01, 0), (1, 1, 1), [True, False, False]),
            ((45.01, 1), (1, 1), [False, False]),
        ):
            sessions = [[{"used": u * minutes} for u in s] for s in (one, other)]
            self.assertEqual(evidence.on_time(sessions), want)

    def test_one_table_in_a_part(self):
        with self.assertRaisesRegex(ValueError, "q5_k_m 1: files"):
            self.read(self.parts(), **{"1/other.csv": b"block"})

    def test_limits_hold_for_each_part(self):
        for change, why in (
            (lambda m: m.update(exploratory=True), "clean"),
            (lambda m: m.update(changes="M a"), "clean"),
            (lambda m: m.update(windows=[]), "windows"),
            (lambda m: m["activity"].update(foreign=0.1), "ticks"),
            (lambda m: m["windows"][0].update(wait_ns=10**9), "waited"),
            (lambda m: m.update(plan="c" * 64), "plan"),
            (lambda m: m.update(model_sha256="c" * 64), "model"),
            (lambda m: m["libraries"].update(x={"text": ""}), "library record"),
            (lambda m: m.update(utc_end="2026-12-22T10:00:10Z"), "duration"),
        ):
            found = self.parts()
            change(found[1][0])
            with self.subTest(why):
                self.refused(found, why)
        found = self.parts()
        found[1][1][0]["ns"] = 61 * 10**9
        self.refused(found, "times")
        found = self.parts()
        found[1][0]["cell"] = "q6_k"  # its rows get another name than the archive says
        self.refused(found, "plan|files")
        found = self.parts()
        m = found[1][0]
        for sample in [*m["windows"], m["activity"]]:
            sample["ticks_by_cpu"]["cpu14"][1] = 5000
            sample |= {k: float(v) if k in ("foreign", "peak", "sibling") else v for k, v in
                       team_activity(sample["ticks_by_cpu"], m["team_cpus"], m["team_siblings"]).items()}  # fmt: skip
        m["windows"] = m["windows"][:1]
        self.refused(found, "busy")


class WholeFiles(unittest.TestCase):
    """The record of whole files must be of the programs that build.sh made, also of those that nobody timed."""

    def record(self, study):
        """The record and the list of the build, both right"""
        programs = {arm: f"{i:064x}" for i, arm in enumerate(study.file_arms, 1)}
        made = {f"{arm}{o}/llama-quantize": sha if not o else "f" * 64 for arm, sha in programs.items() for o in ORDERS}  # fmt: skip
        files = {
            cell: {f"{arm}-{n}": f"{i:064x}" for arm in study.file_arms for n in evidence.THREADS}
            for i, cell in enumerate(study.types)
        }  # fmt: skip
        return {"model": MODEL[1], "matrix": MATRIX[1], "programs": programs, "files": files}, made  # fmt: skip

    def read(self, study, record, made):
        with tempfile.TemporaryDirectory() as t:
            path = Path(t, "files.json")
            path.write_text(json.dumps(record))
            evidence.whole_files(path, made, study)

    def refused(self, study, record, made, why):
        with self.assertRaisesRegex(ValueError, why):
            self.read(study, record, made)

    def test_every_program_is_the_one_that_was_built(self):
        for study in (evidence.K, evidence.IQ):
            self.read(study, *self.record(study))
            for arm in study.file_arms:
                for sha in ("e" * 64, None):
                    record, made = self.record(study)
                    record["programs"][arm] = sha
                    self.refused(study, record, made, "another build")
                record, made = self.record(study)
                del made[f"{arm}/llama-quantize"]
                self.refused(study, record, made, "another build")
                record["programs"][arm] = None
                self.refused(study, record, made, "without a hash")

    def test_stock_under_the_name_of_a_patch(self):
        for study in (evidence.K, evidence.IQ):
            stock = "stock-clang"
            for arm in study.file_arms:
                if arm == stock:
                    continue
                record, made = self.record(study)
                record["programs"][arm] = record["programs"][stock]
                self.refused(study, record, made, "another build")
                made[f"{arm}/llama-quantize"] = record["programs"][stock]
                self.refused(study, record, made, "are equal")

    def test_one_other_file(self):
        for study in (evidence.K, evidence.IQ):
            record, made = self.record(study)
            record["files"][study.types[0]][f"{study.file_arms[-1]}-{evidence.THREADS[-1]}"] = "d" * 64  # fmt: skip
            self.refused(study, record, made, "files differ")

    def test_a_type_without_hashes(self):
        """One type without files gave the same nothing for every program"""
        for study in (evidence.K, evidence.IQ):
            for nothing in (None, "", "f" * 63, "F" * 64):
                record, made = self.record(study)
                runs = record["files"][study.types[0]]
                record["files"][study.types[0]] = dict.fromkeys(runs, nothing)
                self.refused(study, record, made, "a file without a hash")


class Main(unittest.TestCase):
    """The whole reader, on two made-up sessions of each study with its primary cells."""

    def run_main(self, name, change=lambda record, session, part, rows: None, more=()):  # fmt: skip
        study = getattr(evidence, name)
        record, made = WholeFiles().record(study)
        for i, arm in enumerate(study.file_arms):  # those that nobody timed keep these
            made[f"{arm}/llama-quantize"] = record["programs"][arm] = f"{i + 99:064x}"
        with tempfile.TemporaryDirectory() as t:
            for hour, cell in enumerate((*study.primary, *more), 10):
                for s in evidence.SESSIONS:
                    found = [part(cell, i, 40) for i in range(PARTS[cell])]
                    for m, rows in found:
                        m["artifacts"] = made | m["artifacts"]
                        for at in ("utc_start", "utc_end"):
                            day = f"2026-12-{20 + s}T{hour}"
                            m[at] = m[at].replace("2026-12-22T10", day)
                        for r in rows:
                            if r["arm"] == evidence.STOCK_CLANG:
                                r["ns"] = int(8e9)
                        change(record, s, m, rows)
                    pack(found, Path(t, f"gguf-quant-{cell}-{s}.tar.gz"))
            timed = {Path(k).parent.name: v["sha256"] for k, v in m["libraries"].items()}  # fmt: skip
            record["programs"] |= {arm: timed[arm] for arm in study.arms}
            files = Path(t, "files.json")
            files.write_text(json.dumps(record))
            here = study._replace(files=files, revision="0" * 40)
            argv = ["x"] + ["--iq"] * (name == "IQ")
            text = io.StringIO()
            with (
                mock.patch.multiple(evidence, ROOT=Path(t), **{name: here}),
                mock.patch("sys.argv", argv),
                contextlib.redirect_stdout(text),
            ):
                evidence.main()
            return text.getvalue()

    def test_two_good_sessions(self):
        for name in ("K", "IQ"):
            with self.subTest(name):
                self.assertIn("lowest bound", self.run_main(name))

    def test_what_blocks(self):
        def lost(record, session, m, rows):
            for r in rows:
                if session == 2 and r["arm"] != evidence.STOCK_CLANG:
                    r["ns"] = 1000 if r["arm"] == baseline(m["cell"]) else 1100

        def other_revision(record, session, m, rows):
            m["revision"] = "1" * 40

        def other_file(record, session, m, rows):
            record["files"] = {}

        def same_day(record, session, m, rows):
            for at in ("utc_start", "utc_end"):
                m[at] = m[at].replace("-22T1", "-21T2")

        def early(record, session, m, rows):
            """The last part of the first cell runs again after the second cell has begun."""
            if session == 2 and m["part"] == PARTS[m["cell"]] - 1:
                m["utc_end"] = m["utc_end"].replace("T10", "T11")

        for name in ("K", "IQ"):
            for change, why in (
                (same_day, "two days"),
                (early, "before the one before it"),
                (lost, "losses block"),
                (other_revision, "wrong revision"),
                (other_file, "file types"),
            ):
                with (
                    self.subTest(name + change.__name__),
                    self.assertRaisesRegex(ValueError, why),
                ):
                    self.run_main(name, change)

    def test_no_number_after_a_missing_cell(self):
        """What a missing cell took is not known, so every later one counts as late."""
        for more, want in (
            (("q5_k_m", "q6_k"), ["q5_k_m", "q6_k"]),
            (("q6_k",), []),
            (("q5_k_m", "q3_k-pure"), ["q5_k_m"]),
        ):
            with mock.patch.object(evidence, "LIMIT", 10**13):  # hours
                text = self.run_main("K", more=more)
            with self.subTest(more):
                self.assertEqual([c for c in more if f"{c:14} session" in text], want)
                for cell in set(more) - set(want):
                    self.assertIn(f"{cell}: not within the 45 minutes or after", text)

    def test_a_late_primary_cell(self):
        with (
            mock.patch.object(evidence, "LIMIT", 19 * 60 * 10**9),
            self.assertRaisesRegex(ValueError, "not within the 45 minutes"),
        ):
            self.run_main("K")


if __name__ == "__main__":
    unittest.main()
