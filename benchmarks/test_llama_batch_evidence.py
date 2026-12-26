"""Rounds of the llama.cpp study. The real driver runs on an invented host, and the reader checks its files.

Only the counters, the clock and the models are invented. Every limit is the one of trial.py and the driver.
"""

import contextlib
import csv
import functools
import gzip
import hashlib
import io
import json
import shutil
import signal
import statistics
import tarfile
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import llama_batch_evidence as reader
import llama_batch_time as driver
import trial
from llama_batch_time import GROUPS, NEW
from pairs import bootstrap

REVISION = "a" * 40
FIRST = "0e335e8e" + "b" * 32
# SHA-256 of the groups of the plan of 2026-12-22, which the rounds must not change
PLAN = "0329eb59f6a1e4d12718e21e31716d77de04f2a013bbb1ec25ecf37cf8e2f934"
# SHA-256 of the requests and the first arm of every block, from the driver at 0e335e8e. Driver and
# reader share the function that draws them, so only this pin shows a change.
ORDERS = "f3677ba16d6e534764abf693644cc569108a560876a6b067bc6334170c4d6f96"
SECONDS = {"p40": 0.05, "p512": 0.6, "decode": 0.6, "p2048": 2.4}
SCALE = {"8b": 4, "1.5b": 1}
# What a disturbed host does, and the reason that the driver must give
TROUBLES = {
    "sibling": ({20: 0.12}, 0, 0, "competing CPU activity in window"),
    "peak": ({13: 0.72}, 0, 0, "competing CPU activity in window"),
    "foreign": (
        dict.fromkeys(range(24, 32), 0.17),
        0,
        0,
        "competing CPU activity in window",
    ),
    "whole foreign": (
        dict.fromkeys(range(24, 32), 0.07),
        0,
        0,
        "competing CPU activity over session",
    ),
    "whole sibling": ({20: 0.07}, 0, 0, "competing CPU activity over session"),
    "driver": ({}, 0.02, 0, "measuring thread contention"),
    "worker": ({}, 0, 0.02, "a worker waited 2.0% of"),
}


class World:
    """A host with 32 CPUs whose clock moves only while a model answers."""

    def __init__(self):
        self.now, self.busy = 1_800_000_000 * 10**9, [0] * 32
        self.waited, self.own, self.sessions = 0, 0, 0
        self.asked, self.words, self.awake = [], {}, set()
        self.trouble, self.until, self.greed, self.slow = None, 0, 0.0, 1.0
        self.burst = self.hang = None

    def spend(self, ns, workers):
        extra, wait = {}, 0
        if self.trouble and self.sessions <= self.until:
            extra, wait, *_ = TROUBLES[self.trouble]
        self.now += ns
        for cpu in workers:
            self.busy[cpu] += ns
        for cpu, share in extra.items():
            self.busy[cpu] += int(share * ns)
        if len(self.asked) == self.burst:
            self.busy[20] += ns // 2
        self.waited += int(wait * ns)
        self.own += int(self.greed * ns)

    def cpu_times(self):
        ticks = 10**7
        return {
            f"cpu{i}": [self.now // ticks, b // ticks] for i, b in enumerate(self.busy)
        }

    def sleep(self, seconds):
        self.now += int(seconds * 1e9)

    def worker_wait(self, ns):
        on = self.trouble == "worker" and self.sessions <= self.until
        on = on or len(self.asked) == self.hang
        return int(0.02 * ns) if on else 0


def invented(world):
    """Replaces what the driver takes from the machine. No limit is among it."""

    class Host(driver.Host):
        def __init__(self, out, threads, programs, exploratory):
            world.sessions += 1
            cpus, controller = driver.PLACES[threads]
            out.mkdir(parents=True)
            self.out, self.cpu, self.exploratory = out, cpus[0], exploratory
            self.team_cpus, self.team_siblings = cpus, [n + 16 for n in cpus]
            self.metadata = {
                "exploratory": exploratory,
                "revision": REVISION,
                "changes": "",
                "utc_start": trial.time.strftime(
                    "%Y-%m-%dT%H:%M:%SZ", trial.time.gmtime()
                ),
                "libraries": {
                    str(p): {"sha256": trial.digest(p.read_bytes()), "text": ""}
                    for p in programs
                },
                "runs": {},
                "windows": [],
                "status": "incomplete",
                "controller_cpu": controller,
                "team_cpus": cpus,
                "team_siblings": self.team_siblings,
                "observed_cpus": list(trial.cpu_times()),
                "schedstat": "thread-self",
            }
            self.before = self.previous = trial.cpu_times()
            self.start_sched = self.previous_sched = trial.scheduler()
            self.own = world.own
            self.save()

    class Server(driver.Server):
        """Only the process is invented. The driver's own `ask` stops it, wakes it and checks the host."""

        def __init__(self, program, model, threads, env, session):
            self.arm = program.name
            self.model = next(m for m, f in driver.FILES.items() if f[0] == model.name)
            self.threads, self.session, self.request = threads, session, ""
            self.p = self.stdin = self
            want = driver.ARMS[self.arm]
            if env != want[1] or program.read_bytes() != want[0].encode():
                raise ValueError("another program or environment")

        def __exit__(self, *_):
            world.awake.discard(self)

        def send_signal(self, number):
            change = {
                signal.SIGCONT: world.awake.add,
                signal.SIGSTOP: world.awake.discard,
            }
            change[number](self)

        def write(self, text):
            self.request = text.strip()

        def line(self):
            if world.awake != {self}:
                raise ValueError("the other arm is not stopped")
            cell = next(c for c, r in driver.CELLS.items() if r == self.request)
            n = len(world.asked)
            world.asked.append((f"{self.model}-{self.threads}", self.arm, cell))
            ns = SECONDS[cell] * SCALE.get(self.model, 0.2) * 1e9
            if self.arm == NEW:
                ns *= world.slow * (1 if cell == "decode" else 0.5)
            ns = int(ns * (1 + 0.001 * (n * 7 % 11)))
            world.spend((ns // 10**7 + 1) * 10**7, driver.PLACES[self.threads][0])
            clean = driver.ARMS[self.arm][2]
            text = f"{self.model} {self.arm} {cell} {'' if clean else self.threads}"
            word = hashlib.sha256(text.encode()).hexdigest()[:16]
            word = world.words.get((self.arm, cell), word)
            return f"{ns} {world.worker_wait(ns)} {word}"

    gmtime = trial.time.gmtime
    clock = SimpleNamespace(
        monotonic_ns=lambda: world.now,
        time_ns=lambda: world.now,
        gmtime=lambda seconds=None: gmtime(
            world.now // 10**9 if seconds is None else seconds
        ),
        strftime=trial.time.strftime,
    )
    own = SimpleNamespace(
        monotonic=lambda: world.now / 1e9,
        process_time_ns=lambda: world.own,
        sleep=world.sleep,
    )
    return (
        mock.patch.object(trial, "cpu_times", world.cpu_times),
        mock.patch.object(trial, "scheduler", lambda: (world.now, world.waited)),
        mock.patch.object(trial, "time", clock),
        mock.patch.object(driver, "time", own),
        mock.patch.object(driver, "Host", Host),
        mock.patch.object(driver, "Server", Server),
        mock.patch.object(driver, "command", lambda *_: REVISION),
        mock.patch.object(Host, "check_pin", lambda _: None),
    )


def join(rounds, group, to):
    """One session as the driver of 0e335e8e wrote it: the same rows, and its own statistics."""
    first, last = (json.loads(rounds[r.name]["manifest.json"]) for r in (
        driver.schedule(group)[0], driver.schedule(group)[-1]))  # fmt: skip
    parts = [
        json.loads(rounds[r.name]["manifest.json"]) for r in driver.schedule(group)
    ]
    m = first | {
        "revision": FIRST,
        "utc_end": last["utc_end"],
        "windows": [w for p in parts for w in p["windows"]],
        "words": {k: v for p in parts for k, v in p["words"].items()},
        "runs": {},
    }
    ticks = {
        cpu: [sum(p["activity"]["ticks_by_cpu"][cpu][i] for p in parts) for i in (0, 1)]
        for cpu in first["activity"]["ticks_by_cpu"]
    }
    total = trial.team_activity(ticks, m["team_cpus"], m["team_siblings"])
    for k in ("elapsed_ns", "wait_ns"):
        total[k] = sum(p["activity"][k] for p in parts)
    # One session would have a window where each round ends with less than half a second.
    rest = total["elapsed_ns"] - sum(w["elapsed_ns"] for w in m["windows"])
    if rest:
        m["windows"].append(m["windows"][-1] | {"elapsed_ns": rest, "wait_ns": 0})
    m.update(activity=total, cpu_ticks_total_busy=ticks)
    to.mkdir(parents=True)
    for base, cells, turns, blocks in GROUPS[group]:
        for c in cells:
            name = f"{group}-{c}-{base}-vs-{NEW}"
            rows = [
                row
                for r in driver.schedule(group)
                if r.base == base
                for row in table(rounds[r.name][f"{name}.csv"])
            ]
            write(to / f"{name}.csv.gz", rows)
            # The lines of the first driver
            stats = reader.bootstrap(
                [int(r["baseline_ns"]) / int(r["candidate_ns"]) for r in rows]
            )
            medians = [
                statistics.median(int(r[f"{side}_ns"]) for r in rows)
                for side in ("baseline", "candidate")
            ]
            stats.update(baseline_ns=medians[0], candidate_ns=medians[1])
            m["runs"][name] = stats
    (to / "manifest.json").write_text(json.dumps(m))


def table(data):
    return list(csv.DictReader(io.StringIO(data.decode())))


def write(path, rows):
    text = io.StringIO(newline="")
    w = csv.DictWriter(text, fieldnames=rows[0].keys())
    w.writeheader()
    w.writerows(rows)
    path.write_bytes(gzip.compress(text.getvalue().encode()))


class Study(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.world = World()
        files = {}
        for arm in ("stock", NEW, "minimal", "ik"):
            (self.root / "build" / arm).mkdir(parents=True)
            (self.root / "build" / arm / "model").write_bytes(arm.encode())
        (self.root / "models").mkdir()
        for model, (name, _) in driver.FILES.items():
            (self.root / "models" / name).write_bytes(model.encode())
            files[model] = name, trial.digest(model.encode())
        for patch in (
            *invented(self.world),
            mock.patch.object(driver, "BUILD", self.root / "build"),
            mock.patch.object(driver, "MODELS", self.root / "models"),
            mock.patch.dict(driver.FILES, files),
            mock.patch.dict(reader.REVISIONS, rounds=REVISION[:12]),
            mock.patch.object(
                reader, "bootstrap", functools.partial(bootstrap, draws=80)
            ),
        ):
            patch.start()
            self.addCleanup(patch.stop)
        self.printed = io.StringIO()

    def run_driver(self, out, *groups, seconds=1e9):
        with contextlib.redirect_stdout(self.printed):
            return driver.run(self.root / out, groups or tuple(GROUPS), seconds, False)

    def sessions(self, *groups, bad=0, gap=86400):
        """Two complete sessions. The first has the groups of the first plan as they were accepted."""
        for group in set(GROUPS) - set(groups or GROUPS):
            patch = mock.patch.dict(GROUPS)
            patch.start()
            self.addCleanup(patch.stop)
            del GROUPS[group]
        self.world.trouble, self.world.until = "sibling", bad
        self.assertEqual(self.run_driver("1"), ([], []))
        for s, group in sorted(reader.WHOLE):
            if group not in GROUPS:
                continue
            path = self.root / str(s) / group
            for n, old in enumerate((path / "rejected").glob("*"), 1):
                old.rename(path.with_name(f"{group}.rejected{n}"))
            rounds = reader.collect(path)
            shutil.rmtree(path)
            join(rounds, group, path)
        self.world.now += gap * 10**9
        self.world.until = self.world.sessions + bad
        self.assertEqual(self.run_driver("2"), ([], []))
        models = {}
        for name, sha in driver.FILES.values():
            same, other = (
                {
                    "positions": 640,
                    "shapes": [
                        {"shape": i, "differ": d, "words": 9, "choices": d}
                        for i in range(12)
                    ],
                }
                for d in (0, 1)
            )
            models[name] = {"sha256": sha, "arms": {"stock": other, NEW: same}}
        programs = {
            a: trial.digest(a.encode()) for a in ("stock", NEW, "minimal", "ik")
        }
        grid = self.root / "grid.json"
        grid.write_text(json.dumps({"programs": programs, "models": models}))

    def read(self, *arguments):
        """What the reader prints, or its error"""
        with (
            contextlib.redirect_stdout(io.StringIO()) as text,
            mock.patch("sys.argv", ["reader", *map(str, arguments)]),
        ):
            reader.main()
        return text.getvalue()

    def judge(self):
        r = self.root
        return self.read(r / "1", r / "2", "--grid", r / "grid.json", "--show")


class Driver(Study):
    def test_rounds_are_the_plan(self):
        self.assertEqual(trial.digest(repr(GROUPS).encode()), PLAN)
        drawn = []
        for group, plans in GROUPS.items():
            rounds = driver.schedule(group)
            self.assertEqual(len({r.name for r in rounds}), len(rounds))
            blocks = [(r.base, r.cells, b) for r in rounds for b in r.blocks]
            drawn += [
                (group, base, b, driver.orders(f"{group}-{base}", b, cells))
                for base, cells, b in blocks
            ]
            self.assertEqual(blocks, [
                (base, cells, f"{t}.{b}")
                for base, cells, turns, n in plans for t in range(turns) for b in range(n)
            ])  # fmt: skip
            if group.startswith("8b-"):
                self.assertTrue(all(len(r.blocks) == 1 for r in rounds))
        self.assertEqual(trial.digest(repr(drawn).encode()), ORDERS)

    def test_driver_runs_the_schedule(self):
        self.run_driver("1")
        want = []
        for group in GROUPS:
            for r in driver.schedule(group):
                want += [(group, r.base, "p512"), (group, NEW, "p512")]
                for block in r.blocks:
                    for unit, new in driver.orders(f"{group}-{r.base}", block, r.cells):
                        arms = (NEW, r.base) if new else (r.base, NEW)
                        want += [(group, arm, c) for arm in arms for c in unit]
        self.assertEqual(self.world.asked, want)
        # A second command finds nothing to do.
        self.run_driver("1")
        self.assertEqual(len(self.world.asked), len(want))

    def test_every_limit_repeats_a_round(self):
        for trouble, (*_, reason) in TROUBLES.items():
            with self.subTest(trouble):
                self.world.trouble = trouble
                self.world.until = self.world.sessions + 2
                self.assertEqual(self.run_driver(trouble, "1.5b-8"), ([], []))
                found = driver.rejected(self.root / trouble)
                self.assertEqual([r["round"] for r in found], ["stock-0.0"] * 2)
                self.assertTrue(
                    all(r["reason"].startswith(reason) for r in found), found
                )

    def test_one_short_burst_repeats_a_round(self):
        # Half a second on a sibling, in a round of 30. Only the window of that request shows it.
        self.world.burst = 9
        self.assertEqual(self.run_driver("1", "1.5b-8"), ([], []))
        (found,) = driver.rejected(self.root / "1")
        self.assertIn("competing CPU activity in window", found["reason"])
        path = self.root / "1/1.5b-8/rejected/stock-0.0-0/manifest.json"
        windows = json.loads(path.read_text())["windows"]
        self.assertGreater(len(windows), 3)
        self.assertEqual([w["sibling"] > 0.1 for w in windows[-2:]], [False, True])

    def test_one_long_wait_repeats_a_round(self):
        # A worker waits once, for far less than 1% of the time of all requests.
        self.world.hang = 9
        self.assertEqual(self.run_driver("1", "1.5b-8"), ([], []))
        (found,) = driver.rejected(self.root / "1")
        self.assertRegex(found["reason"], "^a worker waited 2.0% of a request")

    def test_a_rehearsal_has_every_limit(self):
        for trouble in TROUBLES:
            with self.subTest(trouble), contextlib.redirect_stdout(self.printed):
                self.world.trouble = trouble
                self.world.until = self.world.sessions + 5
                self.assertEqual(driver.rehearse(["bf16-8"]), ["bf16-8 stock"])
                self.assertEqual(driver.rehearse(["bf16-8"]), [])
        self.assertFalse((self.root / "build" / "rehearsal").exists())

    def test_its_own_load_is_no_reason_to_repeat(self):
        # With 16 threads the script sleeps on the sibling of a worker.
        world = self.world
        world.greed, spend = 0.2, world.spend

        def greedy(ns, workers):
            spend(ns, workers)
            world.busy[31] += int(0.2 * ns)

        with mock.patch.object(world, "spend", greedy):
            with self.assertRaisesRegex(ValueError, "broke a limit itself"):
                self.run_driver("1", "bf16-16")
            with (
                self.assertRaisesRegex(ValueError, "broke a limit itself"),
                contextlib.redirect_stdout(self.printed),
            ):
                driver.rehearse(["bf16-16"])
        world.greed = 0
        with self.assertRaisesRegex(ValueError, "is failed. Find out why"):
            self.run_driver("1", "bf16-16")

    def test_nothing_else_repeats_a_round(self):
        # A slow result is accepted at once.
        self.world.slow = 5
        self.run_driver("1", "1.5b-1")
        self.assertEqual(driver.rejected(self.root / "1"), [])
        # Other words stop the driver, now and at the next command.
        self.world.words[NEW, "p40"] = "0" * 16
        sessions = self.world.sessions
        with self.assertRaisesRegex(ValueError, "other words than before"):
            self.run_driver("1", "1.5b-8")
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "is failed. Find out why"):
                self.run_driver("1", "1.5b-8")
        self.assertEqual(self.world.sessions, sessions + 1)

    def test_a_hold_that_ends(self):
        late, _ = self.run_driver("1", "1.5b-8", seconds=100)
        self.assertEqual(late, ["1.5b-8"])
        rounds = sorted((self.root / "1" / "1.5b-8").iterdir())
        self.assertTrue(0 < len(rounds) < len(driver.schedule("1.5b-8")))
        # A round that was cut off is counted and runs again. One round has no manifest yet.
        for path, status in zip(rounds, ("incomplete", None), strict=False):
            if status:
                m = json.loads((path / "manifest.json").read_text())
                (path / "manifest.json").write_text(json.dumps(m | {"status": status}))
            else:
                shutil.rmtree(path)
                path.mkdir()
        self.assertEqual(self.run_driver("1", "1.5b-8"), ([], []))
        found = driver.rejected(self.root / "1")
        self.assertEqual([r["reason"] for r in found], ["cut off"] * 2)

    def test_sixteen_threads_give_up(self):
        start = self.world.now
        self.world.trouble, self.world.until = "sibling", 10**9
        late, given_up = self.run_driver("1", "bf16-16", "q8_0-16")
        self.assertEqual((late, given_up), ([], ["bf16-16", "q8_0-16"]))
        tries = driver.TRIES[16]
        self.assertEqual(self.world.sessions, 2 * tries)
        # They are spread over more time than one burst of other work.
        self.assertGreater(self.world.now - start, 2 * tries * driver.PAUSE * 10**9)
        self.assertEqual(self.run_driver("1", "bf16-16")[1], ["bf16-16"])
        self.assertEqual(self.world.sessions, 2 * tries)

    def test_goes_on_only_with_the_same_build(self):
        self.run_driver("1", "bf16-8")
        with (
            mock.patch.object(driver, "command", lambda *_: "c" * 40),
            self.assertRaisesRegex(ValueError, "is from revision"),
        ):
            self.run_driver("1", "f16-8")
        (self.root / "build" / "ik" / "model").write_bytes(b"new")
        with self.assertRaisesRegex(ValueError, "timed other programs"):
            self.run_driver("1", "f16-8")

    def test_shows_no_time(self):
        self.world.trouble, self.world.until = "worker", 2
        self.run_driver("1", "1.5b-1")
        times = set()
        for files in reader.collect(self.root / "1" / "1.5b-1").values():
            for name, data in files.items():
                if name.endswith(".csv"):
                    for row in table(data):
                        times |= {row["baseline_ns"], row["candidate_ns"]}
            self.assertTrue(all(set(r) == {"blocks"} for r in
                                json.loads(files["manifest.json"])["runs"].values()))  # fmt: skip
        reasons = [r["reason"] for r in driver.rejected(self.root / "1")]
        self.assertEqual(len(reasons), 2)
        self.assertNotIn("elapsed_ns", self.printed.getvalue())
        shown = self.printed.getvalue() + "".join(reasons)
        self.assertFalse([t for t in times if t in shown or t[:3] in shown])


class Reader(Study):
    def test_joined_rounds_equal_one_session(self):
        # With all 10,000 draws, for a group with four baselines
        self.run_driver("1", "1.5b-8")
        rounds = reader.collect(self.root / "1" / "1.5b-8")
        with (
            mock.patch.object(reader, "bootstrap", bootstrap),
            mock.patch.object(reader, "WHOLE", {(1, "1.5b-8")}),
        ):
            join(rounds, "1.5b-8", self.root / "whole")
            _, joined = reader.read(rounds, "1.5b-8", 2)
            (m,), whole = reader.read(reader.collect(self.root / "whole"), "1.5b-8", 1)
        self.assertEqual(len(joined), 13)
        self.assertEqual(joined, whole)
        for (base, cell), stats in joined.items():
            self.assertEqual(stats, m["runs"][f"1.5b-8-{cell}-{base}-vs-{NEW}"])

    def test_accepts_and_saves_both_forms(self):
        self.sessions(bad=2)
        text = self.judge()
        self.assertIn(
            "rejected: 4 tries\n  session 1 8b-8: 2 of the whole group\n  session 2 8b-8: 2 of rounds",
            text,
        )
        self.assertIn("the most likely token changed at 72 of 46,080 positions", text)
        with (
            mock.patch.object(reader, "ROOT", self.root),
            mock.patch.object(reader, "GRID", self.root / "saved.json"),
            mock.patch.object(reader, "REJECTED", self.root / "rejected.json"),
            mock.patch.object(reader, "says") as says,
        ):
            r = self.root
            self.read(r / "1", r / "2", "--grid", r / "grid.json", "--save")
            self.assertEqual(self.read("--grid", r / "saved.json", "--show"), text)
            (_, (claim,)), _ = says.call_args
            self.assertIn(claim, text)
            # A file twice in an archive
            path = reader.archive("1.5b-8", 2)
            rounds = reader.collect(path)
            with tarfile.open(path, "w:gz") as tar:
                for name in ("stock-0.0", *rounds):
                    for file, data in rounds[name].items():
                        item = tarfile.TarInfo(f"{name}/{file}")
                        item.size = len(data)
                        tar.addfile(item, io.BytesIO(data))
            with self.assertRaisesRegex(ValueError, "unexpected stock-0.0"):
                self.read("--grid", r / "saved.json")

    def test_secondary_groups_may_lack_rounds(self):
        self.sessions()
        shutil.rmtree(self.root / "2" / "8b-16" / "ik-1.2")
        shutil.rmtree(self.root / "1" / "q8_0-16")
        shutil.rmtree(self.root / "2" / "q8_0-16")
        text = self.judge()
        self.assertIn("8b-16: not completed, 1 of 2 sessions, 0 tries", text)
        self.assertIn("q8_0-16: not completed, 0 of 2 sessions, 0 tries", text)

    def test_refuses_two_sessions_on_one_day(self):
        self.sessions("8b-8", "1.5b-8", gap=3600)
        with self.assertRaisesRegex(ValueError, "8b-8: session 1 ended on 2027-01-15"):
            self.judge()
        # The day is the one of the host, and not the one of UTC.
        for end, start, good in (
            ("2026-12-23T03:21:20Z", "2026-12-23T09:12:58Z", True),
            ("2026-12-23T09:09:09Z", "2026-12-23T10:00:00Z", False),
            ("2026-12-23T23:50:00Z", "2026-12-24T00:10:00Z", False),
            ("2026-12-23T09:09:09Z", "2026-12-24T07:59:59Z", False),
            ("2026-12-23T09:09:09Z", "2026-12-24T08:00:00Z", True),
            ("2026-12-24T09:00:00Z", "2026-12-23T09:00:00Z", False),
        ):
            early = "2026-12-01T00:00:00Z", "2026-12-31T00:00:00Z"
            first = [{"utc_end": early[0]}, {"utc_end": end}]
            second = [{"utc_start": early[1]}, {"utc_start": start}]
            with self.subTest(end=end, start=start):
                if good:
                    reader.separate("g", first, second)
                else:
                    self.assertRaises(ValueError, reader.separate, "g", first, second)

    def test_refuses_planted_faults(self):
        self.sessions("8b-8", "1.5b-8", "f16-8")
        group = self.root / "2" / "1.5b-8"

        def edit(name, change, where=group):
            path = where / name / "manifest.json"
            m = json.loads(path.read_text())
            change(m)
            path.write_text(json.dumps(m))

        def rows(name, change):
            for path in (group / name).glob("*.csv.gz"):
                data = table(gzip.decompress(path.read_bytes()))
                change(data)
                write(path, data)

        def relabel(source, name):
            """A copy of a round that claims to be another one"""
            shutil.rmtree(group / name)
            shutil.copytree(source, group / name)
            item = next(r for r in driver.schedule("1.5b-8") if r.name == name)
            edit(name, lambda m: m.update(round=name, blocks=list(item.blocks)))
            for path in (group / name).glob("*.csv.gz"):
                data = table(gzip.decompress(path.read_bytes()))
                for row, block in zip(data, item.blocks, strict=True):
                    cell = path.name.split("-")[2]
                    new = next(n for unit, n in driver.orders(
                        f"1.5b-8-{item.base}", block, item.cells) if cell in unit)  # fmt: skip
                    row.update(block=block, first=NEW if new else item.base)
                write(path, data)

        def busy(m, hide=False):
            w = m["windows"][3]
            ticks = w["ticks_by_cpu"]
            ticks["cpu18"][1] = ticks["cpu18"][0] // 5
            w.update(trial.team_activity(ticks, m["team_cpus"], m["team_siblings"]))
            if hide:
                del m["windows"][3]

        def swap():
            for a, b in (
                ("stock-0.0", "x"),
                ("stock-1.0", "stock-0.0"),
                ("x", "stock-1.0"),
            ):
                (group / a).rename(group / b)

        def exchange_rounds():
            """Both rounds are sound, but each has the name and the labels of the other."""
            kept = self.root / "kept"
            shutil.copytree(group, kept)
            relabel(kept / "stock-1.0", "stock-0.0")
            relabel(kept / "stock-0.0", "stock-1.0")
            shutil.rmtree(kept)

        def aside(reason):
            path = group / "rejected" / "stock-0.0-0"
            path.mkdir(parents=True)
            m = {"status": "excluded", "reason": reason}
            (path / "manifest.json").write_text(json.dumps(m))

        def other(m):
            next(iter(m["libraries"].values()))["sha256"] = "0" * 64

        def flip(data):
            data[2]["first"] = {NEW: "stock", "stock": NEW}[data[2]["first"]]

        def exchange(data):
            data[1], data[2] = data[2], data[1]

        def wait(data):
            data[0]["candidate_wait"] = int(data[0]["candidate_ns"]) // 50

        def longer(data):
            data[0]["baseline_ns"] = 10**12

        whole = self.root / "1" / "f16-8"
        for why, spoil in (
            ("rounds are missing: stock-2.0", lambda: shutil.rmtree(group / "stock-2.0")),
            ("rounds are missing: .*single-0.0", lambda: shutil.rmtree(group)),
            ("not in the plan", lambda: (group / "stock-2.0").rename(group / "stock-9.0")),
            ("another round", lambda: (shutil.rmtree(group / "stock-1.0"),
                                       shutil.copytree(group / "stock-0.0", group / "stock-1.0"))),
            ("order of the rounds", lambda: relabel(group / "stock-0.0", "stock-1.0")),
            ("another round", swap),
            ("order of the rounds", exchange_rounds),
            ("stock-1.0: blocks", lambda: rows("stock-1.0", exchange)),
            ("order of the arms", lambda: rows("stock-1.0", flip)),
            ("differ in their programs", lambda: edit("ik-0.0", other)),
            ("another revision", lambda: edit("ik-0.0", lambda m: m.update(revision="d" * 40))),
            ("other words", lambda: edit("ik-1.0", lambda m: m["words"].update({f"{NEW} p40": "0"}))),
            ("other words", lambda: edit("ik-1.0", lambda m: m["words"].update({"ik p40": "0"}))),
            ("a busy window", lambda: edit("ik-1.0", busy)),
            ("incomplete scheduler windows", lambda: edit("ik-1.0", lambda m: busy(m, True))),
            ("not a clean, complete", lambda: edit("ik-1.0", lambda m: m.update(status="excluded"))),
            ("not a clean, complete", lambda: edit("ik-1.0", lambda m: m.update(exploratory=True))),
            ("another plan", lambda: edit("ik-1.0", lambda m: m.update(plan="0" * 64))),
            ("a worker waited", lambda: rows("stock-1.0", wait)),
            ("more time than the session", lambda: rows("stock-1.0", longer)),
            ("another reason", lambda: aside("one-order was slow")),
            ("another reason", lambda: aside("1.5b-8 one-order p40: other words than before")),
            ("f16-8 stock p40: summary", lambda: edit("", lambda m: next(iter(
                m["runs"].values())).update(median_speedup=3.0), whole)),
            ("f16-8: another revision", lambda: edit("", lambda m: m.update(revision=REVISION), whole)),
            ("f16-8: not in its form", lambda: (shutil.rmtree(whole), shutil.copytree(
                self.root / "2" / "f16-8", whole))),
        ):  # fmt: skip
            good = self.root / "good"
            for path in (group, whole):
                shutil.copytree(path, good / path.name)
            with self.subTest(why):
                spoil()
                self.assertRaisesRegex(ValueError, why, self.judge)
            for path in (group, whole):
                shutil.rmtree(path, ignore_errors=True)
                (good / path.name).rename(path)
        self.judge()


if __name__ == "__main__":
    unittest.main()
