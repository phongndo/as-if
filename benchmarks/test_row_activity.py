"""Synthetic single-thread sessions, with no clocks or study libraries."""

import time
import unittest
from copy import deepcopy
from unittest.mock import patch

import activity_check as check
import record
import row_plan as plan
from trial import activity

SECOND = 1_000_000_000


def sample(ticks=100, *, sibling=0, peak=0, foreign=0):
    return {
        "ticks": ticks,
        "foreign": foreign / ticks,
        "peak": peak / ticks,
        "sibling": sibling / ticks,
        "elapsed_ns": SECOND,
        "wait_ns": 0,
    }


def delta(cpu=11, *, ticks=100, sibling=0, others=()):
    counts = {f"cpu{i}": [ticks, 0] for i in range(32)}
    counts[f"cpu{cpu}"][1] = ticks
    counts[f"cpu{cpu + 16}"][1] = sibling
    peers = (i for i in range(32) if i not in (cpu, cpu + 16))
    for i, busy in zip(peers, others, strict=False):
        counts[f"cpu{i}"][1] = busy
    return counts


def session(windows, *, cpu=11, gap=0, tail=None):
    loads = []
    for d in windows:
        load = activity(d, cpu, cpu + 16)
        loads.append(load | {"elapsed_ns": load["ticks"] * check.TICK_NS, "wait_ns": 0})
    ns = gap + sum(w["elapsed_ns"] for w in loads)
    steps = [*windows, tail or delta(cpu, ticks=gap // check.TICK_NS)]
    counts = {k: [sum(d[k][i] for d in steps) for i in (0, 1)] for k in windows[0]}
    m = {
        "status": "complete",
        "changes": "",
        "revision": "a" * 40,
        "exploratory": False,
        "schedstat": "thread-self",
        "cpu": cpu,
        "topology/thread_siblings_list": f"{cpu},{cpu + 16}",
        "cpu_ticks_total_busy": counts,
        "activity": activity(counts, cpu, cpu + 16) | {"elapsed_ns": ns, "wait_ns": 0},
        "windows": loads,
        "window_cpu_ticks": windows,
        "thread_cpu_ns": ns // 2,
        "utc_start_ns": 1767225600 * SECOND,
        "utc_start": "2026-01-01T00:00:00Z",
        "utc_end": f"2026-01-01T00:00:{ns // SECOND:02d}Z",
    }
    record.host(m)
    return m


def sampler():
    trial = check.CheckedSession.__new__(check.CheckedSession)
    trial.cpu, trial.sibling, trial.team_cpus = 11, 27, None
    trial.metadata = {"windows": [], "window_cpu_ticks": []}
    trial.previous_sched = (0, 0)
    trial.previous = delta(ticks=0)
    trial.save = lambda: None
    return trial


class Windows(unittest.TestCase):
    def test_explicit_end_clock(self):
        # Just past the boundary, implicit gmtime() still sees the
        # previous second. Both archived fields must use the precise read.
        sample = sampler()
        sample.start_sched = sample.previous_sched
        sample.before = sample.previous
        sample.metadata["runs"] = {"example": {}}
        end = 1798284833000972704
        gmtime = time.gmtime
        with (
            patch.object(sample, "check_pin"),
            patch("trial.scheduler", return_value=(SECOND, 0)),
            patch("trial.cpu_times", return_value=delta()),
            patch("trial.time.time_ns", return_value=end) as read,
            patch("trial.time.gmtime", side_effect=lambda t=1798284832: gmtime(t)),
        ):
            sample.finish(record_end_ns=True)
        read.assert_called_once_with()
        self.assertEqual(sample.metadata["utc_end_ns"], end)
        self.assertEqual(sample.metadata["utc_end"], "2026-12-26T11:33:53Z")

    def test_end_nanoseconds(self):
        m = session([delta()])
        stop = m["utc_start_ns"] + SECOND
        for end in (stop, stop + check.SLACK_NS):
            check.budget(m | {"utc_end_ns": end}, 1)
        for end in (stop - 1, stop + check.SLACK_NS + 1, None, float(stop)):
            with (
                self.subTest(end=end),
                self.assertRaisesRegex(ValueError, "end nanoseconds"),
            ):
                check.budget(m | {"utc_end_ns": end}, 1)
        # Both seconds are plausible separately, but only one matches the read.
        m["utc_start_ns"] += SECOND - 1
        m["utc_end_ns"] = stop + SECOND
        with self.assertRaisesRegex(ValueError, "end nanoseconds"):
            check.budget(m, 1)

    def test_emission_uses_the_original_sample(self):
        trial = sampler()
        trial._window(delta(ticks=49), (SECOND // 2 - 1, 0))
        self.assertEqual(trial.metadata["window_cpu_ticks"], [])
        first = delta(ticks=50, others=[4])
        trial._window(first, (SECOND // 2, 0))
        end = delta(others=[4, 3])
        # finish() asks for the cumulative load before its final window.
        trial.load(end)
        trial._window(end, (SECOND, 0))
        self.assertEqual(
            trial.metadata["window_cpu_ticks"], [first, delta(ticks=50, others=[0, 3])]
        )
        self.assertEqual(len(trial.metadata["windows"]), 2)

    def test_same_sample_is_exact(self):
        # With no uncovered tail, a single residual tick is impossible.
        for name, pair in (("cpu1", [0, 400]), ("cpu27", [0, 1]), ("cpu11", [1, 1])):
            tail = delta(ticks=0)
            tail[name] = pair
            m = session([delta()] * 10, tail=tail)
            with (
                self.subTest(name=name),
                self.assertRaisesRegex(ValueError, "uncovered interval"),
            ):
                check.counters(m)

    def test_peak_can_move(self):
        for cpu in plan.CPUS:
            windows = [
                delta(cpu, ticks=50, sibling=2, others=peers)
                for peers in ([10], [0, 10])
            ]
            m = session(windows, cpu=cpu)
            original = deepcopy(m)
            check.counters(m)
            self.assertEqual(m, original)
        check.counters(session([delta(sibling=5)]))

    def test_short_tail(self):
        # An interval shorter than one tick may round to zero ticks.
        check.counters(session([delta()], gap=1))
        gap = SECOND // 2 - 1
        for ticks in (42, 57):
            check.counters(session([delta()], gap=gap, tail=delta(ticks=ticks)))
        # Plausible session and window totals can hide an impossible tail.
        for window, total in ((101, 142), (99, 157)):
            m = session([delta()], gap=gap)
            m["window_cpu_ticks"][0]["cpu0"][0] = window
            m["cpu_ticks_total_busy"]["cpu0"][0] = total
            with self.assertRaisesRegex(ValueError, "uncovered interval"):
                check.counters(m)
        with self.assertRaisesRegex(ValueError, "scheduler windows"):
            check.counters(session([delta()], gap=gap + 1))

    def test_tail_cannot_hide_cpu_activity(self):
        tail = delta(ticks=18, sibling=18, others=[18] * 30)
        m = session([delta()] * 20, gap=100_000_000, tail=tail)
        check.counters(m)
        # A CPU cannot be busy more than the observed remaining ticks,
        # even if the elapsed gap plus the rounding allowance permits it.
        for cpu in ("cpu0", "cpu27"):
            wrong = deepcopy(m)
            wrong["cpu_ticks_total_busy"][cpu][0] -= 1
            with self.assertRaisesRegex(ValueError, "uncovered interval"):
                check.counters(wrong)

    def test_impossible_assignment_of_peaks(self):
        # Each window's whole load is its peak. Cumulative busy ticks can
        # split 3 + 2 or 5 + 0. The old summary-only bounds also allowed 4 + 1.
        for second in ([3], [0, 3]):
            m = session([delta(others=[2]), delta(others=second)])
            check.counters(m)
            counts = m["cpu_ticks_total_busy"]
            counts["cpu0"][1], counts["cpu1"][1] = 4, 1
            m["activity"].update(activity(counts, 11, 27))
            record.host(m)
            with self.assertRaisesRegex(ValueError, "uncovered interval"):
                check.counters(m)

    def test_window_inventory(self):
        m = session([delta()])
        for changed in (None, [], [delta(), delta()]):
            with self.assertRaisesRegex(ValueError, "CPU counter windows"):
                check.counters(m | {"window_cpu_ticks": changed})
        for pair in (
            None,
            [100],
            [100, 0, 0],
            [100, False],
            [109, 0],
            [100, -1],
            [100, 101],
        ):
            bad = delta()
            if pair is None:
                del bad["cpu0"]
            else:
                bad["cpu0"] = pair
            with (
                self.subTest(pair=pair),
                self.assertRaisesRegex(ValueError, "invalid per-CPU"),
            ):
                check.counters(m | {"window_cpu_ticks": [bad]})

    def test_wrong_window_summary(self):
        for replacement in (
            delta(others=[3, 3]),  # Same load, wrong peak.
            delta(others=[5]),  # Same peak, wrong load.
            delta(sibling=1, others=[5]),  # Wrong sibling.
            delta(ticks=99, others=[5, 1]),  # Wrong denominator.
        ):
            m = session([delta(others=[5, 1])])
            m["window_cpu_ticks"] = [replacement]
            with self.assertRaisesRegex(ValueError, "activity differs"):
                check.counters(m)

    def test_end_second(self):
        m = session([delta()] * 10, gap=400_000_000)
        # The rounded start and end alone appear compatible with 10.4s.
        # Starting at .900 requires an ending second of 11, never 10.
        m["utc_start_ns"] += 900_000_000
        check.counters(m)
        with self.assertRaisesRegex(ValueError, "inconsistent end"):
            check.budget(m, SECOND)
        m["utc_end"] = "2026-01-01T00:00:11Z"
        start, stop = check.budget(m, SECOND)
        self.assertEqual(stop - start, 10_400_000_000)
        # The UTC sample may roll over just after the final scheduler read.
        m["utc_start_ns"] -= 300_000_000 + check.SLACK_NS
        check.budget(m, SECOND)
        m["utc_start_ns"] -= 1
        with self.assertRaisesRegex(ValueError, "inconsistent end"):
            check.budget(m, SECOND)


class Exclusions(unittest.TestCase):
    def test_integer_loads_and_thresholds(self):
        def valid(w, span="in window"):
            return check.reason(f"competing CPU activity {span}: {w}")

        for sibling, peak, foreign, expected in (
            (10, 80, 80, False),
            (10, 80, 90, True),
            (11, 11, 11, True),
            (2, 5, 152, True),
            (2, 5, 153, False),
            (0, 108, 108, True),
            (0, 109, 109, False),
            (10, 70, 125, False),
            (10, 70, 126, True),
        ):
            with self.subTest(sibling=sibling, peak=peak, foreign=foreign):
                w = sample(sibling=sibling, peak=peak, foreign=foreign)
                self.assertEqual(valid(w), expected)
        limit = sample(sibling=5, peak=20, foreign=50)
        self.assertFalse(valid(limit, "over session"))
        self.assertTrue(valid(limit | {"foreign": 0.51}, "over session"))
        self.assertTrue(valid(limit | {"sibling": 0.06}, "over session"))

    def test_live_rejection_precedence(self):
        # Exercise the sampler itself on supplied snapshots. Bad tick
        # accounting and host load can coincide before the final audit.
        for ticks, wait, prefix in (
            (100, 10_000_000, "competing CPU activity"),
            (100, 10_000_001, "measuring thread contention"),
            (91, 0, "invalid host exclusion: competing CPU activity"),
        ):
            trial = sampler()
            after = {f"cpu{i}": [100, 0] for i in range(32)}
            after["cpu11"], after["cpu12"] = [ticks, ticks], [100, 80]
            with self.assertRaisesRegex(RuntimeError, f"^{prefix}"):
                trial._window(after, (SECOND, wait))
            self.assertEqual(trial.metadata["window_cpu_ticks"], [after])
            why = trial.metadata["reason"]
            self.assertEqual(why.startswith(check.HOST_FAILURES), ticks == 100)
            self.assertEqual(check.reason(why), ticks == 100)
            if wait > 10_000_000:
                self.assertFalse(
                    check.reason(why.replace(prefix, "competing CPU activity"))
                )

    def test_tick_discrepancy_boundary(self):
        for ticks in (91, 92, 108, 109):
            why = f"CPU tick discrepancy cpu31 {ticks} {SECOND}"
            self.assertEqual(check.reason(why), ticks in (91, 109))
            self.assertFalse(check.reason(why.replace("cpu31", "cpu32")))
