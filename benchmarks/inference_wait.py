"""Keep inference-thread scheduler observations alongside the paired times."""

from trial import wait_ok


class InferenceWait:
    """Check full half-second windows of timed execution and the whole comparison."""

    def __init__(self, cpu, reject):
        self.cpu, self.reject = cpu, reject
        self.samples = []
        self.elapsed, self.wait = 0, 0
        self.total, self.stalled = 0, 0

    def sample(self, elapsed, wait):
        if (
            type(elapsed) is not int
            or type(wait) is not int
            or elapsed <= 0
            or wait < 0
        ):
            raise ValueError("invalid inference thread counters")
        self.samples.append([elapsed, wait])
        self.elapsed += elapsed
        self.wait += wait
        self.total += elapsed
        self.stalled += wait
        if self.elapsed >= 500_000_000:
            self.check("window", self.elapsed, self.wait)
            self.elapsed, self.wait = 0, 0

    def check(self, where, elapsed, wait):
        if not wait_ok({"elapsed_ns": elapsed, "wait_ns": wait}):
            self.reject(
                f"inference CPU contention in {where}: {wait} ns of {elapsed} ns"
            )

    def finish(self):
        self.check("comparison", self.total, self.stalled)
        return self.samples


def verify_samples(stats, rows, arms):
    """Replay preflight, calibration, warmup and the 60 timed samples."""

    def fail(why):
        raise ValueError(why)

    watch = InferenceWait(None, fail)
    samples = stats["inference_ns"]
    if len(samples) != 66 or stats["repetitions"] != 1 or len(rows) != 30:
        fail("expected 66 inference samples per comparison")
    for elapsed, wait in samples:
        watch.sample(elapsed, wait)
    watch.finish()
    if min(samples[i][0] for i in (2, 3)) < 500000:
        fail("inference calibration")
    ordered = []
    for row in rows:
        if row["first"] not in arms:
            fail("unknown first inference command")
        values = [int(row["baseline_ns"]), int(row["candidate_ns"])]
        ordered.extend(values if row["first"] == arms[0] else reversed(values))
    if ordered != [ns for ns, _ in samples[6:]]:
        fail("inference samples disagree with paired CSV")
