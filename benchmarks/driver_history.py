"""Restore the clock reads in drivers from before the UTC amendment.

The ordered and exponential trials share the same pinned source. Undo
only the four UTC edits in memory. Callers must then compare the entire
file against the original manifest, including all timing and load checks.
"""

from record import require


def before_utc_change(path: str, data: bytes) -> bytes:
    if path != "benchmarks/trial.py":
        return data
    old_time = b'time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())'
    edits = (
        (
            b'''def utc_second(ns: int) -> str:
    """Convert the sampled clock. An implicit gmtime() can lag time_ns()."""
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(ns // 10**9))


''',
            b"",
        ),
        (
            b'"utc_start": utc_second(time.time_ns()),',
            b'"utc_start": ' + old_time + b",",
        ),
        (
            b"def finish(self, *, verify=None, record_end_ns=False):",
            b"def finish(self, *, verify=None):",
        ),
        (
            b"""        # Read real time once, after the last monotonic scheduler sample.
        # Keep both representations tied to the same observation.
        end = time.time_ns()
        self.metadata["utc_end"] = utc_second(end)
        if record_end_ns:
            self.metadata["utc_end_ns"] = end""",
            b'        self.metadata["utc_end"] = ' + old_time,
        ),
    )
    for current, original in edits:
        require(data.count(current) == 1, f"missing or changed UTC sampling in {path}")
        data = data.replace(current, original)
    return data
