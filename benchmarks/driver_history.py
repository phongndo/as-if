"""Recover the source bytes pinned by historical timing archives.

The ordered and exponential trials share the same pinned source. Undo
only the four UTC edits in memory. Callers must then compare the entire
file against the original manifest, including all timing and load checks.
"""

import sys
from pathlib import Path

from record import require

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.math32_history import before_shift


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


def exponential_source(name, data):
    """The paired trial pins the earlier ledger reader as well as its C inputs."""
    if name != "tests/kernels/expf/ledger.py":
        return before_shift(name, before_utc_change(name, data))
    edits = (
        (b"import sys\n", b""),
        (
            (
                b"sys.path.insert(0, str(Path(__file__).resolve().parents[3]))\n"
                b"from tools.math32_history import old_scalar\n\n"
            ),
            b"",
        ),
        (
            b"""    sources = collect.sources()
    if pinned:
        sources = old_scalar(sources)
    require(identity["sources"] == sources,""",
            b'    require(identity["sources"] == collect.sources(),',
        ),
        (
            b'        host = collect.identity()\n        host["sources"] = old_scalar(host["sources"])\n',
            b"",
        ),
        (
            b'json.loads(ledger["environment"]) == host,',
            b'json.loads(ledger["environment"]) == collect.identity(),',
        ),
    )
    for current, original in edits:
        require(data.count(current) == 1, f"missing or changed history in {name}")
        data = data.replace(current, original)
    return data
