"""Replay the first linked-filter attempt through its failed clock check.

Keep the terminal part excluded throughout. No performance decision is
available, even for the first CPU, since the protocol needs both sessions.
"""

import json

import ndimage_linked_evidence as reader
import parts
import record
import resample
import study_series
from record import require, unique_fields
from scipy_ndimage import plan

IDENTITY = {
    "revision": "30262a730a240ba5264c8a50d9d76edb28bc1034",
    "artifacts": "6feb27f80853850198a4046190c2f0d9182d2048f006f9f275b201ddfc40dedc",
}
REASON = "inconsistent end time"
REFUSAL = (14, 25)


def original(cpu, i, files):
    """Replay the original schema, which recorded end time in whole seconds."""
    failed = (cpu, i) == REFUSAL
    if failed:
        m = json.loads(files["manifest.json"], object_pairs_hook=unique_fields)
        record.check_build(m)
        require(
            set(files) == {"manifest.json"} | {name + ".csv" for name in m["runs"]},
            "refused part inventory",
        )
        for name, stats in m["runs"].items():
            record.comparison(
                name, stats, record.measurements(files[name + ".csv"], name)
            )
    else:
        m = record.validate(files)
    cells = plan.schedule(cpu)[i]
    meta = {"status": "excluded", "reason": REASON} if failed else {}
    study_series.environment(
        plan,
        m,
        cpu,
        i,
        IDENTITY,
        plan.copy_keys(cells),
        controls=plan.controls(cells),
        **meta,
    )
    if failed:
        check_refusal(m)
    try:
        reader.replay_cells(files, m, cells, cpu, i)
    except ValueError as exc:
        if not failed or str(exc) != REASON:
            raise
    else:
        require(not failed, "refusal no longer reproduced")
    return (
        m["utc_start_ns"],
        m["utc_start_ns"] + m["activity"]["elapsed_ns"],
        set(m["copies"].values()),
        len(cells),
    )


def check_refusal(m):
    require(
        m["status"] == "excluded"
        and m["reason"] == REASON
        and m["utc_start_ns"] == 1798284830587047070
        and m["activity"]["elapsed_ns"] == 2413925634
        and m["utc_end"] == "2026-12-26T11:33:52Z",
        "wrong terminal observation",
    )


def main():
    resample.use()
    previous = 0
    seen = set()
    for cpu, count in ((11, 101), (14, 26)):
        path = reader.ROOT / f"ndimage-linked-refused-{cpu}.tar.gz"
        series, excluded = parts.load_parts(path, lambda files: files)
        require(len(series) == count and not excluded, "incomplete refused archive")
        cells = 0
        for i, files in enumerate(series):
            start, stop, copies, size = original(cpu, i, files)
            require(previous <= start, "overlapping parts")
            require(seen.isdisjoint(copies), "reused image copy")
            previous = stop
            seen.update(copies)
            cells += size
        print(f"Original linked filters CPU {cpu} recorded parts={count} cells={cells}")
    print(
        "Refused CPU 14 part 25: projected UTC end 11:33:53.000972704, recorded second 11:33:52"
    )
    print("No timing estimate from either session")


if __name__ == "__main__":
    main()
