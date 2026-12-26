"""Faults must fail for the intended reason, before any sweep total."""

import os
from subprocess import run


def check(argv, status, output, *, join=False):
    env = os.environ.copy()
    env.pop("TEST_FAILED_JOIN", None)
    if join:
        env["TEST_FAILED_JOIN"] = "1"
    result = run(argv, check=False, env=env, capture_output=True, text=True, timeout=30)
    transcript = result.stdout + result.stderr
    if (
        result.returncode != status
        or any(transcript.count(line) != 1 for line in output)
        or "ALL-2^32 " in transcript
        or "f32 all-2^32" in transcript
        or "LLVM sweep " in transcript
    ):
        raise ValueError(f"unexpected worker result for {argv} (join={join}): {result}")


def main():
    control = "build/thread-control"
    missing = "Incomplete sweep (missing worker completion)"
    check([control, "ok"], 0, ["completed both workers and reused a slot"])
    for case in ("swap", "null", "stale", "error"):
        check([control, case], 1, [missing])
    check([control, "cancel"], 1, ["pthread_join returned 0, canceled=1"])
    print(
        "Thread completion, reuse, cross-wiring, early return and cancellation checked"
    )

    for fault in ("create", "join"):
        check(
            ["build/fail-threads", "--all"],
            1,
            [
                f"injected {fault} failure",
                f"Incomplete sweep (pthread_{fault} returned",
            ],
            join=fault == "join",
        )
    print("Scalar driver rejected launch and join errors before totals")
    check(
        ["build/absent-workers"],
        1,
        [missing, "fault injection starts=16 joins=1 executed=0"],
    )
    print("LLVM reciprocal root driver rejected simulated success with zero workers")
    domain = "build/sweep-domain-control"
    check([domain, "silent"], 1, ["worker 1 did not report differences"])
    check(
        [domain, "mismatch"], 1, ["worker 15 differences=1 input=0x0000003f kernel=5"]
    )
    print("LLVM sweep controls rejected a missing report and a last-worker mismatch")
    check([domain, "count"], 1, ["candidate vs reference actual=17 expected=16 n=64"])
    check([domain, "range"], 1, ["candidate vs reference actual=65 expected=65 n=64"])
    print("LLVM sweep controls rejected different and out-of-range array counts")


if __name__ == "__main__":
    main()
