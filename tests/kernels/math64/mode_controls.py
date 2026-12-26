"""Challenge the rounding-mode driver with a small, observable callback."""

import subprocess
import tempfile
from pathlib import Path

from run import FLAGS, HERE

# Observe the register *inside* the callback, independently of the driver's
# completion counters. Derive the expected order without using WAYS.
PROBE = r"""
#define _DEFAULT_SOURCE
#include "modes.h"

static unsigned int calls;
static int stall_in_call;

static void ticks(int n) {
    while (n--) if (raise(SIGVTALRM)) exit(2);
}

static void stall(void) {
    /* The handler must leave pending stdio alone. */
    fputs("buffered output", stdout);
    ticks(1);
    exit(2);
}

static uint64_t probe(const uint64_t *args) {
    const unsigned int bits[] = {0, DOWN, UP, ZERO};
    unsigned int want = bits[calls % 4] | (calls % 8 < 4 ? 0 : FLUSH);
    if ((control() & (UP | DOWN | FLUSH)) != want || *args != calls / 8) {
        puts("wrong control word or input inside the callback");
        exit(2);
    }
    /* One tick sees progress, then nine see none. Every call must reset
     * the watchdog, even within one input's eight environments. */
    ticks(10);
    if (stall_in_call && calls == 14) stall();
    ++calls;
    return *args;
}

asif_function asif_functions[] = {{"probe", probe, 0, {0}}};
const size_t asif_function_count = 1;

int main(int argc, char **argv) {
    asif_watch();
    /* Check the real timer, then deliver signals deterministically. */
    const struct itimerval off = {{0, 0}, {0, 0}};
    struct itimerval timer;
    if (setitimer(ITIMER_VIRTUAL, &off, &timer) || timer.it_interval.tv_sec != 1 ||
        timer.it_interval.tv_usec || !(timer.it_value.tv_sec || timer.it_value.tv_usec))
        return 2;
    stall_in_call = argc == 2 && !strcmp(argv[1], "public");
    unsigned int original = control() & (UP | DOWN | FLUSH);
    for (uint64_t i = 0; i < 2; ++i) {
        asif_watch_input("probe", &i, 1);
        asif_modes("probe", &i);
    }
    if (argc == 2 && !strcmp(argv[1], "helper")) {
        uint64_t words[] = {0, 0x1234abcd, UINT64_MAX};
        asif_watch_input("the exact step after a wrong guess", words, 3);
        words[0] = 1;
        ticks(10);
        stall();
    }
    if (asif_modes_report()) return 1;
    if (calls != 16 || (control() & (UP | DOWN | FLUSH)) != original) return 2;
    return 0;
}
"""


def check(root, header, code, message):
    (root / "modes.h").write_text(header)
    exe = root / "driver"
    subprocess.run(["clang", *FLAGS, root / "probe.c", "-o", exe], check=True)
    run = subprocess.run([exe], check=False, capture_output=True, text=True, timeout=10)
    if run.returncode != code or message not in run.stdout.splitlines():
        raise ValueError(f"expected {code} and {message!r}, got {run!r}")
    return exe


def check_stall(exe, where, detail):
    run = subprocess.run(
        [exe, where], check=False, capture_output=True, text=True, timeout=10
    )
    expected = f"no result within 10 seconds\nstopped at the input {detail}\n"
    if run.returncode != 1 or run.stdout != expected or run.stderr:
        raise ValueError(f"expected watchdog exit 1 and {expected!r}, got {run!r}")


def main():
    header = (HERE / "modes.h").read_text()
    # Only mutate the real call loop, leaving the preflight checks intact.
    intro, marker, loop = header.partition("void asif_modes(")
    if not marker:
        raise ValueError("missing mode loop")
    defects = [
        (
            "k < WAY_COUNT; k++) {\n            progress();",
            "k < WAY_COUNT - (asif_functions[i].inputs == 2); k++) {\n            progress();",
            "probe: 1 of 2 calls completed in toward zero, without subnormal numbers",
        ),
        (
            "set_control(usual | WAYS[k].bits);",
            "set_control(usual);",
            "wrong environment before probe, expected downward",
        ),
        (
            "asif_functions[i].completed[k]++;",
            "if (asif_functions[i].inputs != 2 || k != 3) asif_functions[i].completed[k]++;",
            "probe: 1 of 2 calls completed in toward zero",
        ),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "probe.c").write_text(PROBE)
        exe = check(root, header, 0, "probe: 2 inputs in each of 8 environments")
        check_stall(
            exe, "public", "probe(1), rounding upward, without subnormal numbers"
        )
        check_stall(
            exe,
            "helper",
            "the exact step after a wrong guess(0, 1234abcd, ffffffffffffffff)",
        )
        # Both architectures have a different definition of ZERO. In each
        # case ordinary 1/3 and -1/3 cannot distinguish it from nearest.
        check(
            root,
            header.replace("ZERO = 3 <<", "ZERO = 0 <<"),
            1,
            "this processor does not round toward zero",
        )
        for old, new, message in defects:
            if loop.count(old) != 1:
                raise ValueError(f"cannot plant a unique fault for {old!r}")
            check(root, intro + marker + loop.replace(old, new), 1, message)
    print("Mode controls checked 16 calls and rejected 4 driver faults")
    print("Watchdog checked the idle cutoff, public mode and helper input")


if __name__ == "__main__":
    main()
