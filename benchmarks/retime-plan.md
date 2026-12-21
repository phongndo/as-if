# Repeating three x86 studies on z

Written before the runs, on 2026-12-21.

**Question.** Do the archived ratios of the [root filters](root-plan.md), the
[late inverse root](staged-plan.md#third-x86-test-with-automatic-llvm-lowering) and the
[one-FMA BF16 kernels](bfone-plan.md) repeat on the same machine at the current
revision? Each was measured once, in one session per suite.

- Machine, compiler, flags, inputs, sizes, seeds, link orders and pairs are those of
  the three plans. The drivers are unchanged. The primary comparison of each plan
  stays primary.
- Run `make bench-root`, `make bench-bfone` and `make bench-late` first. They compare
  every output byte.
- Suites: all six of `root.py`, `staged.py --late`, all eleven of `bfone.py`. CPU 11
  for the first and last and CPU 14 for the second, as before.
- One session per suite, on a clean revision, under the
  [host limits](README.md#host-activity). Repeat a session only if the driver rejects
  it, and list each rejection. Never repeat one because of its ratios.
- A comparison has six cells (three seeds, two link orders). [`retime.py`](retime.py)
  compares the range of the six medians with the archived range. It reports ranges
  that do not overlap, and any comparison that changes between faster, slower and
  mixed (some cells on each side of one).

This repeats one machine. It says nothing about another CPU.
