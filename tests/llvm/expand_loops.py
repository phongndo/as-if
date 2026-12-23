"""Expand every loop of a function into one copy of its blocks for each iteration.

The pinned Alive2 does not unroll nested loops, and the unrolling passes of LLVM simplify:
they fold `mul 0, poison` and drop loads without uses, which can hide a fault. This
expansion only copies and renames. The input must be in LCSSA form, have reducible loops
and a name for every value and block: run `lcssa,instnamer` first.
"""

import re

VALUE = re.compile(r"%[\w.$-]+")
TARGET = re.compile(r"label %([\w.$-]+)")
PAIR = re.compile(r"\[ (.*?), %([\w.$-]+) \]")


def parse(body):
    blocks = {}
    for line in body.splitlines():
        line = line.split(" ;")[0].split("; preds")[0].rstrip()
        if m := re.match(r"([\w.$-]+):$", line):
            last = blocks[m[1]] = []
        elif line:
            last.append(line)
    return blocks


def find_loops(blocks, after):
    """The blocks of each loop, by its header"""
    loops, path, seen = {}, set(), set()

    def visit(b):
        seen.add(b)
        path.add(b)
        for s in after[b]:
            if s in path:
                inside, work = loops.setdefault(s, {s}), [b]
                while work:
                    if (x := work.pop()) not in inside:
                        inside.add(x)
                        work += [p for p in blocks if x in after[p]]
            elif s not in seen:
                visit(s)
        path.remove(b)

    visit(next(iter(blocks)))
    return loops


def expand(ir, most, sink):
    """At most `most` iterations of every loop. A path that needs more runs into `sink`."""
    head, rest = ir.split("\ndefine ", 1)
    first, rest = rest.split("\n", 1)
    body, tail = rest.split("\n}", 1)
    blocks = parse(body)
    after = {b: TARGET.findall(lines[-1]) for b, lines in blocks.items()}
    loops = find_loops(blocks, after)
    home = {}
    for b, lines in blocks.items():
        for line in lines:
            if m := re.match(r"  (%\S+) = ", line):
                home[m[1]] = b

    # A copy is a block with the iteration of every loop around it.
    def around(b, turn):
        return tuple((h, turn[h]) for h in loops if b in loops[h])

    def label(b, turn):
        return b + "".join(f".{n}" for _, n in turn)

    def rename(text, turn):
        def one(m):
            if m[0] not in home:
                return m[0]
            # A KeyError here is a use outside of the loop: the input is not in LCSSA form.
            return m[0] + "".join(f".{n}" for _, n in around(home[m[0]], dict(turn)))

        return VALUE.sub(one, text)

    start = (next(iter(blocks)), ())
    copies, edges, into = [start], {}, {}
    for b, turn in copies:
        for s in after[b]:
            now = {h: 0 for h in loops} | dict(turn)
            if s in loops and b in loops[s]:
                now[s] += 1
                now |= {h: 0 for h in loops if h != s and h in loops[s]}
            to = (s, around(s, now))
            if any(n >= most for _, n in to[1]):
                edges[b, turn, s] = "sink"
                continue
            edges[b, turn, s] = label(*to)
            into.setdefault(to, []).append((b, turn))
            if to not in copies:
                copies.append(to)

    out = []
    for b, turn in copies:
        out.append(f"{label(b, turn)}:")
        for line in blocks[b]:
            if m := re.match(r"  (%\S+) = phi (.*?) \[", line):
                pairs = [
                    f"[ {rename(v, u)}, %{label(q, u)} ]"
                    for v, p in PAIR.findall(line)
                    for q, u in into[b, turn]
                    if q == p
                ]
                line = f"  {rename(m[1], turn)} = phi {m[2]} {', '.join(pairs)}"
            elif "label %" in line:
                cond = rename(line.split("label %")[0], turn)
                goes = [f"label %{edges[b, turn, s]}" for s in after[b]]
                line = cond + ", ".join(goes)
            else:
                line = rename(line, turn)
            out.append(line)
    text = "\n".join([*out, "sink:", f"  {sink}"])
    return f"{head}\ndefine {first}\n{text}\n}}{tail}"
