"""Check the T4 arithmetic in one unrolled body against a force recurrence.

Treat each shared load as a symbolic source particle and each stored
component as a loop-carried accumulator. Trust cuobjdump and instruction
meanings. This does not verify pointer setup, memory, synchronization,
outer control flow, live machine bytes or scheduling.
"""

import re
from collections import Counter

from direct_graph import check, destination, expected, parse, product

SOFT = "0.000244140625"
BIAS = "4.4408920985006261617e-15"
CONSTANT = {"0x3e900000": "9/32", "0x3ee00000": "7/16", "0x3f000000": "0.5"}


def add(a, b):
    return ("FADD", *sorted((a, b), key=repr))


def inverse(d, arm):
    if arm in (1, 2):
        return expected(d, 2, False)
    if arm == 4:
        return expected(d, 3, False)
    g = ("MUFU.RSQ", d)
    if arm == 6:
        return g
    check(arm == 3, "unexpected force arm")
    s = product("FMUL", d, g)
    e = product("FFMA", d, g, ("-", s))
    t = product("FFMA", ("-", s), g, "1")
    r = product("FFMA", ("-", e), g, t)
    v = product("FFMA", "7/16", t, "0.5")
    return product("FFMA", v, product("FMUL", g, r), g)


def recurrence(arm, n):
    totals = [("sum", i) for i in range(3)]
    distances = []
    for j in range(n):
        delta = [add(("source", j, i), ("-", ("target", i))) for i in range(3)]
        d = SOFT
        for value in reversed(delta):
            d = product("FFMA", value, value, d)
        distances.append(d)
        g = inverse(d, arm)
        cube = product("FMUL", g, product("FMUL", g, g))
        scale = product("FMUL", ("source", j, 3), cube)
        totals = [
            product("FFMA", v, scale, a) for v, a in zip(delta, totals, strict=True)
        ]
    return distances, totals


def trace(rows, arm, tile, n):
    before, after = [i for i, op in enumerate(rows) if op == "BAR.SYNC 0x0"]
    body = rows[before + 1 : after]
    outputs = [r.split(", ") for r in rows[after:] if r.startswith("STG.E.SYS ")]
    check(
        all(
            re.fullmatch(r"STG.E.SYS \[R\d+\]", outputs[0][0])
            and outputs[j][0] == outputs[0][0][:-1] + f"+{hex(j * 4)}]"
            for j in (1, 2)
        ),
        "component stores",
    )
    stores = [r[1] for r in outputs]
    check(len(set(stores)) == len(stores) == 3, "three accumulator registers")
    for dest in stores:
        destination("FFMA", dest, force=True)
    totals = {dest: ("sum", i) for i, dest in enumerate(stores)}
    env: dict[str, str | tuple] = {f"R{i + 4}": ("target", i) for i in range(3)}
    check("LDG.E.128.CONSTANT.SYS R4, [R4]" in rows[:before], "target")
    check(not totals.keys() & env.keys(), "input overlaps sum")
    env.update(totals)
    distances, want = recurrence(arm, n)
    pred = {}
    offsets = set()
    half = 8 * n
    check(f"MOV R7, {hex(half)}" in rows[:before], "initial offset")
    if tile == 128:
        check("UMOV UR4, URZ" in rows[:before], "initial shared base")
    advanced = False
    step = 16 * n
    point = 0 if tile == 128 else half

    def read(r):
        if r.startswith("-"):
            return ("-", read(r[1:]))
        if r in (SOFT, BIAS, "1", "0.5", "16777216", "4096"):
            return r
        check(r in env, ("unbound input", r))
        return env[r]

    for row in body[:-1]:
        op, data = row.split(" ", 1)
        if op.startswith("@!"):
            check(
                arm == 1
                and pred.get(op[2:]) in distances
                and data.startswith("FMUL ")
                and data.endswith(", 4096"),
                "normal-only predication",
            )
            destination("FMUL", data.split(" ", 1)[1].split(", ")[0], force=True)
            continue
        dst, *args = data.split(", ")
        destination(op, dst, force=True)
        if op == "LDS.U.128":
            base = "UR4" if tile == 128 else "R7"
            address = re.fullmatch(r"\[" + base + r"(?:\+(-?0x[0-9a-f]+))?\]", args[0])
            if address is None:
                raise ValueError("shared tile offset")
            offset = point + int(address[1] or "0", 0)
            check(
                0 <= offset < step and offset % 16 == 0 and offset not in offsets,
                "source order",
            )
            offsets.add(offset)
            for i in range(4):
                env[f"R{int(dst[1:]) + i}"] = ("source", offset // 16, i)
        elif op == "MOV":
            check(args[0] in CONSTANT, "coefficient")
            env[dst] = CONSTANT[args[0]]
        elif op in ("IADD3", "UIADD3"):
            check(
                (op, dst, args)
                in (
                    ("IADD3", "R7", ["R7", hex(step), "RZ"]),
                    ("UIADD3", "UR4", ["UR4", hex(step), "URZ"]),
                ),
                "advance",
            )
            if dst == "R7":
                check(not advanced, "extra increment")
                advanced = True
            if dst == ("UR4" if tile == 128 else "R7"):
                point += step
        elif op == "ISETP.NE.AND":
            check(
                advanced and args == ["PT", "R7", hex(tile * 16 + half), "PT"],
                "trip count",
            )
            pred[dst] = "loop"
        elif op == "FADD":
            env[dst] = add(*map(read, args))
        elif op in ("FFMA", "FMUL", "FMUL.RP"):
            check(len(args) == (3 if op == "FFMA" else 2), "floating arity")
            env[dst] = product(op, *map(read, args))
        elif op == "MUFU.RSQ":
            env[dst] = (op, read(args[0]))
        elif op == "FSETP.GEU.AND":
            pt, source, bound, guard = args
            check(
                arm == 1
                and pt == guard == "PT"
                and source.startswith("|")
                and source.endswith("|")
                and bound == "1.175494350822287508e-38",
                "domain test",
            )
            pred[dst] = read(source[1:-1])
            check(pred[dst] in distances, "test normal squared distance")
        elif op == "FSEL":
            _, value, selector = args
            check(
                arm == 1
                and selector.startswith("!P")
                and pred.get(selector[1:]) == read(value),
                "select normal distance",
            )
            env[dst] = read(value)
        else:
            raise ValueError(f"unmodeled force instruction {row}")
    branch = body[-1].split()
    check(
        branch[0].startswith("@P")
        and pred.get(branch[0][1:]) == "loop"
        and branch[1:] == ["BRA", hex(16 * (before + 1))],
        "feedback",
    )
    check(
        len(offsets) == n and point == step + (0 if tile == 128 else half), "tile reads"
    )
    check([env[s] for s in stores] == want, "force arithmetic graph")
    check(
        all(env[f"R{i + 4}"] == ("target", i) for i in range(3)), "overwritten target"
    )


def validate(sass):
    seen = set()
    for block in sass.split("Function : ")[1:]:
        header = block.splitlines()[0]
        m = re.search(r"5forceILNS_3ArmE(\d+)ELi(\d+)ELi(\d+)E", header)
        if not m:
            continue
        key = arm, tile, n = tuple(map(int, m.groups()))
        check(
            key not in seen and arm < 7 and (tile, n) in ((128, 4), (256, 8)),
            "kernel geometry",
        )
        seen.add(key)
        rows = parse(block)
        ops = Counter(row.split()[0] for row in rows)
        check(
            ops["BAR.SYNC"] == 2
            and ops["LDS.U.128"] == n
            and ops["STS.128"] == 1
            and ops["STG.E.SYS"] == 3,
            "tile structure",
        )
        # For the library comparators just audit static signatures.
        if arm == 0:
            check(
                ops["MUFU.RSQ"] == n
                and ops["FFMA"] == 11 * n
                and ops["LOP3.LUT"] == 2 * n
                and ops["FSETP.GEU.AND"] == n
                and ops["BSYNC"] == n
                and any("0x3ec00000" in r for r in rows),
                "native arm",
            )
        elif arm == 5:
            check(
                ops["MUFU.RSQ"] == 0
                and ops["DFMA"] > n
                and ops["F2F.F32.F64"] == n
                and ops["F2F.F64.F32"] == n,
                "wide arm",
            )
        else:
            trace(rows, arm, tile, n)
    check(len(seen) == 14, "missing force kernel")
