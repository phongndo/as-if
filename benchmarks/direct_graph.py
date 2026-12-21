"""Check a narrow subset of cuobjdump's sm_75 text against a dataflow specification.

Check register dependencies, explicit rounding modifiers, selection of the
scaled slow path, and feedback in the positive root benchmark. This trusts
the disassembler and the documented instruction meanings. It cannot certify
memory addressing, actual instruction encodings or runtime scheduling.
"""

import re


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def destination(op, dst, *, force=False):
    """Admit only ordinary writable names in these sm_75 bodies.

    A symbolic store into RZ would invent a data dependency. Likewise PT
    is a constant, and the force inner-loop counter R7 is modeled outside
    its arithmetic environment. Check all words of vector destinations.
    """
    if op in ("FSETP.GEU.AND", "ISETP.NE.AND"):
        check(re.fullmatch("P[0-6]", dst), ("predicate destination", op, dst))
        return
    if force and op == "UIADD3":
        check(dst == "UR4", "shared pointer destination")
        return
    check(re.fullmatch("R(0|[1-9][0-9]{0,2})", dst), ("register destination", op, dst))
    reg = int(dst[1:])
    words = {"LDS.U.128": 4, "IMAD.WIDE.U32": 2}.get(op, 1)
    check(reg + words <= 255 and reg % words == 0, ("register span", op, dst))
    if force and op != "IADD3":
        check(7 not in range(reg, reg + words), "clobbered force counter")


def product(op, x, y, *rest):
    # Multiplication commutes for the finite numbers in this contract.
    negative = False
    operands = []
    for v in (x, y):
        if isinstance(v, tuple) and v[0] == "-":
            negative = not negative
            v = v[1]
        operands.append(v)
    return (op, negative, *sorted(operands, key=repr), *rest)


def expected(x, arm, tiny):
    g = ("MUFU.RSQ", product("FMUL", x, "16777216") if tiny else x)
    if tiny:
        g = product("FMUL", g, "4096")
    s = product("FMUL", x, g)
    e = product("FFMA", x, g, ("-", s))
    t = product("FFMA", ("-", s), g, "1")
    r = product("FFMA", ("-", e), g, t)
    if arm == 3:
        u = product("FFMA", r, "0.5", "4.4408920985006261617e-15")
    else:
        v = product("FFMA", "9/32", t, "0.5")
        u = product("FMUL.RP", r, v)
    return product("FFMA", g, u, g)


def parse(text):
    rows = re.findall(r"/\*([0-9a-f]{4,})\*/\s+([^;]+);", text)
    result = []
    for pc, row in rows:
        check(int(pc, 16) == 16 * len(result), "instruction offset")
        result.append(" ".join(row.replace(".reuse", "").split()))
        if result[-1] == "EXIT":
            return result
    raise ValueError("missing exit")


def loop_range(rows, lanes):
    """Separate one feedback body from pointer setup and final stores."""
    br = [(i, s) for i, s in enumerate(rows) if "BRA " in s]
    if lanes == 0:
        check(not br, "unexpected branch")
        return 0, len(rows)
    check(len(br) == 1, "loop branch count")
    pc, branch = br[0]
    match = re.fullmatch(r"@P0 BRA (0x[0-9a-f]+)", branch)
    if match is None:
        raise ValueError("back edge")
    target = int(match[1], 16)
    check(target % 16 == 0 and 0 < target // 16 < pc, "loop entry")
    return target // 16, pc


def trace(rows, arm, lanes, tiny):
    tiny = {("input", i): flag for i, flag in enumerate(tiny)}
    first, last = loop_range(rows, lanes)
    env = {}
    predicates = {}
    initial = []
    stores = []
    increments = []
    carried = {}
    exit_test = None

    def read(name):
        if name.startswith("-"):
            return ("-", read(name[1:]))
        if name in ("0.5", "1", "16777216", "4096", "4.4408920985006261617e-15"):
            return name
        check(name in env, ("unbound operand", name))
        return env[name]

    for pc, row in enumerate(rows):
        in_loop = lanes and first <= pc < last
        if lanes and pc == first:
            check(len(initial) == lanes, "loop input count")
            for i, reg in enumerate(initial):
                check(env.get(reg) == ("input", i), "overwritten loop input")
            predicates.clear()
            carried = dict(env)
        if lanes and pc == last:
            check(
                exit_test is not None and predicates.get("P0") == "loop",
                "back edge predicate",
            )
            # Read-only coefficients and each feedback lane survive
            # every iteration. The loop counter is checked separately.
            check(increments == [exit_test], "loop counter")
            check(
                carried.get(exit_test) == 0 and env.get(exit_test) == 1,
                "loop initialization",
            )
            for reg, v in carried.items():
                if reg in initial:
                    lane = ("input", initial.index(reg))
                    check(
                        env.get(reg) == expected(lane, arm, tiny[lane]), "feedback lane"
                    )
                elif reg != exit_test:
                    check(env.get(reg) == v, "overwritten constant")
            continue
        predicate = None
        if row.startswith("@"):
            qualifier, row = row.split(" ", 1)
            check(
                qualifier.startswith("@!P") and row.startswith("FMUL "), "predication"
            )
            predicate = predicates.get(qualifier[2:])
            check(type(predicate) is bool, "unknown predicate")
        if row == "EXIT":
            continue
        op, data = row.split(" ", 1)
        dst, *args = data.split(", ")
        if op != "STG.E.SYS":
            destination(op, dst)
        if op in {"IMAD", "S2R", "IMAD.WIDE.U32", "LEA", "LEA.HI.SX32", "LEA.HI.X"} or (
            op == "IADD3" and not in_loop
        ):
            check(not in_loop, "addressing in body")
            env.pop(dst, None)
            if op == "IMAD.WIDE.U32":
                env.pop("R" + str(int(dst[1:]) + 1), None)
        elif op == "MOV":
            if args == ["RZ"]:
                env[dst] = 0
            elif args[0] in ("0x3f000000", "0x3e900000"):
                env[dst] = {"0x3f000000": "0.5", "0x3e900000": "9/32"}[args[0]]
            else:
                check(not initial and not in_loop, "unexpected move")
                env.pop(dst, None)
        elif op == "LDG.E.SYS":
            check((not lanes or pc < first) and dst not in initial, "load placement")
            env[dst] = ("input", len(initial))
            initial.append(dst)
        elif op == "STG.E.SYS":
            check(not lanes or pc > last, "store in loop")
            stores.append(read(args[0]))
        elif op == "FSETP.GEU.AND":
            pt, src, threshold, guard = args
            check(
                pt == guard == "PT"
                and threshold == "1.175494350822287508e-38"
                and src.startswith("|")
                and src.endswith("|"),
                "normal test",
            )
            predicates[dst] = not tiny[read(src[1:-1])]
        elif op == "FSEL":
            x, y, p = args
            check(p.startswith("!P") and type(predicates.get(p[1:])) is bool, "select")
            env[dst] = read(y if predicates[p[1:]] else x)
        elif op == "MUFU.RSQ":
            env[dst] = (op, read(args[0]))
        elif op in ("FFMA", "FMUL", "FMUL.RP"):
            check(len(args) == (3 if op == "FFMA" else 2), "arity")
            term = product(op, *map(read, args))
            if not predicate:
                env[dst] = term
        elif op == "IADD3":
            check(in_loop and args == [dst, "0x1", "RZ"], "counter increment")
            env[dst] = read(dst) + 1
            increments.append(dst)
        elif op == "ISETP.NE.AND":
            check(in_loop and exit_test is None and dst == "P0", "iteration test")
            exit_test = args[1]
            check(
                args == ["PT", exit_test, hex(256 // lanes), "PT"]
                and read(exit_test) == 1,
                "trip count",
            )
            predicates[dst] = "loop"
        else:
            raise ValueError(f"unmodeled instruction {op}")
    check(len(initial) == len(stores) == (lanes or 1), "stream count")
    check(stores == [expected(i, arm, b) for i, b in tiny.items()], "stored root graph")


def validate(sass):
    checked = set()
    for block in sass.split("Function : ")[1:]:
        title = block.splitlines()[0]
        match = re.search(r"(chain|pointwise)ILNS_3ArmE([123])E(?:Li([14])E)?", title)
        if not match:
            continue
        arm, lanes = int(match[2]), int(match[3] or 0)
        check((match[1] == "chain") == bool(lanes), "signature")
        check((arm, lanes) not in checked, "duplicate device function")
        rows = parse(block)
        # Choose all subnormal/normal input combinations in the first
        # iteration. Subsequent inputs are normal.
        n = lanes or 1
        for mask in range(1 if arm == 2 else 1 << n):
            trace(rows, arm, lanes, [bool(mask >> i & 1) for i in range(n)])
        checked.add((arm, lanes))
    check(
        checked == {(a, n) for a in (1, 2, 3) for n in (0, 1, 4)}, "device function set"
    )
