"""Modules for the decline rules of the changed passes, as HLO text.

NAME.CARD.no must stay as it is, and NAME.CARD.yes is its nearest neighbour, which
must change. NAME.CARD.main must come out as from XLA main. The scatters have their
own kinds, because main changes most of them too.
"""

import re

N = 1 << 17
TOTAL = ", order=TOTAL"
ROWS = (
    "update_window_dims={1}, inserted_window_dims={0}, "
    "scatter_dims_to_operand_dims={0}, index_vector_dim=1"
)


def shape(dims, kind):
    layout = ",".join(map(str, reversed(range(len(dims)))))
    return f"{kind}[{','.join(map(str, dims))}]{{{layout}}}"


def module(comparator, types, dim, stable):
    out = f"({', '.join(types)})" if len(types) > 1 else types[0]
    names = ", ".join(f"in{i}" for i in range(len(types)))
    flag = ", is_stable=true" if stable else ""
    lines = [
        f"HloModule m, entry_computation_layout={{({', '.join(types)})->{out}}}",
        "",
        comparator,
        "ENTRY main {",
        *(f"  in{i} = {t} parameter({i})" for i, t in enumerate(types)),
        f"  ROOT s = {out} sort({names}), dimensions={{{dim}}}{flag}, to_apply=cmp",
        "}",
    ]
    return "\n".join(lines) + "\n"


def two_keys(
    first="s32",
    second=None,
    less="p0, p1",
    less2="p2, p3",
    equal="p0, p1",
    down="LT",
    down2="LT",
    is_equal="EQ",
    orders=("", "", ""),
    root="ROOT r = pred[] or(lt0, a)",
    before="",
):
    """The comparator that JAX writes for two keys, or one with a change."""
    second = second or first
    return f"""cmp {{
  p0 = {first}[] parameter(0)
  p1 = {first}[] parameter(1)
  p2 = {second}[] parameter(2)
  p3 = {second}[] parameter(3)
  p4 = s32[] parameter(4)
  p5 = s32[] parameter(5)
{before}  lt0 = pred[] compare({less}), direction={down}{orders[0]}
  eq0 = pred[] compare({equal}), direction={is_equal}{orders[1]}
  lt1 = pred[] compare({less2}), direction={down2}{orders[2]}
  a = pred[] and(eq0, lt1)
  {root}
}}
"""


def sort2(dims=(N,), dim=0, stable=True, types=("s32", "s32", "s32"), **change):
    change.setdefault("first", types[0])
    change.setdefault("second", types[1])
    return module(two_keys(**change), [shape(dims, t) for t in types], dim, stable)


def sort1(dims, dim=0, key="s32", down="LT", values=(), stable=True, order=""):
    kinds = [key, *values]
    lines = [
        f"  p{i} = {kinds[i // 2]}[] parameter({i})" for i in range(2 * len(kinds))
    ]
    compare = f"  ROOT r = pred[] compare(p0, p1), direction={down}{order}"
    comparator = "\n".join(["cmp {", *lines, compare, "}", ""])
    return module(comparator, [shape(dims, k) for k in kinds], dim, stable)


def dynamic(text, every):
    """The same sort with a size that is known only at run time, of all operands or of the last."""
    for i in range(3) if every else (2,):
        text = re.sub(
            rf"in{i} = (\w+)\[{N}\](\S+) parameter\({i}\)",
            rf"in{i} = \1[<={N}]\2 parameter({i})\n  d{i} = \1[<={N}]\2 copy(in{i})",
            text,
        )
    names = "d0, d1, d2" if every else "in0, in1, d2"
    text = text.replace("sort(in0, in1, in2)", f"sort({names})")
    kinds = r"s32|f32" if every else "f32"
    return re.sub(rf"({kinds})\[{N}\]", rf"\1[<={N}]", text)


def scatter(operand, indices, updates, attributes, index="s32", extra=""):
    return f"""HloModule m

add {{
  a = f32[] parameter(0)
  b = f32[] parameter(1)
  ROOT r = f32[] add(a, b)
}}

ENTRY main {{
  o = f32{operand} parameter(0)
  i = {index}{indices} parameter(1)
  u = f32{updates} parameter(2)
  ROOT s = f32{operand} scatter(o, i, u), {attributes}{extra}, to_apply=add
}}
"""


def window(update, inserted, dims):
    return (
        f"update_window_dims={{{update}}}, inserted_window_dims={{{inserted}}}, "
        f"scatter_dims_to_operand_dims={{{dims}}}, index_vector_dim=1"
    )


def several_keys():
    wide, limit = ("u64", "u64", "s32"), (1 << 31) // 48
    for card in ("t4", "l4"):
        yield "size", card, "yes", sort2()
        yield "size", card, "no", sort2((N - 1,))
        yield "unstable", card, "no", sort2(stable=False)
        yield "rank2", card, "no", sort2((64, N), 1)
        yield "rank2-major", card, "no", sort2((N, 64), 0)
        yield "memory-keys", card, "no", sort2((1 << 26,))
        yield "memory-keys", card, "yes", sort2(((1 << 26) - 1,))
        yield "memory-keys-64", card, "no", sort2((limit + 1,), types=wide)
        yield "memory-keys-64", card, "yes", sort2((limit,), types=wide)
    for name, change in {
        "mixed-directions": {"down2": "GT"},
        "both-down": {"down": "GT", "down2": "GT"},
        "equality-swapped": {"equal": "p1, p0"},
        "operands-swapped": {"less": "p1, p0"},
        "arguments-swapped": {"root": "ROOT r = pred[] or(a, lt0)"},
    }.items():
        yield name, "t4", "yes", sort2(**change)
    for name, change in {
        "first-not-strict": {"down": "LE"},
        "last-not-strict": {"down2": "GE"},
        "last-is-an-equality": {"down2": "EQ"},
        "equality-of-the-other-key": {"equal": "p2, p3"},
        "equality-of-one-side": {"equal": "p0, p0"},
        "not-equal": {"is_equal": "NE"},
        "and-for-or": {"root": "ROOT r = pred[] and(lt0, a)"},
        "xor-for-or": {"root": "ROOT r = pred[] xor(lt0, a)"},
        "negated": {"root": "o = pred[] or(lt0, a)\n  ROOT r = pred[] not(o)"},
        "key-and-another": {"less": "p0, p3"},
        "arithmetic-in-the-key": {
            "before": "  one = s32[] constant(1)\n  q0 = s32[] add(p0, one)\n",
            "less": "q0, p1",
        },
        "sum-of-both": {
            "before": "  q0 = s32[] add(p0, p2)\n  q1 = s32[] add(p1, p3)\n",
            "less": "q0, q1",
        },
    }.items():
        yield name, "t4", "no", sort2(**change)
    floats, last = ("f32", "f32", "s32"), ("s32", "f32", "s32")
    yield "float-partial-order", "t4", "no", sort2(types=floats)
    all_total = (TOTAL, TOTAL, TOTAL)
    yield "float-total-order", "t4", "yes", sort2(types=floats, orders=all_total)
    mixed = (TOTAL, "", TOTAL)
    yield "float-orders-differ", "t4", "no", sort2(types=floats, orders=mixed)
    yield "float-second-partial", "t4", "no", sort2(types=last)
    yield "key-s64", "t4", "no", sort2(types=("s32", "s64", "s32"))
    yield "keys-s4", "t4", "no", sort2(types=("s4", "s4", "s32"))
    yield "second-key-s4", "t4", "no", sort2(types=("s32", "s4", "s32"))
    values = ("s32", "f32")
    yield "two-values", "t4", "yes", sort1((N,), values=values)
    yield "two-values", "t4", "no", sort1((N - 1,), values=values)
    unstable = sort1((N,), values=values, stable=False)
    yield "two-values-unstable", "t4", "no", unstable
    yield "dynamic", "t4", "no", dynamic(sort1((N,), values=values), True)
    yield "dynamic-value", "t4", "no", dynamic(sort1((N,), values=values), False)


def other_dimension():
    pair = {"values": ("s32",)}
    t4, l4 = "t4", "l4"
    for name, card, kind, dims in [
        ("segment", t4, "no", ((1 << 14) - 1, 8)),
        ("segment", t4, "yes", (1 << 14, 8)),
        ("columns-2", t4, "no", (1 << 18, 2)),
        ("columns", t4, "no", (1 << 18, 7)),
        ("columns", t4, "yes", (1 << 18, 8)),
        ("table-2e19x8", t4, "yes", (1 << 19, 8)),
        ("table-2e19x8", l4, "no", (1 << 19, 8)),
        ("table-18", l4, "no", (1 << 18, 24)),
        ("table-18", l4, "yes", (1 << 18, 25)),
        ("table-16", l4, "no", (1 << 16, 36)),
        ("table-16", l4, "yes", (1 << 16, 37)),
        ("table-14", l4, "no", (1 << 14, 52)),
        ("table-14", l4, "yes", (1 << 14, 53)),
        ("one-column-long", l4, "yes", (1 << 20, 1)),
        ("one-column", l4, "no", (2 << 14, 1)),
        ("one-column", l4, "yes", ((2 << 14) + 1, 1)),
        ("one-column", t4, "yes", (1 << 17, 1)),
        ("one-row", t4, "no", (1, 1 << 20)),
        ("empty", t4, "no", (0, 8)),
        ("memory", t4, "no", (1 << 25, 8)),
        ("memory", t4, "yes", ((1 << 25) - 1, 8)),
    ]:
        yield name, card, kind, sort1(dims)
    yield "columns-pairs", t4, "no", sort1((1 << 18, 7), **pair)
    yield "columns-pairs", t4, "yes", sort1((1 << 18, 8), **pair)
    yield "columns-in-two-dimensions", t4, "no", sort1((7, 1 << 15, 1), 1)
    yield "columns-in-two-dimensions", t4, "yes", sort1((4, 1 << 15, 2), 1)
    yield "middle-dimension", t4, "yes", sort1((3, 1 << 15, 4), 1, **pair)
    yield "memory-pairs", t4, "no", sort1((1 << 24, 8), **pair)
    yield "memory-pairs", t4, "yes", sort1(((1 << 24) - 1, 8), **pair)
    yield "major-s4", t4, "no", sort1((1 << 17, 8), key="s4")


def as_main():
    long = 1 << 20
    for name, text in {
        "one-key": sort1((long,)),
        "one-key-down": sort1((long,), down="GT"),
        "one-key-f32": sort1((long,), key="f32", order=TOTAL),
        "pair": sort1((long,), values=("s32",)),
        "batched": sort1((64, 1 << 16), 1),
        "small": sort1((100,)),
    }.items():
        yield name, "l4", "main", text


def scatters():
    """Rows are kept whole only when any two updates are equal or disjoint."""
    row = ("[50,8]", "[300,1]", "[300,8]")
    for name, text in {
        "rows": scatter(*row, ROWS),
        "rows-64-bit": scatter(*row, ROWS, "s64"),
        "rows-two-indices": scatter(
            "[7,9,8]", "[300,2]", "[300,8]", window("1", "0,1", "0,1")
        ),
        "columns": scatter("[8,50]", "[300,1]", "[300,8]", window("1", "1", "1")),
        "columns-first-in-updates": scatter(
            "[8,50]", "[300,1]", "[8,300]", window("0", "1", "1")
        ),
        "rows-of-one-number": scatter(
            "[50,8]", "[300,2]", "[300,1]", window("1", "0", "0,1")
        ),
        "window-of-one-kept": scatter(
            "[50,8]", "[300,1]", "[300,1,8]", window("1,2", "", "0")
        ),
    }.items():
        yield name, "t4", "scatter-yes", text
    for name, text in {
        "part-of-a-row": scatter("[50,9]", "[300,1]", "[300,8]", ROWS),
        "two-rows-each": scatter(
            "[50,8]", "[300,1]", "[300,2,8]", window("1,2", "", "0")
        ),
        "two-of-an-indexed-row": scatter(
            "[50,8]", "[300,2]", "[300,2]", window("1", "0", "0,1")
        ),
        "numbers": scatter("[50]", "[300,1]", "[300]", window("", "0", "0")),
        "row-with-a-fixed-part": scatter(
            "[50,1,9]", "[300,1]", "[300,1,8]", window("1,2", "0", "0")
        ),
    }.items():
        yield name, "t4", "scatter-main", text
    unique = scatter("[50,8]", "[30,1]", "[30,8]", ROWS, extra=", unique_indices=true")
    yield "unique", "t4", "scatter-no", unique


def modules():
    """{NAME.CARD.KIND: text}"""
    made = {}
    for source in (several_keys, other_dimension, as_main, scatters):
        for name, card, kind, text in source():
            key = f"{name}.{card}.{kind}"
            assert key not in made, key
            made[key] = text
    return made
