"""Bind the Payne–Hanek window proofs and the replay to the scalar header.

The two helpers have a common loop shape. Compare typed Clang nodes up to
the first sign adjustment, then expose those same source statements to a
separate driver. Check the incoming call sites separately.
"""

import argparse
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as c
from tests.oracle.lean_core import kids, strip, walk

HEADER = ROOT / c.HEADER
TRIG = "asif_mc_payne_hanek"
BESSEL = "asif_bessel_payne_hanek"
SELECT = "asif_mc_trig_reduce"
TABLE = "ASIF_TWO_OVER_PI_WORDS"
# Number of limbs and first allowed exponent field at each entry.
SHAPES = {TRIG: (4, 142), BESSEL: (5, 130)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def template(name, width):
    """One restricted program, including the different initialization rules."""
    signed = "uint32_t sign = ux >> 31;" if name == TRIG else ""
    init = " = {0, 0, 0, 0, 0}" if name == TRIG else ""
    if name == TRIG:
        end = """
        uint64_t frac64 = ((uint64_t)(acc[1] & 0x3fffffffu) << 34) |
                          ((uint64_t)acc[2] << 2) | (acc[3] >> 30);
        """
    else:
        end = """
        uint32_t f0 = acc[1] & 0x3fffffffu;
        uint32_t f1 = acc[2], f2 = acc[3], f3 = acc[4];
        """
    return f"""
    static inline int {name}(float x, AsIfDF *out_r) {{
        uint32_t ux = asif_mc_f2u(x);
        {signed}
        int e = (int)((ux >> 23) & 255u) - 127 - 23;
        uint32_t m = (ux & 0x7fffffu) | 0x800000u;
        int b_idx = e + 30;
        int wi = b_idx >> 5;
        int bs = b_idx & 31;
        uint32_t w[{width + 1}]{init};
        for (int i = 0; i < {width + 1}; i++) {{
            w[i] = (wi + i < 10) ? ASIF_TWO_OVER_PI_WORDS[wi + i] : 0u;
        }}
        uint32_t p[{width}];
        for (int i = 0; i < {width}; i++) {{
            p[i] = (bs == 0) ? w[i] : ((w[i] << bs) | (w[i+1] >> (32-bs)));
        }}
        uint64_t carry = 0;
        uint32_t acc[{width + 1}];
        for (int i = {width - 1}; i >= 0; i--) {{
            uint64_t prod = (uint64_t)p[i] * (uint64_t)m + carry;
            acc[i+1] = (uint32_t)prod;
            carry = prod >> 32;
        }}
        acc[0] = (uint32_t)carry;
        uint32_t q = (acc[1] >> 30) & 3u;
        {end}
        int neg_r = 0;
        return 0;
    }}
    """


def structure(node):
    """Keep types, names, conversions and operations. Ignore locations."""
    ref = node.get("referencedDecl", {})
    return (
        node["kind"],
        node.get("name"),
        ref.get("name"),
        ref.get("kind"),
        node.get("type", {}).get("qualType"),
        c.canonical(node["type"]) if "type" in node else None,
        node.get("opcode"),
        node.get("value"),
        node.get("castKind"),
        node.get("isPostfix"),
        node.get("storageClass"),
        tuple(structure(t) for t in kids(node)),
    )


def prefix(function):
    body = kids(function)[-1]
    require(body["kind"] == "CompoundStmt", "missing reducer body")
    for i, stmt in enumerate(kids(body)):
        if stmt["kind"] == "DeclStmt" and kids(stmt)[0].get("name") == "neg_r":
            return kids(body)[:i]
    raise ValueError("missing sign adjustment")


def check_loop(function, expected):
    name = function["name"]
    actual, planned = prefix(function), prefix(expected)
    require(len(actual) == len(planned), f"{name} statement count")
    require(
        c.ctype(function) == c.ctype(expected)
        and structure(kids(function)[0]) == structure(kids(expected)[0]),
        f"{name} arguments",
    )
    for i, (stmt, reference) in enumerate(zip(actual, planned, strict=True)):
        require(structure(stmt) == structure(reference), f"{name} statement {i + 1}")
    return actual


def schemas(directory):
    text = """
    #include <stdint.h>
    typedef struct { float hi, lo; } AsIfDF;
    static inline uint32_t asif_mc_f2u(float x) { return 0; }
    static const uint32_t ASIF_TWO_OVER_PI_WORDS[10] = {0};
    """
    path = directory / "expected.c"
    path.write_text(text + "".join(template(k, n) for k, (n, _) in SHAPES.items()))
    return {f["name"]: f for f in kids(c.parse(str(path))) if f.get("name") in SHAPES}


def returns(node):
    """Recognize only direct, unconditional exits from a preceding arm."""
    if node["kind"] == "CompoundStmt":
        return bool(kids(node)) and returns(kids(node)[-1])
    return node["kind"] == "ReturnStmt"


def dominates(node, call):
    """Necessary conditions on a path to this call, dropping unknown branches."""
    if node is call:
        return
    children = kids(node)
    index = next(
        i for i, child in enumerate(children) if any(n is call for n in walk(child))
    )
    if node["kind"] == "CompoundStmt":
        for earlier in children[:index]:
            if earlier["kind"] == "IfStmt":
                cond, yes, *no = kids(earlier)
                if returns(yes):
                    yield cond, False
                if no and returns(no[0]):
                    yield cond, True
    if node["kind"] == "IfStmt" and index in (1, 2):
        yield children[0], index == 1
    yield from dominates(children[index], call)


def view(node, names):
    """Follow identity bitcasts and the sign mask through immutable locals."""
    expr = strip(node)
    tag = expr["kind"]
    args = kids(expr)
    if tag == "DeclRefExpr":
        return names.get(expr["referencedDecl"]["id"])
    if (
        tag == "CallExpr"
        and len(args) == 2
        and c.variable(args[0]) in ("asif_mc_f2u", "asif_mc_u2f")
    ):
        return view(args[1], names)
    if (
        tag == "BinaryOperator"
        and expr["opcode"] == "&"
        and c.constant(args[1]) == 0x7FFFFFFF
        and view(args[0], names) in ("raw", "absolute")
    ):
        return "absolute"
    return None


def immutable(function):
    first = kids(function)[0]
    require(
        first["kind"] == "ParmVarDecl" and c.ctype(first) == "float", "caller argument"
    )
    names = {first["id"]: "raw"}
    for node in walk(function):
        if node["kind"] == "VarDecl" and kids(node):
            identity = view(kids(node)[-1], names)
            if identity and c.ctype(node) in ("float", "unsigned int"):
                names[node["id"]] = identity
        if (
            node["kind"] == "CompoundAssignOperator"
            or (node["kind"] == "UnaryOperator" and node["opcode"] in ("++", "--", "&"))
            or (node["kind"] == "BinaryOperator" and node["opcode"] == "=")
        ):
            lhs = strip(kids(node)[0])
            require(
                lhs.get("referencedDecl", {}).get("id") not in names,
                "mutable input alias",
            )
    return names


def bounds(function, call, target):
    names = immutable(function)
    source = view(kids(call)[1], names)
    require(
        source is not None and c.ctype(kids(call)[1]) == "float", "changed argument"
    )
    if target == TRIG:
        require(source == "raw", "changed dispatch")
        # All calls to the selector have had their sign removed and pass
        # the upper bound before entry. It tests the magnitude once more.
        source = "absolute"
    lo, hi = 0, 1 << 32
    for test, truth in dominates(function, call):
        pred = strip(test)
        if pred["kind"] != "BinaryOperator" or pred["opcode"] not in ("<", ">="):
            continue
        a, b = kids(pred)
        if c.ctype(a) != "unsigned int" or c.ctype(b) != "unsigned int":
            continue
        value = c.constant(b)
        if view(a, names) != source or value is None:
            continue
        if (pred["opcode"] == "<") == truth:
            hi = min(hi, value)
        else:
            lo = max(lo, value)
    name = function["name"]
    if target == SELECT:
        require(source == "absolute", f"{name} signs")
    if target != TRIG:
        require(hi == 0x7F800000, f"{name} finite upper guard")
    if target in SHAPES:
        require(lo == SHAPES[target][1] << 23, f"{name} lower guard")
    require(lo < hi, f"{name} empty path")


CALLS = {
    **{f"as_if_{op}f_cr": SELECT for op in ("sin", "cos", "tan")},
    **{f"as_if_{op}f_cr": BESSEL for op in ("j0", "j1", "y0", "y1")},
    SELECT: TRIG,
}


def dispatch(functions):
    found = {}
    for name, f in functions.items():
        for node in walk(f.node):
            if node["kind"] != "CallExpr":
                continue
            target = c.variable(kids(node)[0])
            if target not in (TRIG, SELECT, BESSEL):
                continue
            require(
                name not in found and CALLS.get(name) == target,
                f"unexpected call in {name}",
            )
            bounds(f.node, node, target)
            found[name] = target
    require(found == CALLS, "missing reduction path")


def table(tree):
    found = [x for x in kids(tree) if x.get("name") == TABLE]
    require(len(found) == 1, "table definition")
    node = found[0]
    require(
        node["type"]["qualType"] == "const uint32_t[10]"
        and node["storageClass"] == "static"
        and len(kids(node)) == 1
        and kids(node)[0]["kind"] == "InitListExpr",
        "table declaration",
    )
    values = [c.constant(v) for v in kids(kids(node)[0])]
    require(len(values) == 10 and None not in values, "table elements")
    return "".join(f"{word:032b}" for word in values)


def driver(source, name, steps):
    first, last = steps[0]["range"]["begin"], steps[-1]["range"]["end"]
    body = source[first["offset"] : last["offset"] + last["tokLen"]].decode("ascii")
    width = SHAPES[name][0]
    if name == TRIG:
        pack = "(void)sign;\n    return ((Wide)q << 64) | frac64;"
    else:
        pack = (
            "return ((Wide)q << 126) | ((Wide)f0 << 96) | "
            "((Wide)f1 << 64) | ((Wide)f2 << 32) | f3;"
        )
    require(body.count(TABLE) == 1, "table binding")
    # Inject only the table argument. The replay supplies the real table
    # or the same array with an explicitly requested test change.
    body = body.replace(TABLE, "table")
    return f"""static inline Wide replay{width}(uint32_t arg, const uint32_t table[10]) {{
    float x = asif_mc_u2f(arg);
    {body}
    {pack}
}}
"""


def build(header, expected, *, compare):
    source = header.read_bytes()
    tree = c.parse(str(header))
    core = c.Core(tree, header)
    dispatch(core.functions)
    text = []
    for name in SHAPES:
        steps = check_loop(core.functions[name].node, expected[name])
        text.append(driver(source, name, steps))
    bits = table(tree)
    if compare:
        from tests.oracle.reduction_windows import table_bits

        require(bits == table_bits(), "different literal table")
        require(core.text() == c.OUTPUT.read_text(), "different word module")
    require(header.read_bytes() == source, "changed header")
    return "\n".join(text)


def controls(directory, expected):
    """Make independent source mistakes in one parse, one per function.

    For each edit insist on the intended diagnostic. No changed code is run.
    """
    edits = {
        TRIG: ("(bs == 0) ? w[i] : ", "", f"{TRIG} statement 11"),
        BESSEL: ("i < 6", "i < 5", f"{BESSEL} statement 8"),
        SELECT: ("0x47000000u", "0x46800000u", "lower guard"),
        "as_if_sinf_cr": ("0x7f800000u", "0x7fc00000u", "finite upper guard"),
        "as_if_cosf_cr": ("asif_mc_u2f(ax), &r", "x, &r", "signs"),
        "as_if_tanf_cr": (
            "int q = asif_mc_trig_reduce",
            "ax = 0; int q = asif_mc_trig_reduce",
            "mutable input alias",
        ),
        "as_if_j0f_cr": ("payne_hanek(xf,", "payne_hanek(-xf,", "changed argument"),
        "as_if_j1f_cr": ("ax < 0x41000000u", "ax <= 0x41000000u", "lower guard"),
        "as_if_y0f_cr": ("ux < 0x41000000u", "ux < 0x40800000u", "lower guard"),
        "as_if_y1f_cr": (
            "ux >= 0x7f800000u",
            "ax >= 0x7f800000u",
            "finite upper guard",
        ),
    }
    source = HEADER.read_text()
    for name, (old, new, _) in edits.items():
        start = source.index(f" {name}(float ")
        end = source.index("\n}", start)
        block = source[start:end]
        require(block.count(old) == 1, f"edit {name}")
        source = source[:start] + block.replace(old, new) + source[end:]
    path = directory / HEADER.name
    path.write_text(source)
    core = c.Core(c.parse(str(path)), path)
    for name, (_, _, diagnostic) in edits.items():
        fun = core.functions[name].node
        try:
            if name in SHAPES:
                check_loop(fun, expected[name])
            else:
                target = CALLS[name]
                calls = [
                    node
                    for node in walk(fun)
                    if node["kind"] == "CallExpr"
                    and c.variable(kids(node)[0]) == target
                ]
                require(len(calls) == 1, "test call")
                bounds(fun, calls[0], target)
        except ValueError as exc:
            require(str(exc).endswith(diagnostic), f"{name} rejected for {exc}")
        else:
            raise ValueError(f"unnoticed change in {name}")
    return len(edits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        expected = schemas(Path(tmp))
        checked = build(HEADER, expected, compare=True)
        if args.controls:
            print(
                f"Rejected {controls(Path(tmp), expected)} changes to the reduction loops and entry guards"
            )
    if args.emit:
        args.emit.write_text(checked)
    print("Reduction prefixes checked two typed helpers and eight incoming calls")


if __name__ == "__main__":
    main()
