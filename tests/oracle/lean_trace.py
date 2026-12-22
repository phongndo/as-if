"""Write the straight-line part of a C function as operations for AsIf/Float/Program.lean.

  python3 -B tests/oracle/lean_trace.py FUNCTION START NAME...

The trace covers the statements after the last assignment to the variable START. NAMES
are the inputs, such as `r T.hi T.lo`, which become registers 0, 1, 2 and so on. Helpers
are expanded. Nothing here is trusted: Lean checks that the registers equal the
definition in AsIf/MathCore/Source.lean.
"""

import argparse

from lean_core import HEADER, Core, float_word, kids, parse, strip


class Trace:
    def __init__(self, core):
        self.core, self.ops, self.size, self.seen, self.notes = core, [], 0, {}, {}

    def input(self):
        self.size += 1
        return self.size - 1

    def op(self, name, *args, wide=1):
        key = (name, *args)
        if key not in self.seen:
            self.seen[key] = self.size
            self.ops.append((name, args, self.size))
            self.size += wide
        return self.seen[key]

    def literal(self, word):
        return self.op("const", f"0x{word:08x}#32")

    def word(self, node, env):
        """A constant integer expression."""
        node = strip(node)
        if node["kind"] == "IntegerLiteral":
            return int(node["value"])
        if node["kind"] == "UnaryOperator" and node["opcode"] == "-":
            return -self.word(kids(node)[0], env)
        raise ValueError(f"not a constant: {node['kind']}")

    def value(self, node, env):
        node = strip(node)
        kind = node["kind"]
        if kind == "DeclRefExpr":
            return env[node["referencedDecl"]["name"]]
        if kind == "FloatingLiteral":
            return self.literal(float_word(node["value"]))
        if kind == "MemberExpr":
            return self.value(kids(node)[0], env)[["hi", "lo"].index(node["name"])]
        if kind == "CompoundLiteralExpr":
            return self.value(kids(node)[0], env)
        if kind == "InitListExpr":
            return [self.value(c, env) for c in kids(node)]
        if kind == "UnaryOperator" and node["opcode"] == "-":
            inner = strip(kids(node)[0])
            if inner["kind"] == "FloatingLiteral":
                return self.literal(float_word(inner["value"]) ^ 1 << 31)
            return self.op("neg", self.value(inner, env))
        if kind == "BinaryOperator":
            name = {"+": "add", "-": "sub", "*": "mul", "/": "div"}[node["opcode"]]
            return self.op(name, *(self.value(c, env) for c in kids(node)))
        if kind == "CallExpr":
            name = strip(kids(node)[0])["referencedDecl"]["name"]
            args = kids(node)[1:]
            if name == "asif_mc_u2f":
                return self.literal(self.word(args[0], env))
            args = [self.value(a, env) for a in args]
            if name == "fmaf":
                return self.op("fused", *args)
            if name == "asif_df_2sum":
                s = self.op("twoSum", *args, wide=2)
                return [s, s + 1]
            f = self.core.functions[name]
            inner = {p["name"]: a for p, a in zip(f.params, args, strict=True)}
            return self.body(kids(f.node)[-1], inner)
        raise ValueError(f"no trace of {kind}")

    def step(self, node, env):
        """One statement. Return a value if it returns one."""
        if node["kind"] == "ReturnStmt":
            return self.value(kids(node)[0], env)
        if node["kind"] == "DeclStmt":
            for d in kids(node):
                if kids(d):
                    env[d["name"]] = self.value(kids(d)[0], env)
        elif node["kind"] == "BinaryOperator" and node["opcode"] == "=":
            target, value = kids(node)
            value, target = self.value(value, env), strip(target)
            if target["kind"] == "MemberExpr":
                name = strip(kids(target)[0])["referencedDecl"]["name"]
                pair = list(env.get(name, [None, None]))
                pair[["hi", "lo"].index(target["name"])] = value
                env[name] = pair
            else:
                env[target["referencedDecl"]["name"]] = value
        else:
            raise ValueError(f"no trace of {node['kind']}")
        return None

    def body(self, node, env):
        for s in kids(node):
            if (value := self.step(s, env)) is not None:
                return value
        raise ValueError("no result")

    def show(self):
        rows = []
        for name, args, at in self.ops:
            rows.append((f".{name} {' '.join(map(str, args))}", at))
        lines, line, first = [], "", 0
        for text, at in rows:
            if line and len(line) + len(text) > 70:
                lines.append(f"  {line:74} -- {first}")
                line = ""
            if not line:
                first = at
            line += text + ", "
        lines.append(f"  {line.rstrip(', ') + ']':74} -- {first}")
        return "[\n" + "\n".join(lines)


def assigned(node):
    if node["kind"] == "DeclStmt":
        return kids(node)[-1]["name"]
    if node["kind"] == "BinaryOperator" and node["opcode"] == "=":
        target = strip(kids(node)[0])
        while target["kind"] != "DeclRefExpr":
            target = strip(kids(target)[0])
        return target["referencedDecl"]["name"]
    return None


def trace(core, function, start, names):
    """All statements after the last assignment to `start`. Return the trace and result."""
    t, env = Trace(core), {}
    for name in names:
        base, _, part = name.partition(".")
        if part:
            env.setdefault(base, [None, None])[["hi", "lo"].index(part)] = t.input()
        else:
            env[base] = t.input()
    code = kids(kids(core.functions[function].node)[-1])
    at = max(i for i, s in enumerate(code) if assigned(s) == start)
    for s in code[at + 1 :]:
        if (value := t.step(s, env)) is not None:
            return t, value
    raise ValueError("no result")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("function")
    parser.add_argument("start")
    parser.add_argument("names", nargs="+")
    args = parser.parse_args()
    t, value = trace(Core(parse(HEADER)), args.function, args.start, args.names)
    print(t.show())
    print(f"-- {t.size} registers, result {value}")


if __name__ == "__main__":
    main()
