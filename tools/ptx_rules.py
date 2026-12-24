"""Known rules of the PTX manual 9.5 that the semantics in Lean does not see, for the tracked modules.

`python3 -B tools/ptx64_text.py check` runs this for the binary64 modules and the binary32 module. That
the list has each such rule is not shown.

AsIf/GPU/PTX64 gives a byte in `.local` and its generic address one number, so a missing `cvta` has
no effect there. It has the copies of parameters right behind the variable in `.local`, it knows a
parameter by its bytes and not by its declared alignment, and it does not compare the registers with
their declarations. A text that breaks such a rule is undefined or illegal PTX, or means something
else, and the theorems would still be about it. So this check is trusted in the same way as the
comparison of the text. It requires of each function:

- numbers (4.5.1): they are decimal. With a 0 in front one would be octal;
- names: each has one meaning in a function. Where an inner one hides an outer one, the texts of PTX
  and Lean could be about different things;
- registers (5.4.6): `%rdN`, `%SP` and `%SPL` are declared with `.b64`, `%rN` and `tmp` with `.b32`,
  `%pN` with `.pred`, each once, and N is less than the declared number. An inner pair of braces is
  a scope (9.7.14.1): it declares only `tmp`, the function does not, and each such `tmp` is new;
- pairs (6.4.3): the two registers that an instruction writes are different;
- addresses (6.4.1): `ld.local` and `st.local` get an address in `.local`, `ld.global` that of a
  table, and an access without a state space none of these two. An address of one state space can
  get an offset. Nothing else may use it before `cvta` has made it generic. A word that comes from
  memory, a parameter or a call can be a generic address, never one of a state space. Offsets have
  32 bits;
- variables: an access stays in the variable that its address comes from, if the text has the offset
  as a number. For another offset in `.local` or a table the proof has to show it, because Lean has
  nothing known around them;
- parameters (5.1.6.4): they are declared, an access is within their size, its own size divides the
  offset and the declared alignment, inputs are only read and the result is only written. The
  address of an input only gets offsets that are numbers, and `ld.local` reads through it. There is
  no store through it, no `cvta` of it, and no variable in `.local` in the same function;
- calls (7.1): `st.param` for a call, the call and `ld.param` for its result stand in one block
  without a label, a branch or a guard, and nothing stands between the call and `ld.param`. The
  arguments and the result have the type, the size and the alignment that the called function
  declares, and the module declares or defines it before the call. 7.1 says that `st.param` must
  "immediately precede" the call "without any control flow alteration". Clang writes loads, moves
  and `cvta` between them, and this check allows it;
- branches (9.7.14.3): `bra.uni` has no guard, because the threads of a warp could differ in it, and
  every path ends with `ret`, `exit` or `trap`;
- carry (9.7.2): an instruction that reads the carry follows the one that writes it, a sum for a carry
  and a difference for a borrow;
- the module: `.version 6.3`, `.target sm_75` and `.address_size 64` without options, such as the
  one that computes `.f64` in single precision, then only tables and functions, each name once. A
  table comes before the functions that use it.

What a register holds is a dataflow over all paths of the text, also those that no input takes.
There are two named exceptions. SELECTED: an `ld.param` that gets the address of a parameter from a
register. By 5.1.6.4 that address is in `.local`, and Insn.lean says what is assumed about it.
UNWRITTEN: registers that are read where some path has not written them.
"""

import ast
import copy
import heapq
import re
from pathlib import Path

# The functions with an `ld.param` through a register, and how many they have.
SELECTED = {"asif_m64_ln_term": 1}
# The functions that read a register which some path of the text has not written, and the registers.
# In both a branch on the same predicate comes before, so that no input takes the path, and LLVM has
# the comment `implicit-def` there.
UNWRITTEN = {"as_if_erfcxf": ["%r1392", "%r1393"], "as_if_j1f": ["%r939"]}

# A decimal number. With a 0 in front it would be octal (4.5.1): 010 is 8.
N = r"(?:0|[1-9]\d*)"
TOKEN = re.compile(r'"[^"\n]*"|[%$\w]+|[^\s\w]')
HEADER = re.compile(r"\.func\s*(?:\(([^()]*)\)\s*)?([\w$]+)\s*\(([^()]*)\)\s*([;{])")
# What a module has outside of its functions: its first lines, tables, and a word before `.func`.
START = re.compile(r"\s*\.version 6\.3\s+\.target sm_75\s+\.address_size 64\b")
GLOBAL = re.compile(
    rf"\s*(?:\.visible\s+)?\.global\s+\.align\s+({N})\s+\.b8\s+([\w$]+)\[({N})\]"
    rf"\s*=\s*\{{(\s*{N}(?:\s*,\s*{N})*\s*)\}}\s*;"
)
LINKED = re.compile(r"\s*(?:\.(?:visible|weak|extern)\s*)?")
# These are for tokens with a space between two of them.
SCALAR = re.compile(r"\. param \. b(32|64) ([\w$]+)")
ARRAY = re.compile(rf"\. param \. align ({N}) \. b8 ([\w$]+) \[ ({N}) \]")
REGISTERS = re.compile(rf"\. reg \. (\w+) (%\w+) < ({N}) >")
REGISTER = re.compile(r"\. reg \. (\w+) (%?\w+)")
DEPOT = re.compile(rf"\. local \. align ({N}) \. b8 ([\w$]+) \[ ({N}) \]")
CALL = re.compile(
    r"call \. uni (?:\( ([\w$]+) \) , )?([\w$]+)(?: , \( (?:([\w$]+(?: , [\w$]+)*) )?\))?"
)
NUMBERED = re.compile(rf"%(rd|r|p)({N})")
WIDTH = {"%rd": "b64", "%r": "b32", "%p": "pred"}
SINGLE = {"%SP": "b64", "%SPL": "b64", "tmp": "b32"}
ACCESS = re.compile(r"(ld|st)(?:\.(local|global\.nc|param))?(\.v2)?\.[bsu](32|64)")
# These add a number to an address: the operands that can be the address.
SUMS = {"add.s64": (1, 2), "add.u64": (1, 2), "sub.s64": (1,), "sub.u64": (1,)}
SUMS |= dict.fromkeys(
    ("mad.lo.s64", "mad.lo.u64", "mad.wide.s32", "mad.wide.u32"), (3,)
)
ENDS = ("ret", "exit", "trap")

# What a register can hold: a word, nothing yet, or an address, which is a tuple: one of the four
# here, the name of its variable, and the offset in it or None. The address of a parameter is in
# `.local`.
LOCAL, TABLE, NEAR, FAR, WORD, NOTHING = range(6)
SAID = {
    LOCAL: "an address in .local",
    TABLE: "an address in .global",
    NEAR: "a generic address",
    FAR: "a generic address",
    WORD: "a word",
    NOTHING: "a word",
}
A_WORD, UNSET = frozenset([WORD]), frozenset([NOTHING])


class Unknown(Exception):
    """A text that this file cannot read."""


def space(tag):
    """What a register holds, without the variable and the offset."""
    return tag[0] if isinstance(tag, tuple) else tag


def moved(tag, by):
    """An address with an offset, which is None if it is not known. A word stays a word."""
    if not isinstance(tag, tuple):
        return tag
    return (*tag[:2], None if tag[2] is None or by is None else tag[2] + by)


def few(tags):
    """The same with at most four offsets for a variable. With more of them the offset counts as not
    known, so that the search ends for an address that a loop counts up."""
    offsets = {}
    for t in tags:
        if isinstance(t, tuple):
            offsets.setdefault(t[:2], set()).add(t[2])
    out = {t for t in tags if not isinstance(t, tuple)}
    for variable, known in offsets.items():
        if len(known) > 4 or None in known:
            known = {None}
        out |= {(*variable, n) for n in known}
    return frozenset(out)


def alignment(text):
    """7.1 has these for a parameter, and 5.4.5 wants a power of two."""
    if text not in ("1", "2", "4", "8", "16"):
        raise Unknown(f"unknown alignment: {text}")
    return int(text)


def variable(words):
    """The name of a `.param` variable, and its type: bytes, alignment, whether it is an array."""
    text = " ".join(words)
    if m := SCALAR.fullmatch(text):
        return m[2], (int(m[1]) // 8, int(m[1]) // 8, False)
    if m := ARRAY.fullmatch(text):
        return m[2], (int(m[3]), alignment(m[1]), True)
    raise Unknown(f"unknown declaration: {text}")


class Function:
    """`known` are the types of the functions that the module has up to this one, and `tables` is the
    number of tables before it."""

    def __init__(self, name, result, params, line):
        self.name, self.result, self.params, self.line = name, result, params, line
        self.tokens, self.known, self.tables = [], {}, 0

    def type(self):
        return self.result and self.result[1], [t for _, t in self.params]


def between(text, at, end, tables):
    """Read the tables from `at` to `end`, with their bytes, and refuse any other text there."""
    while m := GLOBAL.match(text, at, end):
        # there can be fewer numbers than bytes, and the other bytes are zero (5.4.4)
        if int(m[3]) < len(m[4].split(",")):
            raise Unknown(f"the table {m[2]} has more numbers than bytes")
        tables.append((m[2], (int(m[3]), alignment(m[1]))))
        at = m.end()
    if not LINKED.fullmatch(text, at, end):
        words = " ".join(TOKEN.findall(text, at, end)[:8])
        raise Unknown(f"unknown text outside of a function: {words}")


def read(text):
    """The functions of a module, those that it only declares, and its tables."""
    text = re.sub(r"//[^\n]*", "", text)
    if not (m := START.match(text)):
        raise Unknown(
            "the module does not start with the version, target and address size"
        )
    functions, others, tables, at, line, counted = [], [], [], m.end(), 1, 0
    known = {}
    while m := HEADER.search(text, at):
        between(text, at, m.start(), tables)
        result = variable(TOKEN.findall(m[1])) if m[1] is not None else None
        params = [variable(TOKEN.findall(p)) for p in m[3].split(",") if p.strip()]
        line += text.count("\n", counted, m.end())
        f = Function(m[2], result, params, line)
        known[f.name] = f.type()
        f.known, f.tables = dict(known), len(tables)
        at = counted = m.end()
        if m[4] == ";":
            others.append(f)
            continue
        functions.append(f)
        depth = 1
        for t in TOKEN.finditer(text, at):
            line += text.count("\n", counted, t.start())
            at, counted = t.end(), t.start()
            depth += {"{": 1, "}": -1}.get(t[0], 0)
            if not depth:
                break
            f.tokens.append((t[0], line))
        else:
            raise Unknown(f"{f.name} has no end")
    between(text, at, len(text), tables)
    return functions, others, tables


def statements(tokens):
    """The statements of a body, each with its line: a brace, a label with `:`, or what `;` ends."""
    words, line = [], 0
    for t, n in tokens:
        if not words:
            line = n
        if t == ";":
            yield line, words
            words = []
        elif not words and t in "{}":
            yield line, [t]
        elif t == ":":
            yield line, [*words, t]
            words = []
        else:
            words.append(t)
    if words:
        raise Unknown("a statement has no end")


def split(words):
    """The words between the commas that are not in brackets."""
    out, depth = [[]], 0
    for w in words:
        depth += {"{": 1, "[": 1, "}": -1, "]": -1}.get(w, 0)
        if w == "," and not depth:
            out.append([])
        else:
            out[-1].append(w)
    return out


def operand(words):
    """A register, a number, a name, a place in memory with its offset, or a pair of operands."""
    text = " ".join(words)
    name = text.removeprefix("! ")
    if NUMBERED.fullmatch(name) or name in SINGLE:
        return "register", name
    if re.fullmatch(rf"(?:- )?{N}", text):
        return "number", int(text.replace(" ", ""))
    if re.fullmatch(r"0d[0-9A-F]{16}|0f[0-9A-F]{8}", text):
        return "number", None
    if re.fullmatch(r"[A-Za-z_$][\w$]*", text):
        return "name", text
    if m := re.fullmatch(rf"\[ ([%\w$]+)(?: \+ (- )?({N}))? \]", text):
        return "place", m[1], int(m[3] or 0) * (-1 if m[2] else 1)
    if words and words[0] == "{" and words[-1] == "}":
        return "pair", [operand(w) for w in split(words[1:-1])]
    if len(words) == 3 and words[1] == "|":
        return "pair", [operand(words[:1]), operand(words[2:])]
    raise Unknown(f"unknown operand: {text}")


def registers(o):
    if o[0] == "pair":
        return [r for x in o[1] for r in registers(x)]
    return [o[1]] if o[0] == "register" or o[0] == "place" and o[1][0] == "%" else []


def named(operands):
    """The names among the operands, also in a pair."""
    parts = [x for o in operands for x in (o[1] if o[0] == "pair" else [o])]
    return [x[1] for x in parts if x[0] == "name"]


class Block:
    """The variables of a pair of braces: those of a call, or a register `tmp`. `after` is set if
    something else than `ld.param` of the result came after the call, and `apart` if something else than
    `st.param` stands between the first of them and the call."""

    def __init__(self, number):
        self.number, self.types, self.registers = number, {}, {}
        self.stored, self.called, self.after, self.apart = set(), False, False, False


class Step:
    """One instruction: its line, guard, name with all its parts, first part, and operands."""

    def __init__(self, line, guard, op, operands):
        self.line, self.guard, self.op, self.operands = line, guard, op, operands
        self.name = op.split(".")[0]


class Check:
    """One function, with the names of all functions. `found` is what is wrong, `unset` the registers
    of UNWRITTEN."""

    def __init__(self, f, names, tables):
        self.f, self.tables = f, dict(tables[: f.tables])
        self.found, self.steps, self.labels, self.unset = [], [], {}, set()
        self.count, self.depot, self.block, self.blocks = {}, None, None, 0
        self.params = {name: kind[:2] for name, kind in f.params}
        # the bytes and the alignment of each variable that has an address
        self.variables = self.tables | self.params
        self.taken, self.carry, self.selected, self.apart = None, None, 0, 0
        self.meanings = dict.fromkeys(names, "a function")
        for name, _ in tables:
            self.mean(f.line, name, "a table")
        for i, (name, _) in enumerate(f.params):
            self.mean(f.line, name, f"parameter {i}")
        if f.result:
            self.mean(f.line, f.result[0], "the result")

    def wrong(self, line, text):
        if (line, text) not in self.found:
            self.found.append((line, text))

    def mean(self, line, name, what):
        """A name has one meaning in a function, also where an inner one could hide an outer one."""
        if self.meanings.setdefault(name, what) != what:
            self.wrong(line, f"{name} is {self.meanings[name]} and {what}")

    # What the text says, from its first to its last line.

    def declare(self, line, words):
        text = " ".join(words)
        if m := REGISTERS.fullmatch(text) or REGISTER.fullmatch(text):
            width, name, n = m[1], m[2], int(m[3]) if m.re is REGISTERS else 1
            if (WIDTH if m.re is REGISTERS else SINGLE).get(name) != width:
                self.wrong(line, f"{name} is declared with .{width}")
            table = self.block.registers if self.block else self.count
            if name in table:
                self.wrong(line, f"{name} is declared twice")
            if (name == "tmp") != bool(self.block):
                where = "a block" if self.block else "the function"
                self.wrong(line, f"{name} is declared for {where}")
            self.mean(line, name, "a register")
            table[name] = n
        elif m := DEPOT.fullmatch(text):
            if self.depot or self.block:
                self.wrong(line, "a second variable in .local, or one in a block")
            self.depot = m[2]
            self.mean(line, m[2], "a variable in .local")
            self.variables[m[2]] = int(m[3]), alignment(m[1])
        elif words[1] == "param":
            name, kind = variable(words)
            if not self.block or self.block.called:
                self.wrong(line, "a .param variable outside of a call")
            elif name in self.block.types:
                self.wrong(line, f"{name} is declared twice")
            else:
                self.mean(line, name, "a parameter of a call")
                self.block.types[name] = kind
        elif text != '. pragma "nounroll"':
            raise Unknown(f"unknown declaration: {text}")

    def used(self, line, name):
        m = NUMBERED.fullmatch(name)
        stem, n = (f"%{m[1]}", int(m[2])) if m else (name, 0)
        inner = self.block.registers if self.block else {}
        if n >= max(self.count.get(stem, 0), inner.get(stem, 0)):
            self.wrong(line, f"the register {name} is not declared")

    def parameter(self, line, load, name, offset, size):
        """An access to a `.param` variable by its name."""
        block = self.block
        if name in (inputs := dict(self.f.params)):
            kind, reason = inputs[name], None if load else "st.param to an input"
        elif self.f.result and name == self.f.result[0]:
            kind, reason = self.f.result[1], "ld.param of the result" if load else None
        elif block and name in block.types:
            kind = block.types[name]
            fits = load == block.called == name.startswith("retval")
            reason = None if fits else "an access on the wrong side of the call"
            if not load:
                block.stored.add(name)
            elif block.after:
                self.wrong(line, "an instruction between a call and its ld.param")
        else:
            self.wrong(line, f"the parameter {name} is not declared")
            return
        if reason:
            self.wrong(line, reason)
        if offset < 0 or offset + size > kind[0]:
            self.wrong(line, f"an access outside of {name}")
        if offset % size or kind[1] % size:
            self.wrong(
                line, f"an access of {size} bytes that {name} is not aligned for"
            )

    def call(self, line, words):
        m, block = CALL.fullmatch(" ".join(words)), self.block
        if not m:
            raise Unknown(f"unknown call: {' '.join(words)}")
        if not block or block.called:
            self.wrong(line, "a call without its own block")
            return
        block.called = True
        self.apart += block.apart
        args = m[3].split(" , ") if m[3] else []
        names = args + ([m[1]] if m[1] else [])
        if len(set(names)) < len(names) or set(names) != set(block.types):
            self.wrong(line, "a call with other parameters than its block declares")
        elif set(args) - block.stored:
            self.wrong(line, "a call with a parameter that has no value")
        elif m[2] not in self.f.known:
            self.wrong(line, f"a call of {m[2]}, which is not declared before")
        elif self.f.known[m[2]] != (
            block.types[m[1]] if m[1] else None,
            [block.types[a] for a in args],
        ):
            self.wrong(line, f"a call with other types than {m[2]} declares")

    def instruction(self, line, words):
        guard = None
        if words[0] == "@":
            guard = operand(words[1:3] if words[1] == "!" else words[1:2])[1]
            words = words[3:] if words[1] == "!" else words[2:]
            self.used(line, guard)
        i = 1
        while words[i : i + 1] == ["."]:
            i += 2
        op, rest = "".join(words[:i]), words[i:]
        if self.block and (guard or words[0] in ("bra", *ENDS)):
            self.wrong(line, "a branch or a guard in a block")
        if guard and ".uni" in op:
            self.wrong(line, f"a guard on {op}")
        # the carry flag, from one instruction to the next
        name, kind = words[0], "borrow" if words[0].startswith("sub") else "carry"
        if name in ("addc", "subc", "madc") and self.carry != kind:
            self.wrong(line, f"{op} does not follow an instruction with a {kind}")
        self.carry = kind if ".cc" in op and not guard else None
        if words[0] == "call":
            self.call(line, words)
            rest = []
        elif words[0] == "bra":
            if op not in ("bra", "bra.uni"):
                raise Unknown(f"unknown branch: {op}")
            self.steps.append(Step(line, guard, op, [("label", "".join(rest))]))
            return
        operands = [operand(w) for w in split(rest)] if rest else []
        for o in operands:
            for r in registers(o):
                self.used(line, r)
            if o[0] == "place" and not -(2**31) <= o[2] < 2**31:
                self.wrong(line, "an offset of more than 32 bits")
        written = registers(operands[0]) if operands else []
        if len(set(written)) < len(written):
            self.wrong(line, "a pair of equal registers is written")
        for x in named(operands):
            if op != "mov.b64" or operands != [("register", *written), ("name", x)]:
                self.wrong(line, f"{op} of a name")
            elif x in self.params:
                self.taken = line
        step = Step(line, guard, op, [self.own(o) for o in operands])
        block = self.block if words[0] != "call" else None
        if step.name in ("ld", "st"):
            m = ACCESS.fullmatch(op)
            place = operands[step.name == "ld"] if len(operands) == 2 else ("", "")
            if not m or place[0] != "place" or op.startswith("st.global"):
                raise Unknown(f"unknown access: {' '.join(words)}")
            if m[2] == "param" and place[1][0] != "%":
                size = int(m[4]) // 8 * (2 if m[3] else 1)
                self.parameter(line, m[1] == "ld", place[1], place[2], size)
                if block and place[1] in block.types:
                    block = None
        if block and block.called:
            block.after = True
        elif block and block.stored:
            block.apart = True
        self.steps.append(step)

    def own(self, o):
        """The operand with another name for the `tmp` of each block. A new block has a new one."""
        if o[0] == "pair":
            return "pair", [self.own(x) for x in o[1]]
        if self.block and o[1] in self.block.registers:
            return o[0], f"{o[1]}#{self.block.number}", *o[2:]
        return o

    def text(self):
        for line, words in statements(self.f.tokens):
            if words == ["{"]:
                if self.block:
                    raise Unknown("a block in a block")
                self.blocks += 1
                self.block = Block(self.blocks)
            elif words == ["}"]:
                assert self.block  # each brace of a body has its other one
                if self.block.types and not self.block.called:
                    self.wrong(line, "a block with parameters and no call")
                self.block = None
            elif words[1:] == [":"]:
                if self.block:
                    self.wrong(line, "a label in a block")
                if words[0] in self.labels:
                    self.wrong(line, f"two labels {words[0]}")
                self.mean(line, words[0], "a label")
                self.labels[words[0]] = len(self.steps)
                self.carry = None
            elif words[0] == ".":
                self.declare(line, words)
            else:
                self.instruction(line, words)

    # What the registers can hold on the paths to an instruction: a set for each.

    def effect(self, step, env, say):
        """Change `env` by one step. `say` gets what is wrong with it."""
        op, name, xs = step.op, step.name, step.operands
        if not xs:
            return
        load = name == "ld"

        def tags(o):
            if o[0] == "register":
                return env.get(o[1], UNSET)
            return frozenset().union(*map(tags, o[1])) if o[0] == "pair" else A_WORD

        def plain(o, what):
            """No address of one state space."""
            for t in tags(o):
                if space(t) in (LOCAL, TABLE):
                    say(f"{SAID[space(t)]} {what} without cvta")

        out = A_WORD
        if m := ACCESS.fullmatch(op):
            place = xs[load]
            if not load:
                plain(
                    xs[1],
                    "goes to a parameter" if m[2] == "param" else "goes to memory",
                )
            if place[1][0] == "%":
                size = int(m[4]) // 8 * (2 if m[3] else 1)
                for t in tags(("register", place[1])) - UNSET:
                    self.access(op, m[2], load, size, t, place[2], say)
            elif m[2] != "param":
                say(f"{op} of a name")
            if not load:
                return
        elif xs[-1][0] == "name":  # of a mov.b64
            x = xs[-1][1]
            if x in self.variables:
                out = frozenset([(TABLE if x in self.tables else LOCAL, x, 0)])
            else:
                say(f"the address of {x}, which is not declared")
        elif op == "mov.b64" and xs[0][0] == "register":
            out = tags(xs[1])
        elif name == "cvta":
            want, to = {
                "cvta.local.u64": (LOCAL, NEAR),
                "cvta.global.u64": (TABLE, FAR),
                "cvta.to.local.u64": (NEAR, LOCAL),
            }.get(op, (None, None))
            out = set()
            for t in tags(xs[1]) - UNSET:
                if space(t) != want:
                    say(f"{op} of {SAID[space(t)]}")
                elif t[1] in self.params:
                    say(f"{op} of the address of a parameter")
                else:
                    out.add((to, *t[1:]))
        elif op in SUMS:
            sums, by = UNSET, 0
            for i, x in enumerate(xs[1:], 1):
                if i not in SUMS[op]:
                    plain(x, "is used as a number")
                # the offset is not known if there is a product or another register
                n = x[1] if x[0] == "number" and name != "mad" else None
                if n is None:
                    pairs = [(a, b) for a in sums for b in tags(x)]
                    sums = frozenset(self.total(a, b, say) for a, b in pairs)
                else:
                    by += n if i in SUMS[op] else -n
            out = {moved(t, by) for t in sums}
        elif op == "selp.b64":
            out = tags(xs[1]) | tags(xs[2])
        else:
            for x in xs[1:]:
                plain(x, "is used as a number")
        # a copy of a register that is not written is reported once, where it is read
        out = few(out) - UNSET or A_WORD
        for r in registers(xs[0]):
            env[r] = few(out | env.get(r, UNSET)) if step.guard else out

    def total(self, a, b, say):
        """What the sum of two registers holds. That of two addresses is any word."""
        if NOTHING in (a, b):
            return b if a == NOTHING else a
        if isinstance(a, tuple) and isinstance(b, tuple):
            if {space(a), space(b)} & {LOCAL, TABLE}:
                say("the sum of two addresses")
            return WORD
        return moved(b if a == WORD else a, None)

    def access(self, op, where, load, size, t, more, say):
        """An access of `size` bytes to `[%rdN+more]`, where the register holds `t`."""
        name = t[1] if isinstance(t, tuple) else None
        at = moved(t, more)[2] if name else None
        if where == "param":
            right = load and at == 0 and self.params.get(name) == (size, size)
        elif where:
            right = space(t) == (LOCAL if where == "local" else TABLE)
        else:
            right = space(t) not in (LOCAL, TABLE)
        if not right:
            say(f"{op} through {SAID[space(t)]}")
        elif at is None:
            # in Lean nothing known lies around a variable in .local or a table
            if name in self.params:
                say(f"an access somewhere in {name}")
        elif not 0 <= at <= self.variables[name][0] - size:
            say(f"an access outside of {name}")
        elif name in self.params:
            if not load:
                say(f"a store into {name}")
            if at % size or self.variables[name][1] % size:
                say(f"an access of {size} bytes that {name} is not aligned for")

    def flow(self):
        steps, n = self.steps, len(self.steps)
        starts = set(self.labels.values())

        def walk(start, env, say):
            """From `start` to the end of the block. The blocks that can be next."""
            i = start
            while i < n:
                step = steps[i]
                say(step, env)
                if step.name == "bra":
                    if step.operands[0][1] not in self.labels:
                        self.wrong(step.line, "a branch to no label")
                        return []
                    to = self.labels[step.operands[0][1]]
                    return [to, i + 1] if step.guard else [to]
                if step.op in ENDS and not step.guard:
                    return []
                i += 1
                if i in starts:
                    return [i]
            self.wrong(self.f.line, "a path to the end of the text without ret")
            return []

        states, todo = {0: {}}, [0]
        while todo:
            i = heapq.heappop(todo)
            env = dict(states[i])
            after = walk(i, env, lambda s, e: self.effect(s, e, lambda _: None))
            for j in after:
                old = states.get(j)
                if old is None:
                    new = env
                else:
                    new = {
                        r: few(env.get(r, UNSET) | old.get(r, UNSET))
                        for r in env.keys() | old
                    }
                if new != old:
                    states[j] = dict(new)
                    if j not in todo:
                        heapq.heappush(todo, j)

        def last(step, env):
            sources = step.operands if step.name == "st" else step.operands[1:]
            read = [r for o in sources for r in registers(o)]
            read += [step.guard] if step.guard else []
            self.unset |= {
                r.split("#")[0] for r in read if NOTHING in env.get(r, UNSET)
            }
            self.effect(step, env, lambda text: self.wrong(step.line, text))

        for i in sorted(states):
            walk(i, dict(states[i]), last)

    def run(self):
        try:
            self.text()
            if self.taken and self.depot:
                self.wrong(
                    self.taken, "the address of a parameter beside a variable in .local"
                )
            if not self.found:
                self.flow()
        except Unknown as e:
            self.wrong(self.f.line, str(e))
        for step in self.steps:
            if step.op.startswith("ld.param") and step.operands[1][1][0] == "%":
                self.selected += 1
        return self


def look(modules):
    """What modules that are linked together do against the rules, and how many functions,
    instructions and calls they have, and calls with another instruction after their first
    `st.param`."""
    parts = [read(m) for m in modules]
    found, types, steps, apart = [], {}, [], 0
    for functions, others, _ in parts:
        for f in [*functions, *others]:
            if types.setdefault(f.name, f.type()) != f.type():
                found.append(f"{f.name}: declared with two types")
    names = [f.name for functions, _, _ in parts for f in functions]
    both = names + [name for _, _, tables in parts for name, _ in tables]
    for name in sorted(set(both)):
        if both.count(name) > 1:
            found.append(f"the modules: {name} is defined twice")
    for functions, _, tables in parts:
        for f in functions:
            c = Check(f, types.keys(), tables).run()
            steps += c.steps
            apart += c.apart
            found += [f"{f.name}, line {line}: {text}" for line, text in c.found]
            if c.found:
                continue
            if c.selected != SELECTED.get(f.name, 0):
                found.append(f"{f.name}: {c.selected} ld.param through a register")
            if c.unset != set(UNWRITTEN.get(f.name, [])):
                found.append(
                    f"{f.name}: some path has not written {' '.join(sorted(c.unset))}"
                )
    calls = sum(s.name == "call" for s in steps)
    return found, (len(names), len(steps), calls, apart)


def without_cvta(modules):
    """How many `cvta` the modules have, and for how many the check sees a `mov` instead."""
    parts, count, seen_ = [read(m) for m in modules], 0, 0
    names = {f.name for part in parts for f in [*part[0], *part[1]]}
    for functions, _, tables in parts:
        for f in functions:
            for i, (t, line) in enumerate(f.tokens):
                if t != "cvta":
                    continue
                end = next(
                    j for j in range(i, len(f.tokens)) if f.tokens[j][0][0] == "%"
                )
                other = copy.copy(f)
                other.tokens = f.tokens[:i] + [(x, line) for x in ("mov", ".", "b64")]
                other.tokens += f.tokens[end:]
                count += 1
                seen_ += bool(Check(other, names, tables).run().found)
    return seen_, count


# A right module, with the forms that the tracked modules have.
RIGHT = """
.version 6.3
.target sm_75
.address_size 64
.extern .func other ( .param .b64 other_param_0 );
.visible .global .align 8 .b8 T[16] = {1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0};
.visible .func (.param .b64 func_retval0) g(
	.param .b64 g_param_0,
	.param .align 8 .b8 g_param_1[16]
)
{
	.reg .b64 	%rd<3>;
	ld.param.b64 	%rd1, [g_param_0];
	ld.param.b64 	%rd2, [g_param_1+8];
	add.s64 	%rd1, %rd1, %rd2;
	st.param.b64 	[func_retval0], %rd1;
	ret;
}
.visible .func (.param .b64 func_retval0) f(
	.param .b64 f_param_0,
	.param .align 16 .b8 f_param_1[16]
)
{
	.local .align 8 .b8 	__local_depot1[16];
	.reg .b64 	%SP;
	.reg .b64 	%SPL;
	.reg .pred 	%p<2>;
	.reg .b32 	%r<3>;
	.reg .b64 	%rd<9>;

// %bb.0:
	mov.b64 	%SPL, __local_depot1;
	cvta.local.u64 	%SP, %SPL;
	ld.param.b64 	%rd1, [f_param_0];
	ld.param.v2.b64 	{%rd2, %rd3}, [f_param_1];
	ld.b64 	%rd2, [%rd1+8];
	setp.eq.s64 	%p1, %rd2, 0;
	@%p1 bra 	$L_1;
	add.u64 	%rd4, %SP, 8;
	add.u64 	%rd5, %SPL, 8;
	st.local.b64 	[%rd5], %rd3;
	ld.b64 	%rd6, [%rd4];
	cvta.to.local.u64 	%rd7, %rd4;
	ld.local.b64 	%rd6, [%rd7];
	add.s64 	%rd7, %rd6, %SPL;
	st.local.b64 	[%rd7], %rd6;
	{ .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd6; }
	mov.b64 	%rd8, T;
	mad.lo.s64 	%rd8, %rd6, 8, %rd8;
	ld.global.nc.b64 	%rd2, [%rd8];
	{ // callseq 0, 0
	.param .b64 	param0;
	.param .align 8 .b8 	param1[16];
	.param .b64 	retval0;
	st.param.b64 	[param0], %rd4;
	st.param.b64 	[param1], %rd2;
	st.param.b64 	[param1+8], %rd3;
	call.uni (retval0), g, (param0, param1);
	ld.param.b64 	%rd2, [retval0];
	} // callseq 0
$L_1:
	st.param.b64 	[func_retval0], %rd2;
	ret;
}
.weak .func (.param .b64 func_retval0) h(
	.param .align 16 .b8 h_param_0[16]
)
{
	.reg .pred 	%p<1>;
	.reg .b64 	%rd<6>;
	mov.b64 	%rd1, h_param_0;
	ld.local.v2.b64 	{%rd2, %rd3}, [%rd1];
	ld.local.b64 	%rd4, [%rd1+8];
	add.cc.s64 	%rd5, %rd2, %rd4;
	addc.cc.s64 	%rd5, %rd3, 0;
	st.param.b64 	[func_retval0], %rd5;
	ret;
}
"""
# The statements of this file that report a fault.
REPORTS = r"(self\.wrong|say|found\.append)\(|raise Unknown\("
A_CALL = "call.uni (retval0), g, (param0, param1);"
A_RESULT = "ld.param.b64 \t%rd2, [retval0];"
WRITTEN = "st.local.b64 \t[%rd5], %rd3;"
A_TABLE = ".visible .global"
LAST = ".weak .func (.param .b64 func_retval0) h("
# What is wrong, what stands there instead of what, and what the check has to say, and nothing else.
WRONG = [
    (
        "a generic load from .local",
        "ld.b64 \t%rd6, [%rd4]",
        "ld.b64 \t%rd6, [%SPL]",
        "ld.b64 through an address in .local",
    ),
    (
        "ld.local from a generic address",
        "ld.local.b64 \t%rd6, [%rd7]",
        "ld.local.b64 \t%rd6, [%rd4]",
        "ld.local.b64 through a generic address",
    ),
    (
        "ld.global from .local",
        "ld.global.nc.b64 \t%rd2, [%rd8]",
        "ld.global.nc.b64 \t%rd2, [%SPL]",
        "ld.global.nc.b64 through an address in .local",
    ),
    (
        "ld.local from a table",
        "ld.local.b64 \t%rd6, [%rd7]",
        "mov.b64 \t%rd7, T;\n\tld.local.b64 \t%rd6, [%rd7]",
        "ld.local.b64 through an address in .global",
    ),
    ("ld.global from a word", "[%rd8]", "[%rd1]", "ld.global.nc.b64 through a word"),
    (
        "st.local to a pointer from outside",
        "[%rd5], %rd3",
        "[%rd1], %rd3",
        "st.local.b64 through a word",
    ),
    (
        "an address in .local on one of two paths",
        WRITTEN,
        "@%p1 bra $L_2;\n\tmov.b64 \t%rd4, %SPL;\n$L_2:\n\t" + WRITTEN,
        [
            "ld.b64 through an address in .local",
            "cvta.to.local.u64 of an address in .local",
            "an address in .local goes to a parameter without cvta",
        ],
    ),
    (
        "a word on one of two paths",
        "add.u64 \t%rd5, %SPL, 8;",
        """mov.b64 \t%rd5, %SPL;
	@%p1 bra $L_2;
	mov.b64 \t%rd5, %rd1;
$L_2:
	add.u64 \t%rd5, %rd5, 8;""",
        "st.local.b64 through a word",
    ),
    (
        "a word if a guard is true",
        WRITTEN,
        "@%p1 mov.b64 \t%rd5, %rd1;\n\t" + WRITTEN,
        "st.local.b64 through a word",
    ),
    (
        "the sum of two addresses",
        "%rd4, %SP, 8",
        "%rd4, %SPL, %SP",
        [
            "the sum of two addresses",
            "cvta.to.local.u64 of a word",
            "ld.local.b64 through a word",
        ],
    ),
    (
        "an address in .local for a call",
        "[param0], %rd4",
        "[param0], %rd5",
        "an address in .local goes to a parameter without cvta",
    ),
    (
        "an address in .local in memory",
        "[%rd5], %rd3",
        "[%rd5], %rd5",
        "an address in .local goes to memory without cvta",
    ),
    (
        "a comparison of an address in .local",
        "%p1, %rd2, 0",
        "%p1, %SPL, 0",
        "an address in .local is used as a number without cvta",
    ),
    (
        "cvta.local of a table",
        "add.u64 \t%rd4, %SP, 8",
        "mov.b64 \t%rd4, T;\n\tcvta.local.u64 \t%rd4, %rd4",
        [
            "cvta.local.u64 of an address in .global",
            "cvta.to.local.u64 of a word",
            "ld.local.b64 through a word",
        ],
    ),
    (
        "ld.param through a register",
        "ld.param.b64 \t%rd1, [g_param_0]",
        "mov.b64 \t%rd1, g_param_0;\n\tld.param.b64 \t%rd1, [%rd1]",
        "1 ld.param through a register",
    ),
    (
        "16 bytes of a parameter with .align 8",
        ".param .align 16 .b8 f_param_1",
        ".param .align 8 .b8 f_param_1",
        "an access of 16 bytes that f_param_1 is not aligned for",
    ),
    (
        "8 bytes of a parameter with .align 1",
        ".param .b64 f_param_0",
        ".param .align 1 .b8 f_param_0[8]",
        "an access of 8 bytes that f_param_0 is not aligned for",
    ),
    (
        "a load behind the end of a parameter",
        "[f_param_0]",
        "[f_param_0+8]",
        "an access outside of f_param_0",
    ),
    (
        "a parameter that is not declared",
        "[f_param_0]",
        "[f_param_2]",
        "the parameter f_param_2 is not declared",
    ),
    (
        "st.param to an input",
        WRITTEN,
        "st.param.b64 \t[f_param_0], %rd3;\n\t" + WRITTEN,
        "st.param to an input",
    ),
    (
        "ld.param of the result",
        WRITTEN,
        "ld.param.b64 \t%rd3, [func_retval0];\n\t" + WRITTEN,
        "ld.param of the result",
    ),
    (
        "st.param to a param0 that is not declared",
        WRITTEN,
        "st.param.b64 \t[param0], %rd3;\n\t" + WRITTEN,
        "the parameter param0 is not declared",
    ),
    (
        "a label between st.param and the call",
        A_CALL,
        "$L_2:\n\t" + A_CALL,
        "a label in a block",
    ),
    (
        "a guard for a call",
        A_CALL,
        "@%p1 " + A_CALL,
        ["a branch or a guard in a block", "a guard on call.uni"],
    ),
    (
        "an argument without a value",
        "st.param.b64 \t[param0], %rd4;\n",
        "",
        "a call with a parameter that has no value",
    ),
    (
        "an argument with another alignment",
        ".align 8 .b8 \tparam1[16]",
        ".align 16 .b8 \tparam1[16]",
        "a call with other types than g declares",
    ),
    (
        "an argument with another size",
        ".align 8 .b8 \tparam1[16]",
        ".align 8 .b8 \tparam1[24]",
        "a call with other types than g declares",
    ),
    (
        "an argument of another type",
        ".param .b64 \tparam0",
        ".param .align 8 .b8 \tparam0[8]",
        "a call with other types than g declares",
    ),
    (
        "%rd with .b32",
        ".reg .b64 \t%rd<9>",
        ".reg .b32 \t%rd<9>",
        "%rd is declared with .b32",
    ),
    (
        "too few registers",
        ".reg .b64 \t%rd<9>",
        ".reg .b64 \t%rd<8>",
        "the register %rd8 is not declared",
    ),
    (
        "an offset of more than 32 bits",
        "%rd2, [%rd1+8]",
        "%rd2, [%rd1+8589934592]",
        "an offset of more than 32 bits",
    ),
    (
        "a register that one path does not write",
        "[func_retval0], %rd2",
        "[func_retval0], %rd6",
        "some path has not written %rd6",
    ),
    (
        "two equal registers for ld.param.v2",
        "{%rd2, %rd3}, [f_param_1]",
        "{%rd3, %rd3}, [f_param_1]",
        "a pair of equal registers is written",
    ),
    (
        "two equal registers for mov",
        "{tmp, %r1}",
        "{%r1, %r1}",
        "a pair of equal registers is written",
    ),
    (
        "a block with its own %rd",
        "{ .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd6; }",
        "{ .reg .b64 %rd<9>; mov.b64 %rd6, 5; }",
        "%rd is declared for a block",
    ),
    (
        "the tmp of another block",
        "{ .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd6; }",
        "{ .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd6; }\n\t{ .reg .b32 tmp; mov.b32 %r2, tmp; }",
        "some path has not written tmp",
    ),
    (
        "tmp outside of a block",
        ".reg .b32 \t%r<3>;",
        ".reg .b32 \t%r<3>;\n\t.reg .b32 \ttmp;",
        "tmp is declared for the function",
    ),
    (
        "bra.uni with a guard",
        "@%p1 bra \t$L_1",
        "@%p1 bra.uni \t$L_1",
        "a guard on bra.uni",
    ),
    (
        "a load behind .local, where Lean has the copy of f_param_1",
        WRITTEN,
        "mov.b64 \t%rd1, f_param_1;\n\tld.local.b64 \t%rd6, [%SPL+16];\n\t" + WRITTEN,
        "the address of a parameter beside a variable in .local",
    ),
    (
        "a load before f_param_1, where Lean has .local",
        WRITTEN,
        "mov.b64 \t%rd1, f_param_1;\n\tld.local.b64 \t%rd6, [%rd1+-8];\n\t" + WRITTEN,
        "the address of a parameter beside a variable in .local",
    ),
    (
        "a load behind .local",
        "ld.local.b64 \t%rd6, [%rd7]",
        "ld.local.b64 \t%rd6, [%SPL+16]",
        "an access outside of __local_depot1",
    ),
    (
        "a load before .local",
        "add.u64 \t%rd5, %SPL, 8",
        "sub.u64 \t%rd5, %SPL, 8",
        "an access outside of __local_depot1",
    ),
    (
        "a generic load behind .local",
        "%rd4, %SP, 8",
        "%rd4, %SP, 16",
        "an access outside of __local_depot1",
    ),
    (
        "a load behind a table",
        "mad.lo.s64 \t%rd8, %rd6, 8, %rd8;",
        "add.s64 \t%rd8, %rd8, 16;",
        "an access outside of T",
    ),
    (
        "a load behind the copy of a parameter",
        "[%rd1+8];\n\tadd.cc",
        "[%rd1+16];\n\tadd.cc",
        "an access outside of h_param_0",
    ),
    (
        "a load before the copy of a parameter",
        "[%rd1+8];\n\tadd.cc",
        "[%rd1+-8];\n\tadd.cc",
        "an access outside of h_param_0",
    ),
    (
        "a load of 16 bytes over the end of a parameter",
        "{%rd2, %rd3}, [%rd1]",
        "{%rd2, %rd3}, [%rd1+8]",
        ["an access outside of h_param_0"],
    ),
    (
        "a load from the copy of a parameter with .align 8",
        ".align 16 .b8 h_param_0",
        ".align 8 .b8 h_param_0",
        "an access of 16 bytes that h_param_0 is not aligned for",
    ),
    (
        "an offset in a parameter that is not a number",
        "ld.local.b64 \t%rd4, [%rd1+8];",
        "add.s64 \t%rd1, %rd1, %rd2;\n\tld.local.b64 \t%rd4, [%rd1];",
        "an access somewhere in h_param_0",
    ),
    (
        "a loop from the end of a parameter down",
        "ld.local.b64 \t%rd4, [%rd1+8];",
        """$L_1:
	ld.local.b64 	%rd4, [%rd1+8];
	add.s64 	%rd1, %rd1, -8;
	setp.eq.s64 	%p0, %rd4, 0;
	@%p0 bra 	$L_1;""",
        "an access somewhere in h_param_0",
    ),
    (
        "a store into the copy of a parameter, before its name is read",
        "add.cc.s64 \t%rd5, %rd2, %rd4;",
        """st.local.b64 	[%rd1], %rd3;
	ld.param.b64 	%rd2, [h_param_0];
	add.cc.s64 	%rd5, %rd2, %rd4;""",
        "a store into h_param_0",
    ),
    (
        "a generic address of a parameter",
        "add.cc.s64 \t%rd5, %rd2, %rd4;",
        "cvta.local.u64 \t%rd5, %rd1;\n\tadd.cc.s64 \t%rd5, %rd2, %rd4;",
        "cvta.local.u64 of the address of a parameter",
    ),
    (
        "ld.param of a structure through a register",
        "ld.local.b64 \t%rd4, [%rd1+8];",
        "ld.param.b64 \t%rd4, [%rd1+8];",
        "ld.param.b64 through an address in .local",
    ),
    (
        "a variable in .local with the name of a table",
        "__local_depot1[16]",
        "T[16]",
        "T is a table and a variable in .local",
    ),
    (
        "a table with the name of a parameter",
        ".visible .global",
        ".global .align 8 .b8 h_param_0[8] = {1};\n.visible .global",
        "h_param_0 is a table and parameter 0",
    ),
    (
        "a parameter of a call with the name of one of the function",
        ".param .b64 \tparam0;",
        ".param .b64 \tparam0;\n\t.param .b64 \tf_param_0;",
        [
            "f_param_0 is parameter 0 and a parameter of a call",
            "a call with other parameters than its block declares",
        ],
    ),
    (
        "a carry from two instructions before",
        "addc.cc.s64",
        "mov.b64 \t%rd2, %rd3;\n\taddc.cc.s64",
        "addc.cc.s64 does not follow an instruction with a carry",
    ),
    (
        "a carry over a label",
        "addc.cc.s64",
        "$L_1:\n\taddc.cc.s64",
        "addc.cc.s64 does not follow an instruction with a carry",
    ),
    (
        "a borrow as a carry",
        "add.cc.s64",
        "sub.cc.s64",
        "addc.cc.s64 does not follow an instruction with a carry",
    ),
    (
        "a carry as a borrow",
        "addc.cc.s64",
        "subc.cc.s64",
        "subc.cc.s64 does not follow an instruction with a borrow",
    ),
    (
        "double precision as single precision",
        ".target sm_75",
        ".target sm_75, map_f64_to_f32",
        "the module does not start with the version, target and address size",
    ),
    (
        "addresses of 32 bits",
        ".address_size 64",
        ".address_size 32",
        "the module does not start with the version, target and address size",
    ),
    (
        "a directive for a function",
        ".weak .func (.param .b64 func_retval0) h(",
        ".extern .func k() .noreturn;\n.weak .func (.param .b64 func_retval0) h(",
        "unknown text outside of a function: . extern . func k ( ) .",
    ),
    (
        "an entry",
        ".weak .func (.param .b64 func_retval0) h(",
        ".visible .entry k()\n{\n\tret;\n}\n.weak .func (.param .b64 func_retval0) h(",
        "unknown text outside of a function: . visible . entry k ( ) {",
    ),
    (
        "a table with too many numbers",
        "T[16] = {",
        "T[8] = {",
        "the table T has more numbers than bytes",
    ),
    (
        "an alignment of 24",
        ".align 8 .b8 T",
        ".align 24 .b8 T",
        "unknown alignment: 24",
    ),
    (
        "two tables with one name",
        ".visible .global",
        ".global .align 8 .b8 T[8] = {1};\n.visible .global",
        "T is defined twice",
    ),
    (
        "two functions with one name",
        ") h(",
        ") g(",
        ["g is defined twice", "declared with two types"],
    ),
    (
        "two declarations of a function",
        ".extern .func other",
        ".extern .func other ();\n.extern .func other",
        "declared with two types",
    ),
    (
        "a function without an end",
        "%rd5;\n\tret;\n}\n",
        "%rd5;\n\tret;\n",
        "h has no end",
    ),
    (
        "a statement without an end",
        "%rd5;\n\tret;",
        "%rd5;\n\tret",
        "a statement has no end",
    ),
    (
        "an octal number",
        "%rd3, 0;",
        "%rd3, 021;",
        "unknown operand: 021",
    ),
    (
        "half a number",
        "%rd3, 0;",
        "%rd3, 0d3FF00000;",
        "unknown operand: 0d3FF00000",
    ),
    (
        "a parameter of 8 bits",
        ".param .b64 g_param_0",
        ".param .b8 g_param_0",
        "unknown declaration: . param . b8 g_param_0",
    ),
    (
        "another pragma",
        ".reg .pred \t%p<2>;",
        '.pragma "x";\n\t.reg .pred \t%p<2>;',
        'unknown declaration: . pragma "x"',
    ),
    (
        "a call without .uni",
        A_CALL,
        "call (retval0), g, (param0, param1);",
        "unknown call: call ( retval0 ) , g , ( param0 , param1 )",
    ),
    (
        "a branch over a table",
        "@%p1 bra \t$L_1",
        "@%p1 bra.idx \t$L_1",
        "unknown branch: bra.idx",
    ),
    (
        "a load of .f64",
        "ld.local.b64 \t%rd6, [%rd7]",
        "ld.local.f64 \t%rd6, [%rd7]",
        "unknown access: ld . local . f64 %rd6 , [ %rd7 ]",
    ),
    (
        "a block in a block",
        "{ .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd6; }",
        "{ { .reg .b32 tmp; mov.b64 {tmp, %r1}, %rd6; } }",
        "a block in a block",
    ),
    (
        "registers declared twice",
        ".reg .b32 \t%r<3>;",
        ".reg .b32 \t%r<3>;\n\t.reg .b32 \t%r<5>;",
        "%r is declared twice",
    ),
    (
        "two variables in .local",
        ".reg .b64 \t%SP;",
        ".local .align 8 .b8 \tx[8];\n\t.reg .b64 \t%SP;",
        "a second variable in .local, or one in a block",
    ),
    (
        "a parameter of a call outside of a block",
        WRITTEN,
        ".param .b64 \tparam0;\n\t" + WRITTEN,
        "a .param variable outside of a call",
    ),
    (
        "a parameter of a call that is declared twice",
        ".param .b64 \tparam0;",
        ".param .b64 \tparam0;\n\t.param .b64 \tparam0;",
        "param0 is declared twice",
    ),
    (
        "two labels with one name",
        "$L_1:",
        "$L_1:\n$L_1:",
        "two labels $L_1",
    ),
    (
        "a branch to no label",
        "bra \t$L_1",
        "bra \t$L_2",
        "a branch to no label",
    ),
    (
        "an end without ret",
        "%rd5;\n\tret;",
        "%rd5;",
        "a path to the end of the text without ret",
    ),
    (
        "a result before the call",
        A_CALL,
        A_RESULT + "\n\t" + A_CALL,
        "an access on the wrong side of the call",
    ),
    (
        "an argument after the call",
        A_CALL,
        A_CALL + "\n\tst.param.b64 \t[param0], %rd4;",
        "an access on the wrong side of the call",
    ),
    (
        "a store to the result of a call",
        A_CALL,
        "st.param.b64 \t[retval0], %rd4;\n\t" + A_CALL,
        "an access on the wrong side of the call",
    ),
    (
        "an instruction between a call and its result",
        A_RESULT,
        "mov.b64 \t%rd6, %rd3;\n\t" + A_RESULT,
        "an instruction between a call and its ld.param",
    ),
    (
        "two calls in a block",
        A_CALL,
        A_CALL + "\n\t" + A_CALL,
        "a call without its own block",
    ),
    (
        "arguments in another order",
        A_CALL,
        "call.uni (retval0), g, (param1, param0);",
        "a call with other types than g declares",
    ),
    (
        "a call without its last argument",
        A_CALL,
        "call.uni (retval0), g, (param0);",
        "a call with other parameters than its block declares",
    ),
    (
        "a call of a function that is not declared",
        A_CALL,
        "call.uni (retval0), k, (param0, param1);",
        "a call of k, which is not declared before",
    ),
    (
        "a block for a call without the call",
        A_CALL + "\n\t" + A_RESULT,
        "",
        "a block with parameters and no call",
    ),
    (
        "ld.local of a name",
        "ld.local.b64 \t%rd6, [%rd7]",
        "ld.local.b64 \t%rd6, [__local_depot1]",
        "ld.local.b64 of a name",
    ),
    (
        "the address of a name that nothing declares",
        "%rd8, T;",
        "%rd8, U;",
        ["the address of U, which is not declared", "ld.global.nc.b64 through a word"],
    ),
    (
        "a comparison with a name",
        "%p1, %rd2, 0",
        "%p1, %rd2, T",
        "setp.eq.s64 of a name",
    ),
    (
        "an octal number in a table",
        "T[16] = {1,",
        "T[16] = {010,",
        "unknown text outside of a function: . visible . global . align 8 .",
    ),
    (
        "an octal size of a table",
        "T[16]",
        "T[020]",
        "unknown text outside of a function: . visible . global . align 8 .",
    ),
    (
        "an octal alignment of a table",
        ".align 8 .b8 T",
        ".align 010 .b8 T",
        "unknown text outside of a function: . visible . global . align 010 .",
    ),
    (
        "an octal number of registers",
        "%rd<9>",
        "%rd<011>",
        "unknown declaration: . reg . b64 %rd < 011 >",
    ),
    (
        "an octal size in .local",
        "__local_depot1[16]",
        "__local_depot1[020]",
        "unknown declaration: . local . align 8 . b8 __local_depot1 [ 020 ]",
    ),
    (
        "an octal size of a parameter",
        "g_param_1[16]",
        "g_param_1[020]",
        "unknown declaration: . param . align 8 . b8 g_param_1 [ 020 ]",
    ),
    (
        "an octal offset",
        "[%rd1+8];\n\tadd.cc",
        "[%rd1+010];\n\tadd.cc",
        "unknown operand: [ %rd1 + 010 ]",
    ),
    (
        "a register with a 0 in front",
        "%rd1, h_param_0",
        "%rd01, h_param_0",
        "unknown operand: %rd01",
    ),
    (
        "a variable in .local with the name of an argument",
        "__local_depot1[16]",
        "param0[16]",
        "param0 is a variable in .local and a parameter of a call",
    ),
    (
        "a table with the name of an argument",
        A_TABLE,
        ".global .align 8 .b8 param1[8] = {1};\n" + A_TABLE,
        "param1 is a table and a parameter of a call",
    ),
    (
        "a variable in .local with the name of the called function",
        "__local_depot1[16]",
        "g[16]",
        "g is a function and a variable in .local",
    ),
    (
        "a table with the name of a function",
        A_TABLE,
        ".global .align 8 .b8 other[8] = {1};\n" + A_TABLE,
        "other is a function and a table",
    ),
    (
        "a table with the name of a register",
        A_TABLE,
        ".global .align 8 .b8 tmp[8] = {1};\n" + A_TABLE,
        "tmp is a table and a register",
    ),
    (
        "a label with the name of a table",
        "$L_1:",
        "T:\n$L_1:",
        "T is a table and a label",
    ),
    (
        "an argument with the name of the result",
        ".param .b64 \tretval0;",
        ".param .b64 \tretval0;\n\t.param .b64 \tfunc_retval0;",
        [
            "func_retval0 is the result and a parameter of a call",
            "a call with other parameters than its block declares",
        ],
    ),
    (
        "two parameters with one name",
        "g_param_1[16]",
        "g_param_0[16]",
        [
            "g_param_0 is parameter 0 and parameter 1",
            "the parameter g_param_1 is not declared",
        ],
    ),
    (
        "a call of a function that comes later",
        LAST,
        ".func k()\n{\n\t{ call.uni l; }\n\tret;\n}\n.func l()\n{\n\tret;\n}\n" + LAST,
        "a call of l, which is not declared before",
    ),
    (
        "a table that comes later",
        LAST,
        ".func k()\n{\n\t.reg .b64 %rd<2>;\n\tmov.b64 %rd1, U;\n\tret;\n}\n.global .align 8 .b8 U[8] = {1};\n"
        + LAST,
        "the address of U, which is not declared",
    ),
    (
        "no operand behind a comma",
        "%rd3, 0;",
        "%rd3, ;",
        "unknown operand: ",
    ),
    (
        "a word behind a pair",
        "{%rd2, %rd3}, [f_param_1]",
        "{%rd2, %rd3} %rd4, [f_param_1]",
        "unknown operand: { %rd2 , %rd3 } %rd4",
    ),
    (
        "a word before a pair",
        "{%rd2, %rd3}, [f_param_1]",
        "%rd4 {%rd2, %rd3}, [f_param_1]",
        "unknown operand: %rd4 { %rd2 , %rd3 }",
    ),
    (
        "two predicates with another sign than |",
        "%p1, %rd2, 0",
        "%p1+%p0, %rd2, 0",
        "unknown operand: %p1 + %p0",
    ),
    (
        "a colon behind an operand",
        "%rd8, T;",
        "%rd8, T: ;",
        "unknown operand: T :",
    ),
    (
        "an address in a register that is not declared",
        "[%rd1+8];\n\tadd.cc",
        "[%rd6+8];\n\tadd.cc",
        "the register %rd6 is not declared",
    ),
    (
        "a load before a parameter",
        "[g_param_1+8]",
        "[g_param_1+-8]",
        "an access outside of g_param_1",
    ),
    (
        "an argument that is stored across two words",
        "[param1+8], %rd3",
        "[param1+4], %rd3",
        "an access of 8 bytes that param1 is not aligned for",
    ),
    (
        "a load of 8 bytes from an odd address in a parameter",
        "[%rd1+8];\n\tadd.cc",
        "[%rd1+1];\n\tadd.cc",
        "an access of 8 bytes that h_param_0 is not aligned for",
    ),
    (
        "an offset below -2^31",
        "%rd2, [%rd1+8]",
        "%rd2, [%rd1+-8589934592]",
        "an offset of more than 32 bits",
    ),
    (
        "a call without braces",
        WRITTEN,
        "call.uni other;\n\t" + WRITTEN,
        "a call without its own block",
    ),
    (
        "one variable for the argument and the result",
        WRITTEN,
        "{\n\t.param .b64 param0;\n\tst.param.b64 [param0], %rd3;\n\tcall.uni (param0), other, (param0);\n\t}\n\t"
        + WRITTEN,
        "a call with other parameters than its block declares",
    ),
    (
        "a branch before a call",
        A_CALL,
        "bra.uni \t$L_1;\n\t" + A_CALL,
        "a branch or a guard in a block",
    ),
    (
        "an exit before a call",
        A_CALL,
        "exit;\n\t" + A_CALL,
        "a branch or a guard in a block",
    ),
    (
        "a load of an argument before the call",
        A_CALL,
        "ld.param.b64 \t%rd6, [param0];\n\t" + A_CALL,
        "an access on the wrong side of the call",
    ),
    (
        "a store to an argument that the block does not have",
        "[param1+8], %rd3",
        "[param2], %rd3",
        "the parameter param2 is not declared",
    ),
    (
        "a load of an input between a call and its result",
        A_RESULT,
        "ld.param.b64 \t%rd6, [f_param_0];\n\t" + A_RESULT,
        "an instruction between a call and its ld.param",
    ),
    (
        "an argument that is declared after the call",
        A_RESULT,
        A_RESULT + "\n\t.param .b64 \tparam2;",
        "a .param variable outside of a call",
    ),
    (
        "a carry from an instruction with a guard",
        "add.cc.s64",
        "@%p0 add.cc.s64",
        "addc.cc.s64 does not follow an instruction with a carry",
    ),
    (
        "a store without brackets",
        "[%rd5], %rd3",
        "%rd5, %rd3",
        "unknown access: st . local . b64 %rd5 , %rd3",
    ),
    (
        "a store into a table",
        "ld.global.nc.b64 \t%rd2, [%rd8];",
        "st.global.nc.b64 \t[%rd8], %rd2;",
        "unknown access: st . global . nc . b64 [ %rd8 ] , %rd2",
    ),
    (
        "the halves of an address in .local",
        "{tmp, %r1}, %rd6",
        "{tmp, %r1}, %SPL",
        "an address in .local is used as a number without cvta",
    ),
    (
        "the halves of a name",
        "{tmp, %r1}, %rd6",
        "{tmp, %r1}, T",
        "mov.b64 of a name",
    ),
    (
        "a mov.u64 of a name",
        "mov.b64 \t%SPL, __local_depot1",
        "mov.u64 \t%SPL, __local_depot1",
        "mov.u64 of a name",
    ),
    (
        "a name as an argument",
        "[param0], %rd4",
        "[param0], T",
        "st.param.b64 of a name",
    ),
    (
        "a sum with a name",
        "%rd4, %SP, 8",
        "%rd4, T, 8",
        "add.u64 of a name",
    ),
    (
        "st.param through a register",
        "st.param.b64 \t[func_retval0], %rd1;",
        "mov.b64 \t%rd2, g_param_0;\n\tst.param.b64 \t[%rd2], %rd1;",
        "st.param.b64 through an address in .local",
    ),
    (
        "ld.param through a register, behind the parameter",
        "ld.param.b64 \t%rd1, [g_param_0]",
        "mov.b64 \t%rd1, g_param_0;\n\tld.param.b64 \t%rd1, [%rd1+8]",
        "ld.param.b64 through an address in .local",
    ),
    (
        "ld.param of the start of a structure through a register",
        "ld.param.b64 \t%rd1, [g_param_0]",
        "mov.b64 \t%rd1, g_param_1;\n\tld.param.b64 \t%rd1, [%rd1]",
        "ld.param.b64 through an address in .local",
    ),
    (
        "a variable in .local in a block",
        "add.s64 \t%rd1, %rd1, %rd2;",
        "{ .local .align 8 .b8 \tx[8]; }\n\tadd.s64 \t%rd1, %rd1, %rd2;",
        "a second variable in .local, or one in a block",
    ),
    (
        "a function without instructions",
        LAST,
        ".func k()\n{\n}\n" + LAST,
        "a path to the end of the text without ret",
    ),
    (
        "a last ret with a guard",
        "%rd5;\n\tret;",
        "%rd5;\n\t@%p0 ret;",
        "a path to the end of the text without ret",
    ),
]


def refused(text):
    """What the rules have against one module, without the places."""
    try:
        return {f.split(": ", 1)[1] for f in look([text])[0]}
    except Unknown as e:
        return {str(e)}


def seen():
    """How many wrong texts the rules refuse, each for its reason. Ends at the first other one."""
    if found := refused(RIGHT):
        raise SystemExit(f"the check refuses a right module: {found}")
    for name, old, new, reasons in WRONG:
        if RIGHT.count(old) != 1:
            raise SystemExit(f"the planted defect has no single place: {name}")
        found = refused(RIGHT.replace(old, new))
        if found != ({reasons} if isinstance(reasons, str) else set(reasons)):
            raise SystemExit(f"the check of the rules says of {name}: {sorted(found)}")
    return len(WRONG)


def unseen(cases=WRONG):
    """How many places of this file report a fault, and the lines of those that `cases` do not need:
    without that place the check still says of each text what it should."""
    tree, places = ast.parse(Path(__file__).read_text()), []
    for node in ast.walk(tree):
        for body in (getattr(node, "body", None), getattr(node, "orelse", None)):
            for i, s in enumerate(body if isinstance(body, list) else []):
                if re.match(REPORTS, ast.unparse(s)):
                    places.append((body, i, s))

    def passes():
        module: dict = {"__name__": "changed"}
        exec(compile(tree, __file__, "exec"), module)  # noqa: S102
        module["WRONG"][:] = cases
        try:
            return module["seen"]() == len(cases)
        except SystemExit:
            return False
        except (
            AssertionError,
            AttributeError,
            IndexError,
            KeyError,
            TypeError,
            ValueError,
        ):
            return False  # it goes on with a text that it cannot read

    if not passes():
        raise SystemExit("the check of the rules does not pass without a change")
    lines = []
    for body, i, s in places:
        body[i] = ast.copy_location(ast.Pass(), s)
        if passes():
            lines.append(s.lineno)
        body[i] = s
    return len(places), lines
