"""Rules of the PTX manual 9.5 that the semantics in Lean does not see, for the tracked modules.

`python3 -B tools/ptx64_text.py check` runs this for the binary64 modules and the binary32 module.

AsIf/GPU/PTX64 gives a byte in `.local` and its generic address one number, so a missing `cvta` has
no effect there. It knows a parameter by its bytes and not by its declared alignment, and it does not
compare the registers with their declarations. A text that breaks such a rule is undefined or illegal
PTX, and the theorems would still be about it. So this check is trusted in the same way as the
comparison of the text. It requires of each function:

- registers (5.4.6): `%rdN`, `%SP` and `%SPL` are declared with `.b64`, `%rN` and `tmp` with `.b32`,
  `%pN` with `.pred`, each once, and N is less than the declared number;
- addresses (6.4.1): `ld.local` and `st.local` get an address in `.local`, `ld.global` one of a table,
  and an access without a state space none of these two. An address of one state space can get an
  offset. Nothing else may use it before `cvta` has made it generic. A word that comes from memory,
  a parameter or a call can be a generic address, never one of a state space. Offsets have 32 bits;
- parameters (5.1.6.4): they are declared, an access is within their size, its own size divides the
  offset and the declared alignment, inputs are only read and the result is only written;
- calls (7.1): `st.param` for a call, the call and `ld.param` for its result stand in one block
  without a label, a branch or a guard. The arguments and the result have the type, the size and the
  alignment that the called function declares.

What a register holds is a dataflow over all paths of the text, also those that no input takes. There
are two named exceptions. SELECTED: an `ld.param` that gets the address of a parameter from a
register. By 5.1.6.4 that address is in `.local`, and Insn.lean says what is assumed about it.
UNWRITTEN: registers that are read where some path has not written them.
"""

import heapq
import re

# The functions with an `ld.param` through a register, and how many they have.
SELECTED = {"asif_m64_ln_term": 1}
# The functions that read a register which some path of the text has not written, and the registers.
# In both a branch on the same predicate comes before, so that no input takes the path, and LLVM has
# the comment `implicit-def` there.
UNWRITTEN = {"as_if_erfcxf": ["%r1392", "%r1393"], "as_if_j1f": ["%r939"]}

TOKEN = re.compile(r'"[^"\n]*"|[%$\w]+|[^\s\w]')
HEADER = re.compile(r"\.func\s*(?:\(([^()]*)\)\s*)?([\w$]+)\s*\(([^()]*)\)\s*([;{])")
GLOBAL = re.compile(r"\.global\s+\.align\s+\d+\s+\.b8\s+([\w$]+)\[\d+\]")
# These are for tokens with a space between two of them.
SCALAR = re.compile(r"\. param \. b(32|64) ([\w$]+)")
ARRAY = re.compile(r"\. param \. align (\d+) \. b8 ([\w$]+) \[ (\d+) \]")
REGISTERS = re.compile(r"\. reg \. (\w+) (%\w+) < (\d+) >")
REGISTER = re.compile(r"\. reg \. (\w+) (%?\w+)")
DEPOT = re.compile(r"\. local \. align \d+ \. b8 ([\w$]+) \[ \d+ \]")
CALL = re.compile(
    r"call \. uni (?:\( ([\w$]+) \) , )?([\w$]+)(?: , \( (?:([\w$]+(?: , [\w$]+)*) )?\))?"
)
NUMBERED = re.compile(r"%(rd|r|p)(0|[1-9]\d*)")
WIDTH = {"%rd": "b64", "%r": "b32", "%p": "pred"}
SINGLE = {"%SP": "b64", "%SPL": "b64", "tmp": "b32"}
ACCESS = re.compile(r"(ld|st)(?:\.(local|global\.nc|param))?(\.v2)?\.[bsu](32|64)")
# These add a number to an address: the operands that can be the address.
SUMS = {"add.s64": (1, 2), "add.u64": (1, 2), "sub.s64": (1,), "sub.u64": (1,)}
SUMS |= dict.fromkeys(
    ("mad.lo.s64", "mad.lo.u64", "mad.wide.s32", "mad.wide.u32"), (3,)
)
ENDS = ("ret", "exit", "trap")

# What a register can hold: an address in `.local` or of a table, the generic address of one, any
# other word, or nothing yet. `("param", i)` is the address of the parameter i, which is in `.local`.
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
    """The address without the number of the parameter."""
    return LOCAL if isinstance(tag, tuple) else tag


def variable(words):
    """The name of a `.param` variable, and its type: bytes, alignment, and whether it is an array."""
    text = " ".join(words)
    if m := SCALAR.fullmatch(text):
        return m[2], (int(m[1]) // 8, int(m[1]) // 8, False)
    if m := ARRAY.fullmatch(text):
        return m[2], (int(m[3]), int(m[1]), True)
    raise Unknown(f"unknown declaration: {text}")


class Function:
    def __init__(self, name, result, params, line):
        self.name, self.result, self.params, self.line = name, result, params, line
        self.tokens = []

    def type(self):
        return self.result and self.result[1], [t for _, t in self.params]


def read(text):
    """The functions of a module, those that it only declares, and the names of its tables."""
    text = re.sub(r"//[^\n]*", "", text)
    functions, others, at, line, counted = [], [], 0, 1, 0
    while m := HEADER.search(text, at):
        result = variable(TOKEN.findall(m[1])) if m[1] is not None else None
        params = [variable(TOKEN.findall(p)) for p in m[3].split(",") if p.strip()]
        line += text.count("\n", counted, m.end())
        f = Function(m[2], result, params, line)
        at = counted = m.end()
        if m[4] == ";":
            others.append(f)
            continue
        functions.append(f)
        depth = 1
        while depth:
            end = text.find("\n", at)
            if end < 0:
                raise Unknown(f"{f.name} has no end")
            for t in TOKEN.finditer(text, at, end):
                depth += {"{": 1, "}": -1}.get(t[0], 0)
                if not depth:
                    end = t.end() - 1
                    break
                f.tokens.append((t[0], line))
            at = counted = end + 1
            line += text[end] == "\n"
    return functions, others, set(GLOBAL.findall(text))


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
        elif len(words) == 1 and t == ":":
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
    if re.fullmatch(r"(?:- )?(?:0|[1-9]\d*)|0[df][0-9A-F]+", text):
        return ("number",)
    if re.fullmatch(r"[A-Za-z_$][\w$]*", text):
        return "name", text
    if m := re.fullmatch(r"\[ ([%\w$]+)(?: \+ (- )?(0|[1-9]\d*))? \]", text):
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


class Block:
    """The variables of a pair of braces: those of a call, or a register `tmp`."""

    def __init__(self):
        self.types, self.registers, self.stored, self.called = {}, {}, set(), False


class Step:
    """One instruction: its line, guard, name with all its parts, first part, and operands."""

    def __init__(self, line, guard, op, operands):
        self.line, self.guard, self.op, self.operands = line, guard, op, operands
        self.name = op.split(".")[0]


class Check:
    """One function. `found` is what is wrong, `unset` the registers of UNWRITTEN."""

    def __init__(self, f, types, tables):
        self.f, self.types, self.tables = f, types, tables
        self.found, self.steps, self.labels, self.unset = [], [], {}, set()
        self.count, self.depot, self.block, self.selected = {}, None, None, 0

    def wrong(self, line, text):
        if (line, text) not in self.found:
            self.found.append((line, text))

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
            table[name] = n
        elif m := DEPOT.fullmatch(text):
            if self.depot or self.block:
                self.wrong(line, "more than one variable in .local")
            self.depot = m[1]
        elif words[1] == "param":
            name, kind = variable(words)
            if not self.block or self.block.called:
                self.wrong(line, "a .param variable outside of a call")
            elif name in self.block.types:
                self.wrong(line, f"{name} is declared twice")
            else:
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
        types = self.block.types if self.block else {}
        if name in (inputs := dict(self.f.params)):
            kind, reason = inputs[name], None if load else "st.param to an input"
        elif self.f.result and name == self.f.result[0]:
            kind, reason = self.f.result[1], "ld.param of the result" if load else None
        elif name in types:
            kind = types[name]
            fits = load == self.block.called == name.startswith("retval")
            reason = None if fits else "an access on the wrong side of the call"
            if not load:
                self.block.stored.add(name)
        else:
            self.wrong(line, f"the parameter {name} is not declared")
            return
        if reason:
            self.wrong(line, reason)
        if offset < 0 or offset + size > kind[0]:
            self.wrong(line, f"an access behind the end of {name}")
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
        args = m[3].split(" , ") if m[3] else []
        names = args + ([m[1]] if m[1] else [])
        if len(set(names)) < len(names) or set(names) != set(block.types):
            self.wrong(line, "a call with other parameters than its block declares")
        elif set(args) - block.stored:
            self.wrong(line, "a call with a parameter that has no value")
        elif m[2] not in self.types:
            self.wrong(line, f"a call of {m[2]}, which is not declared")
        elif self.types[m[2]] != (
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
        if self.block and self.block.types and (guard or words[0] in ("bra", *ENDS)):
            self.wrong(line, "a branch or a guard in the block of a call")
        if words[0] == "call":
            self.call(line, words)
            rest = []
        elif words[0] == "bra":
            if op not in ("bra", "bra.uni"):
                raise Unknown(f"unknown branch: {op}")
            self.steps.append(Step(line, guard, op, ["".join(rest)]))
            return
        operands = [operand(w) for w in split(rest)] if rest else []
        for o in operands:
            for r in registers(o):
                self.used(line, r)
            if o[0] == "place" and not -(2**31) <= o[2] < 2**31:
                self.wrong(line, "an offset of more than 32 bits")
        step = Step(line, guard, op, operands)
        if step.name in ("ld", "st"):
            m = ACCESS.fullmatch(op)
            place = operands[step.name == "ld"] if m and len(operands) == 2 else [None]
            if place[0] != "place" or op.startswith("st.global"):
                raise Unknown(f"unknown access: {' '.join(words)}")
            if m[2] == "param" and place[1][0] != "%":
                size = int(m[4]) // 8 * (2 if m[3] else 1)
                self.parameter(line, m[1] == "ld", place[1], place[2], size)
        self.steps.append(step)

    def text(self):
        for line, words in statements(self.f.tokens):
            if words == ["{"]:
                if self.block:
                    raise Unknown("a block in a block")
                self.block = Block()
            elif words == ["}"]:
                if self.block.types and not self.block.called:
                    self.wrong(line, "a block with parameters and no call")
                self.block = None
            elif words[1:] == [":"]:
                if self.block:
                    self.wrong(line, "a label in the block of a call")
                if words[0] in self.labels:
                    self.wrong(line, f"two labels {words[0]}")
                self.labels[words[0]] = len(self.steps)
            elif words[0] == ".":
                self.declare(line, words)
            else:
                self.instruction(line, words)

    # What the registers can hold on the paths to an instruction: a set for each.

    def effect(self, step, env, say):
        """Change `env` by one step. `say` gets what is wrong with it."""
        op, name, xs = step.op, step.name, step.operands
        if name == "bra" or not xs:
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
        if name in ("ld", "st"):
            m, place = ACCESS.fullmatch(op), xs[load]
            if not load:
                plain(
                    xs[1],
                    "goes to a parameter" if m[2] == "param" else "goes to memory",
                )
            if place[1][0] == "%":
                for t in tags(("register", place[1])):
                    if t == NOTHING:
                        continue
                    if m[2] == "param":
                        right = (
                            load and not m[3] and not place[2] and isinstance(t, tuple)
                        )
                        size = int(m[4]) // 8
                        right = right and self.f.params[t[1]][1][:2] == (size, size)
                    elif m[2]:
                        right = space(t) == (LOCAL if m[2] == "local" else TABLE)
                    else:
                        right = space(t) not in (LOCAL, TABLE)
                    if not right:
                        say(f"{op} through {SAID[space(t)]}")
            elif m[2] != "param":
                say(f"{op} of a name")
            if not load:
                return
        elif op == "mov.b64" and xs[1][0] == "name":
            x, params = xs[1][1], [p for p, _ in self.f.params]
            if x == self.depot:
                out = frozenset([LOCAL])
            elif x in params:
                out = frozenset([("param", params.index(x))])
            elif x in self.tables:
                out = frozenset([TABLE])
            else:
                say(f"the address of {x}, which is not declared")
        elif op == "mov.b64" and xs[0][0] == "register":
            out = tags(xs[1])
        elif name == "cvta":
            want, to = {
                "cvta.local.u64": (LOCAL, NEAR),
                "cvta.global.u64": (TABLE, FAR),
                "cvta.to.local.u64": (NEAR, LOCAL),
            }.get(op, (None, WORD))
            for t in tags(xs[1]) - UNSET:
                if space(t) != want:
                    say(f"{op} of {SAID[space(t)]}")
            out = frozenset([to])
        elif op in SUMS:
            out = A_WORD
            for i, x in enumerate(xs[1:], 1):
                if i not in SUMS[op]:
                    plain(x, "is used as a number")
                    continue
                pairs = [(space(a), space(b)) for a in out for b in tags(x)]
                for a, b in pairs:
                    if {a, b} & {LOCAL, TABLE} and not {a, b} & {WORD, NOTHING}:
                        say("the sum of two addresses")
                # the sum of two addresses is any word
                out = frozenset(
                    b if a == WORD else a if b in A_WORD | UNSET else WORD
                    for a, b in pairs
                )
        elif op == "selp.b64":
            out = tags(xs[1]) | tags(xs[2])
        else:
            for x in xs[1:]:
                if x[0] == "name":
                    say(f"{op} of a name")
                plain(x, "is used as a number")
        # a copy of a register that is not written is reported once, where it is read
        out = out - UNSET or A_WORD
        for r in registers(xs[0]):
            env[r] = out | env.get(r, UNSET) if step.guard else out

    def flow(self):
        steps, n = self.steps, len(self.steps)
        starts = {0, *self.labels.values()}
        starts |= {
            i + 1 for i, s in enumerate(steps) if s.name == "bra" or s.op in ENDS
        }

        def walk(start, env, say):
            """From `start` to the end of the block. The blocks that can be next."""
            i = start
            while i < n:
                step = steps[i]
                say(step, env)
                if step.name == "bra":
                    if step.operands[0] not in self.labels:
                        self.wrong(step.line, "a branch to no label")
                        return []
                    to = self.labels[step.operands[0]]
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
                        r: env.get(r, UNSET) | old.get(r, UNSET)
                        for r in env.keys() | old
                    }
                if new != old:
                    states[j] = dict(new)
                    if j not in todo:
                        heapq.heappush(todo, j)

        def last(step, env):
            read = [step.guard] if step.guard else []
            if step.name != "bra":
                sources = step.operands if step.name == "st" else step.operands[1:]
                read += [r for o in sources for r in registers(o)]
            self.unset |= {r for r in read if NOTHING in env.get(r, UNSET)}
            self.effect(step, env, lambda text: self.wrong(step.line, text))

        for i in sorted(states):
            walk(i, dict(states[i]), last)

    def run(self):
        try:
            self.text()
            if self.steps and not self.found:
                self.flow()
        except Unknown as e:
            self.wrong(self.f.line, str(e))
        for step in self.steps:
            if step.op.startswith("ld.param") and step.operands[1][1][0] == "%":
                self.selected += 1
        return self


def look(modules):
    """What modules that are linked together do against the rules, and how many functions,
    instructions and calls they have."""
    parts = [read(m) for m in modules]
    found, types, steps = [], {}, []
    for functions, others, _ in parts:
        for f in [*functions, *others]:
            if types.setdefault(f.name, f.type()) != f.type():
                found.append(f"{f.name}: declared with two types")
    names = [f.name for functions, _, _ in parts for f in functions]
    if len(names) != len(set(names)):
        found.append("the modules: two functions have one name")
    for functions, _, tables in parts:
        for f in functions:
            c = Check(f, types, tables).run()
            steps += c.steps
            found += [f"{f.name}, line {line}: {text}" for line, text in c.found]
            if c.found:
                continue
            if c.selected != SELECTED.get(f.name, 0):
                found.append(f"{f.name}: {c.selected} ld.param through a register")
            if c.unset != set(UNWRITTEN.get(f.name, [])):
                found.append(
                    f"{f.name}: some path has not written {' '.join(sorted(c.unset))}"
                )
    return found, (len(names), len(steps), sum(s.name == "call" for s in steps))


def without_cvta(modules):
    """How many `cvta` the modules have, and for how many the check sees a `mov` instead."""
    parts, count, seen_ = [read(m) for m in modules], 0, 0
    types = {f.name: f.type() for part in parts for f in [*part[0], *part[1]]}
    for functions, _, tables in parts:
        for f in functions:
            for i, (t, line) in enumerate(f.tokens):
                if t != "cvta":
                    continue
                end = next(
                    j for j in range(i, len(f.tokens)) if f.tokens[j][0][0] == "%"
                )
                other = Function(f.name, f.result, f.params, f.line)
                other.tokens = f.tokens[:i] + [(x, line) for x in ("mov", ".", "b64")]
                other.tokens += f.tokens[end:]
                count += 1
                seen_ += bool(Check(other, types, tables).run().found)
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
"""
A_CALL = "call.uni (retval0), g, (param0, param1);"
WRITTEN = "st.local.b64 \t[%rd5], %rd3;"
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
        ["the sum of two addresses", "cvta.to.local.u64 of a word"],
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
        "cvta.local.u64 of an address in .global",
    ),
    (
        "ld.param through a register",
        "ld.param.b64 \t%rd1, [f_param_0]",
        "mov.b64 \t%rd1, f_param_0;\n\tld.param.b64 \t%rd1, [%rd1]",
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
        "an access behind the end of f_param_0",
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
        "a label in the block of a call",
    ),
    (
        "a guard for a call",
        A_CALL,
        "@%p1 " + A_CALL,
        "a branch or a guard in the block of a call",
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
        "[%rd1+8]",
        "[%rd1+8589934592]",
        "an offset of more than 32 bits",
    ),
    (
        "a register that one path does not write",
        "[func_retval0], %rd2",
        "[func_retval0], %rd6",
        "some path has not written %rd6",
    ),
]


def seen():
    """How many wrong texts the rules refuse, each for its own reason. Ends at the first other one."""
    if found := look([RIGHT])[0]:
        raise SystemExit(f"the check refuses a right module: {found}")
    for name, old, new, reasons in WRONG:
        if RIGHT.count(old) != 1:
            raise SystemExit(f"the planted defect has no single place: {name}")
        found = {f.split(": ", 1)[1] for f in look([RIGHT.replace(old, new)])[0]}
        if found != ({reasons} if isinstance(reasons, str) else set(reasons)):
            raise SystemExit(f"the check of the rules says of {name}: {sorted(found)}")
    return len(WRONG)
