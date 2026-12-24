"""How the functions of an image are called: the registers of the arguments and results, and the
stack. tools/image64.py runs this for its commands `boundary` and `calls`.

`boundary` asks Clang for the registers. For each function of boundary.h it compiles a probe with the
same declaration and the flags of the image. The probe stores each argument to a volatile object of
its own and loads its result from such objects, so the assembly shows which register has which part.
The signature and the convention in the LLVM IR of the probe have to be those of library.c. Only the
lists of registers that a function keeps are written here by hand, from the documents of the ABI.

`calls` writes AsIf/<ISA>/Calls64.lean, one `Call` for each function. The frame is the largest depth
of the stack below the address at entry, with all callees. No proof relies on this program: a wrong
register, tag or frame makes a proof fail.
"""

import re
import tempfile
from pathlib import Path

import image64

# The bits of each type that a function may use.
SIZES = {
    "uint64_t": 64, "asif_m64_size": 64, "uint32_t": 32, "int": 32, "double": 64, "float": 32,
}  # fmt: skip
WIDE = ("unsigned __int128", "asif_m64_u128")

GENERAL = ("rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi")
NAMES = {}
for number, register in enumerate(GENERAL):
    NAMES |= {register: number, "e" + register[1:]: number}
for number in range(8, 16):
    NAMES |= {f"r{number}": number, f"r{number}d": number}

# In the numbers of AsIf/X86/MicroRegs.lean and AsIf/AArch64/Micro.lean.
C_X86 = [3, 4, 5, 12, 13, 14, 15]
C_ARM64 = [*range(19, 30), 31, *range(48, 64, 2)]
KEPT = {
    ("x86", "C"): C_X86,
    ("x86", "swiftcall"): C_X86,
    ("x86", "preserve_none"): [4, 5],
    # Also the low halves of ymm8 to ymm15.
    ("x86", "regcall"): C_X86 + [16 + 4 * i + j for i in range(8, 16) for j in (0, 1)],
    ("arm64", "C"): C_ARM64,
    ("arm64", "swiftcall"): C_ARM64,
}  # fmt: skip
CONVENTIONS = {
    "swiftcc": "swiftcall",
    "preserve_nonecc": "preserve_none",
    "x86_regcallcc": "regcall",
}

# Arguments of type double or float whose bits count, by function: the register has to hold the same
# bits as the argument, also for a NaN. All arguments of public functions are such ones, but for
# those of fmaf. The others only go into arithmetic, and any NaN is the same as another one.
BITS = {
    "asif_m64_atan2_slow": ("b", "a"),
    "asif_m64_log1p_dd": ("x",),
    "asif_m64_log1p_guess": ("x",),
    "asif_m64_log_dd": ("s.hi",),
    "asif_m64_log_exact": ("hi", "lo"),
    "asif_m64_power_hard": ("y",),
    "asif_m64_power_near": ("y",),
    "asif_m64_power_round": ("y",),
    "asif_m64_sinpi_near": ("g",),
    "asif_m64_tanpi_near": ("g",),
    "asif_bessel_payne_hanek_regs": ("x",),
    "asif_digamma_ge1_df": ("x.hi",),
    "asif_digamma_pos_df": ("x.hi",),
    "asif_e1_le_df": ("x",),
    "asif_erfcinv_guess": ("mq",),
    "asif_erfcinv_tail_df": ("mq",),
    "asif_lgamma_log_df_pos": ("x.hi",),
    "asif_lgamma_pos_df": ("y.hi",),
    "asif_log_df": ("y.hi",),
    "asif_mc_dawson_tail": ("q",),
    "asif_mc_e1e_tail": ("q",),
    "asif_mc_log2_df": ("y.hi",),
    "asif_mc_payne_hanek_regs": ("x",),
    "asif_mc_scale_df_pow2": ("v.hi", "v.lo"),
    "asif_mc_trig_reduce_regs": ("x",),
    "asif_mc_trigamma_tail": ("q",),
}
NO_BITS = ("as_if_fmaf_cr",)

# What a `Call` does not say.
MEMORY = {
    "as_if_sincosf_cr": "OPEN: it writes 4 bytes at `out_s` and 4 bytes at `out_c`, which are "
    "results that no `Call` can give, so `Exit.returns` is false",
    "asif_bessel_eval_df_poly": "It reads `n` words of 32 bits from `hi` on and from `lo` on",
    "asif_ibessel_eval_df": "It reads `deg + 1` words of 32 bits from `hi` on and from `lo` on",
    "asif_dawsn_eval_df_poly": "It reads `deg + 1` pairs of words of 32 bits from `c` on",
}

# The binary32 functions with a loop that the executor does not run to its end: more than 1000
# instructions, or too many paths. It accepts the tags and the frame on the paths that do end.
LOOPS = {
    "x86": (
        "as_if_erfcf_cr",
        "as_if_erfcxf_cr",
        "as_if_erff_cr",
        "as_if_geluf_cr",
        "as_if_lambert_w0f_cr",
        "as_if_normcdff_cr",
        "asif_bessel_eval_df_poly",
        "asif_dawsn_eval_df_poly",
        "asif_e1e_gt_df",
        "asif_eval_erf_pos_df",
        "asif_eval_erfcx_pos_df",
        "asif_ibessel_eval_df",
        "asif_lgamma_2_div_t",
        "asif_lgamma_pos_df",
        "asif_tgamma_25_df",
        "asif_tgamma_pos_df_regs",
        "asif_trigamma_ge1_df",
    ),
    "arm64": (
        "as_if_lambert_w0f_cr",
        "asif_bessel_eval_df_poly",
        "asif_dawsn_eval_df_poly",
        "asif_e1e_gt_df",
        "asif_ibessel_eval_df",
        "asif_lgamma_pos_df",
        "asif_tgamma_pos_df_regs",
        "asif_trigamma_ge1_df",
    ),
}

# Tags that the code alone does not give.
OPEN = {
    name: "OPEN: `c` comes from a double, so `word` needs a proof that this is no NaN"
    for name in ("asif_m64_dd_near", "asif_m64_sine_round")
}

# Assumed, not measured: calloc and free change at most these bytes below their stack pointer. This
# is `importFrame` in AsIf/Machine/Heap.lean. A contract ends where abort starts.
IMPORTS = {"calloc": 65536, "free": 65536, "abort": 0}


def register_of(arch, text):
    if arch == "x86":
        vector = re.fullmatch(r"%xmm(\d+)", text)
        return 16 + 4 * int(vector[1]) if vector else NAMES[text[1:]]
    kind, number = image64.sure(re.fullmatch(r"([wxsd])(\d+)", text)).groups()
    return int(number) + (0 if kind in "wx" else 32 + int(number))


def plain(text):
    """C code without comments."""
    return re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)


def structs_of(text):
    """The parts of each struct, as pairs of a type and a name."""
    found = {}
    for body, name in re.findall(r"typedef struct(?: \w+)? \{([^}]*)\} (\w+);", text):
        found[name] = []
        for field in re.findall(r"[^;]+(?=;)", body):
            words = re.match(r"\s*((?:unsigned )?\w+) (.*)", field, re.DOTALL)
            kind, names = image64.sure(words).groups()
            found[name] += [(kind, part.strip()) for part in names.split(",")]
    return found


def leaves(structs, kind, name):
    """The parts of a value that are numbers or pointers: type, name, C expression and size."""
    kind = re.sub(r" ?\* ?", "*", " ".join(kind.split()))
    if kind.endswith("*") or "(*)" in kind:
        return [(kind, name, f"(uint64_t){name}", 64)]
    if kind in SIZES:
        return [(kind, name, name, SIZES[kind])]
    if kind in WIDE:
        return [
            ("uint64_t", f"{name}#low", f"(uint64_t){name}", 64),
            ("uint64_t", f"{name}#high", f"(uint64_t)({name} >> 64)", 64),
        ]
    return [
        leaf
        for part, field in structs[kind]
        for leaf in leaves(structs, part, f"{name}.{field}")
    ]


def declarations(target):
    """The functions of the image in C: the type of the result, the name and the arguments."""
    text = plain((image64.ROOT / target.source / "boundary.h").read_text())
    found = re.findall(
        r"^ASIF_\w+_(?:STEP|MANY|TIE|PUBLIC)\s+([^;(]*?)\s*\b(\w+)\(([^;]*?)\)(?: ASIF_\w+_NAME\(\w+\))?;",
        text,
        re.MULTILINE,
    )
    if "__udivti3" in target.own:
        wide = "asif_m64_u128"
        found += [(wide, name, f"{wide} a, {wide} d") for name in target.own]
    return [(" ".join(kind.split()), name, words) for kind, name, words in found]


def parameters(words):
    for word in words.split(","):
        word = " ".join(word.split())
        table = re.match(r"(.*)\(\*(\w+)\)(\[\d+\])$", word)
        if table:
            yield f"{table[1].strip()}(*){table[3]}", table[2]
        elif word != "void":
            yield image64.sure(re.match(r"(.*[ *])(\w+)$", word)).groups()


def signatures(text):
    """The convention and the types of the arguments and results of each function in LLVM IR."""
    found = {}
    for line in text.splitlines():
        match = re.match(r"define (.*?)@(\w+)\((.*)\) (?:local_)?unnamed_addr", line)
        if not match:
            continue
        kinds = [
            image64.sure(re.match(r"\[[^]]*\]|\S+", word))[0]
            for word in image64.operands_of(match[3])
            if word
        ]
        result = re.search(r"(\{[^}]*\}|\[[^]]*\]|[\w]+) $", match[1])
        result = image64.sure(result)[1]
        convention = next(
            (name for key, name in CONVENTIONS.items() if key in match[1].split()), "C"
        )
        found[match[2]] = convention, result, kinds
    return found


def probe(structs, own, rows):
    """The C file with one probe for each function."""
    lines = ["#include <stddef.h>", "#include <stdint.h>", '#include "boundary.h"']
    lines.append("typedef unsigned __int128 asif_m64_u128;")
    for name, parts in structs.items():
        if name not in own:
            fields = " ".join(f"{kind} {part};" for kind, part in parts)
            lines.append(f"struct {name} {{ {fields} }};")
    for i, (kind, name, words, arguments, results) in enumerate(rows):
        for letter, group in (("a", arguments), ("r", results)):
            for k, (part, _, _, _) in enumerate(group):
                part = "uint64_t" if "*" in part else part
                lines.append(f"volatile {part} {letter}_{i}_{k};")
        body = [f"a_{i}_{k} = {part[2]};" for k, part in enumerate(arguments)]
        if results:
            body.append(f"{kind} result;")
            if kind in WIDE:
                body.append(f"result = r_{i}_0; result |= ({kind})r_{i}_1 << 64;")
            else:
                for k, (part, place, _, _) in enumerate(results):
                    cast = f"({part})" if "*" in part else ""
                    body.append(f"{place} = {cast}r_{i}_{k};")
            body.append("return result;")
        lines.append(f"{kind} {name}({words}) {{ {' '.join(body)} }}")
    return "\n".join(lines) + "\n"


def bodies(text, arch, names):
    """The instructions of each probe in the assembly."""
    found, body = {}, None
    comment = r"\s+# " if arch == "x86" else r"\s+;"
    prefix = "" if arch == "x86" else "_"
    labels = {prefix + name: name for name in names}
    for line in text.splitlines():
        # On arm64 a name with L is a place inside of a function.
        label = re.match(r"(?!L)(\w+):", line)
        code = re.match(r"\t([a-z]\S*)\t?(.*)$", line)
        if label:
            body = found.setdefault(labels.get(label[1], label[1]), [])
        elif code and body is not None:
            words = re.split(comment, code[2])[0].strip()
            body.append((code[1], image64.operands_of(words) if words else []))
    return found


def places(arch, name, i, body):
    """Where a probe has each part: the register and the first bit, by the kind and the number."""
    found, holds = {}, {}
    for mnemonic, operands in body:
        words = ", ".join(operands)
        part = re.search(rf"\b_?([ar])_{i}_(\d+)\b", words)
        if mnemonic in ("retq", "ret") or mnemonic == "adrp":
            continue
        if arch == "x86":
            first, last = operands[0], operands[-1]
            stores = part and mnemonic.lstrip("v").startswith("mov") and "(" in last
            loads = part and not stores and mnemonic.lstrip("v").startswith("mov")
            register = first if stores else last
        else:
            stores, loads = part and mnemonic == "str", part and mnemonic == "ldr"
            register = operands[0]
        if part and stores and part[1] == "a":
            found["a", int(part[2])] = register_of(arch, register), 0
        elif part and loads and part[1] == "r":
            holds[register_of(arch, register)] = [(int(part[2]), 0)]
        elif (mnemonic, operands[0]) == ("shlq", "$32"):
            register = register_of(arch, operands[1])
            holds[register] = [(k, at + 32) for k, at in holds[register]]
        elif mnemonic == "orq":
            source, register = (register_of(arch, word) for word in operands)
            holds[register] += holds.pop(source)
        elif mnemonic == "orr" and operands[3:] == ["lsl #32"]:
            register, low, high = (register_of(arch, word) for word in operands[:3])
            both = holds.pop(low) + [(k, at + 32) for k, at in holds.pop(high)]
            holds[register] = both
        else:
            raise SystemExit(f"the probe of {name} on {arch} has {mnemonic} {words}")
    for register, parts in holds.items():
        for k, at in parts:
            found["r", k] = register, at
    return found


def boundary(target):
    """For each function the convention, the arguments, the results and the kept registers. An
    argument or result is its name, its C type, the register, the first bit and the size."""
    arch, root = target.arch, image64.ROOT
    own = structs_of(plain((root / target.source / "boundary.h").read_text()))
    text = "".join(plain(path.read_text()) for path in image64.headers(target))
    structs = structs_of(text) | own
    rows = []
    for kind, name, words in declarations(target):
        arguments = [
            leaf for pair in parameters(words) for leaf in leaves(structs, *pair)
        ]
        results = [] if kind == "void" else leaves(structs, kind, "result")
        rows.append((kind, name, words, arguments, results))
    # A struct without a tag in the header has the one of boundary.h.
    header = (root / target.source / "boundary.h").read_text()
    tags = dict(re.findall(r"^typedef struct (\w+) (\w+);", header, re.MULTILINE))
    known = {tag: structs[name] for tag, name in tags.items() if name in structs}
    with tempfile.TemporaryDirectory() as scratch:
        source = Path(scratch) / "probe.c"
        source.write_text(probe(known, own, rows))
        command = [image64.compiler(), *target.flags, "-w", "-S", "-o", "-"]
        library = target.source / "library.c"
        options = {"cwd": root, "env": image64.clean()}
        with_probe = [*command, f"-I{root / target.source}", source]
        assembly = image64.run(with_probe, **options)
        probed = signatures(image64.run([*with_probe, "-emit-llvm"], **options))
        real = signatures(image64.run([*command, library, "-emit-llvm"], **options))
    code, table = bodies(assembly, arch, [row[1] for row in rows]), []
    for i, (_, name, _, arguments, results) in enumerate(rows):
        if probed[name] != real[name]:
            raise SystemExit(
                f"{name}: {probed[name]} in the probe and not {real[name]}"
            )
        where = places(arch, name, i, code[name])
        if len(where) != len(arguments) + len(results):
            raise SystemExit(f"{name}: a part is not in a register: {code[name]}")
        parts = [
            [
                (part, kind, *where[letter, k], size)
                for k, (kind, part, _, size) in group
            ]
            for letter, group in (
                ("a", enumerate(arguments)),
                ("r", enumerate(results)),
            )
        ]
        parts[1] = [(part.removeprefix("result."), *rest) for part, *rest in parts[1]]
        convention = real[name][0]
        table.append((name, convention, *parts, KEPT[arch, convention]))
    return table


def written(table, arch):
    """The table as text."""
    lines = []
    for name, convention, arguments, results, kept in table:
        groups = [
            "; ".join(":".join(map(str, part)) for part in group) or "-"
            for group in (arguments, results)
        ]
        lines.append(
            "\t".join([arch, name, convention, *groups, " ".join(map(str, kept))])
        )
    return "\n".join(lines) + "\n"


# The stack.


def change(arch, mnemonic, operands):
    """By how many bytes an instruction moves the stack pointer down."""
    if arch == "x86":
        if mnemonic in ("pushq", "popq"):
            return 8 if mnemonic == "pushq" else -8
        words = re.fullmatch(r"\$(-?0x[0-9a-f]+), %rsp", operands)
        if mnemonic in ("subq", "addq") and words:
            return int(words[1], 16) * (1 if mnemonic == "subq" else -1)
        words = re.fullmatch(r"(-?0x[0-9a-f]+)\(%rsp\), %rsp", operands)
        if mnemonic == "leaq" and words:
            return -int(words[1], 16)
        if operands.endswith(", %rsp") and not mnemonic.startswith(("cmp", "test")):
            raise SystemExit(f"cannot follow the stack: {mnemonic} {operands}")
        return 0
    words = re.fullmatch(r"sp, sp, #(0x[0-9a-f]+)", operands)
    if mnemonic in ("sub", "add") and words:
        return int(words[1], 16) * (1 if mnemonic == "sub" else -1)
    words = re.search(r"\[sp(?:, #(-?0x[0-9a-f]+)\]!|\], #(-?0x[0-9a-f]+))$", operands)
    if words:
        return -int(words[1] or words[2], 16)
    if operands.startswith("sp,") or "[sp, #-" in operands:
        raise SystemExit(f"cannot follow the stack: {mnemonic} {operands}")
    return 0


def frames(image):
    """For each function the bytes that it uses below the stack pointer at its entry, with those of
    its callees, and the imports that it reaches."""
    arch = image.target.arch
    code, _ = image64.disassemble(image)
    names = {start: name for name, (start, _) in image.functions.items()}
    slots, found = image.relocated, {}
    comment = r"\s+(?:# |<)" if arch == "x86" else r"\s+(?:;|<)"

    def measure(name):
        if name in found:
            return found[name]
        body = code[name]
        index = {entry[0]: i for i, entry in enumerate(body)}
        depths, most, reached, todo = {}, 0, set(), [(0, 0)]
        while todo:
            i, depth = todo.pop()
            if i in depths:
                if depths[i] != depth:
                    raise SystemExit(
                        f"{name}: two depths of the stack at {body[i][0]:#x}"
                    )
                continue
            depths[i] = depth
            _, _, mnemonic, operands = body[i]
            operands = re.split(comment, operands)[0].strip()
            depth += change(arch, mnemonic, operands)
            most = max(most, depth)
            place = re.search(r"\b0x([0-9a-f]+)$", operands)
            jump = re.match(r"j|b$|b\.|cbn?z|tbn?z", mnemonic)
            if mnemonic in ("callq", "bl", "blr"):
                below = depth + (8 if arch == "x86" else 0)
                if mnemonic == "blr" or "(%rip)" in operands:
                    # On arm64 the instructions before the call read the slot.
                    slot = next(
                        slots[at]
                        for entry in reversed(body[: i + 1])
                        for at, _ in image64.reads(image, [entry])
                        if at in slots
                    )
                    most = max(most, below + IMPORTS[slot])
                    reached.add(slot)
                else:
                    more, imports = measure(names[int(image64.sure(place)[1], 16)])
                    most, reached = max(most, below + more), reached | imports
            if mnemonic in ("retq", "ret"):
                if depth:
                    raise SystemExit(f"{name} returns with {depth} bytes on the stack")
                continue
            if jump:
                todo.append((index[int(image64.sure(place)[1], 16)], depth))
            if mnemonic not in ("jmp", "b") and i + 1 < len(body):
                todo.append((i + 1, depth))
        found[name] = most, reached
        return found[name]

    for name in image.functions:
        measure(name)
    return found


# The Lean file.


def tag(name, part, kind):
    """The relation of a register to an argument or result."""
    if kind not in ("double", "float"):
        return "half" if SIZES.get(kind) == 32 else "word"
    public = name.startswith("as_if_") and name not in NO_BITS and part != "result"
    if public or part in BITS.get(name, ()):
        return "word" if kind == "double" else "half"
    return "d" if kind == "double" else "s"


def calls(image, table):
    """The text of Calls64.lean."""
    target = image.target
    machine = "X64" if target.arch == "x86" else "A64"
    space = target.space.replace(".Image", ".Calls")
    pointer = 4 if target.arch == "x86" else 31
    usual = [r for r in KEPT[target.arch, "C"] if r != pointer]
    depth = frames(image)
    lines = ["import AsIf.Machine.Config"]
    if target.width != 64:
        lines.append(f"import {target.space}")
    lines += [
        "",
        "/-! Written by `tools/image64.py calls` from the library and from what Clang does with the",
        f"declarations in `{target.source}/boundary.h`. Do not edit: the tags are in",
        "`tools/image64_calls.py`, and a proof can use `{ f with args := .. }`.",
        "",
        f"The registers and the stack of each function of the image for {target.title}. An argument of",
        "type double or float has the tag `word` or `half` if its bits count, and else `d` or `s`. The",
    ]
    if target.imports:
        lines += [
            "frame has all callees in it. ASSUMED, not measured: `calloc` and `free` use at most 65536 bytes",
            "of the stack, which is `importFrame`, and `abort` counts as 0. -/",
        ]
    else:
        first, last = (16, 79) if target.arch == "x86" else (32, 95)
        lines += [
            "frame has all callees in it.",
            "",
            f"The tags are for a `Cfg` whose `float` holds for the registers {first} to {last}. Without it a",
            "function that stores the low half of such a register has to know that it is no NaN. -/",
        ]
    lines += [
        "",
        f"namespace {space}",
        "",
        "open AsIf.Machine AsIf.Machine.Sym",
    ]
    for name, convention, arguments, results, kept in table:
        words, merged = [], {}
        for part, kind, register, _, _ in arguments:
            words.append(f"({register}, .{tag(name, part, kind)})")
        for part, kind, register, first, size in results:
            merged.setdefault(register, []).append((part, kind, first, size))
        values = []
        for register, parts in merged.items():
            # Two parts in one register are one value of 64 bits.
            kind = tag(name, "result", parts[0][1]) if len(parts) == 1 else "word"
            values.append(f"({register}, .{kind}, {sum(size for *_, size in parts)})")
        frame, imports = depth[name]
        text = f"`{name}({', '.join(part for part, *_ in arguments)})`"
        joined = [parts for parts in merged.values() if len(parts) > 1]
        for parts in joined:
            text += (
                ". One result is `"
                + " + ".join(
                    part + (f" * 2^{first}" if first else "")
                    for part, _, first, _ in parts
                )
                + "`"
            )
        if imports:
            text += f". Reaches {', '.join(sorted(imports))}"
        if name in MEMORY:
            text += f". {MEMORY[name]}"
        if name in LOOPS[target.arch]:
            text += ". OPEN: a loop, so only a part of the paths is tested"
        if name in OPEN:
            text += f". {OPEN[name]}"
        call = [
            f"{machine}.call Image{target.width}.{name}.offset",
            f"[{', '.join(words)}]",
            f"[{', '.join(values)}]",
            str(frame),
        ]
        keep = [register for register in kept if register != pointer]
        if keep != usual:
            call[0] = "{ " + call[0]
            call[-1] += f" with keep := {keep} }}"
        lines += ["", *wrapped(f"/-- {text}. -/", ""), f"abbrev {name} : Call :="]
        lines += wrapped(" ".join(call), "  ")
    return "\n".join([*lines, "", f"end {space}", ""])


def wrapped(text, indent):
    """Lines of at most 100 characters, with each pair or triple on one line."""
    lines, line = [], indent
    for word in re.findall(r"(?:\([^()]*\)|[^ ()])+", text):
        if len(line) + len(word) + 1 > 100:
            lines.append(line.rstrip())
            line = indent + ("  " if indent else "")
        line += word + " "
    return [*lines, line.rstrip()]
