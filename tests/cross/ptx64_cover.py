"""Count how often each block of a PTX module runs.

`instrument` puts one counter at the start of each block of Clang's text and changes nothing else.
Clang marks a block with a label `$L__BB...:` or, if only the code before it leads there, with a
comment `// %bb.N:`. The counted module has to give the same results as the tracked one.
"""

import re

BLOCK = re.compile(r"^(?:\$L__(BB\d+_\d+):|// %(bb\.\d+):)", re.MULTILINE)
HEAD = re.compile(r"^(?:\.weak |\.visible )?\.func .*?^\{", re.MULTILINE | re.DOTALL)


def instrument(text):
    """The text with counters, and the function and the name of the block of each counter."""
    starts = [(m.start(), m[0]) for m in HEAD.finditer(text)]
    names = []

    def owner(place):
        head = [t for s, t in starts if s < place][-1]
        return re.search(
            r"\) (\w+) ?\(|\.func (\w+) ?\(|\) (\w+)\n|\.func (\w+)\n", head
        )

    out, last = [], 0
    for m in BLOCK.finditer(text):
        name = next(g for g in owner(m.start()).groups() if g)
        end = text.index("\n", m.end()) + 1
        out += [
            text[last:end],
            f"\tred.global.add.u64 [asif_cover+{8 * len(names)}], 1;\n",
        ]
        last = end
        names.append((name, m[1] or m[2]))
    out.append(text[last:])
    line = ".address_size 64\n"
    counter = f"{line}\n.visible .global .align 8 .u64 asif_cover[{len(names)}];\n"
    result = "".join(out)
    if result.count(line) != 1:
        raise ValueError("no single line to put the counters after")
    return result.replace(line, counter), names
