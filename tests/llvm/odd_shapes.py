"""Generate separate memory-ABI callers for the reflected FMA functions."""

import argparse
from pathlib import Path

from odd import TYPES, declined, fixture


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bfone", action="store_true")
    one = parser.parse_args().bfone
    prefix = "bfone" if one else "odd"
    ir, c, tests = ['target triple = "x86_64-unknown-linux-gnu"'], [], []
    for t in ("bfloat",) if one else TYPES:
        for n in (0, *range(1, 17), 32, 64):
            ty = f"<{n} x {t}>" if n else t
            for defined in (False, True):
                if declined(t, n, defined):
                    continue
                name, _ = fixture(t, n, defined)
                ir.append(f"""declare {ty} @{name}({ty}, {ty}, {ty})
define void @call_{name}(ptr %a, ptr %b, ptr %c, ptr %d) {{
  %x = load {ty}, ptr %a, align 2
  %y = load {ty}, ptr %b, align 2
  %z = load {ty}, ptr %c, align 2
  %r = call {ty} @{name}({ty} %x, {ty} %y, {ty} %z)
  store {ty} %r, ptr %d, align 2
  ret void
}}""")
                c.append(f"extern shape_fn call_{name};")
                tests.append(
                    f'    {{"{name}", call_{name}, {int(t == "bfloat")}, {n or 1}}},'
                )
    Path(f"build/{prefix}-call.ll").write_text("\n".join(ir) + "\n")
    Path(f"build/{prefix}-shapes.h").write_text(
        "\n".join([*c, "static const struct shape shapes[] = {", *tests, "};", ""])
    )


if __name__ == "__main__":
    main()
