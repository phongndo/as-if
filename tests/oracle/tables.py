"""Check stored results and compare to a build with all hard table lookups disabled."""

import re
import subprocess
import sys
from pathlib import Path

from cases import SOURCE, corrections


def disable_tables():
    source = SOURCE.read_text()
    # Only disable dictionary matches, leaving all arithmetic and guards in place.
    modified, count = re.subn(
        r"== ASIF_HARD_(\w+)\[_hi\]\[0\]", r"== ASIF_HARD_\1[_hi][0] && 0", source
    )
    if count != source.count("static const uint32_t ASIF_HARD_"):
        raise ValueError(f"unexpected number of dictionary tests: {count}")
    Path("build/no-tables.h").write_text(modified)


def audit():
    entries = list(corrections(SOURCE.read_text()))
    data = "".join(f"{name} {x:08x}\n" for name, x, _ in entries)
    unchanged = 0
    for binary in ("build/oracle", "build/oracle-no-tables"):
        result = subprocess.run(
            [binary, "--dump"], input=data, text=True, capture_output=True, check=False
        )
        if result.returncode not in (0, 1):
            raise RuntimeError(result.stderr)
        lines = result.stdout.splitlines()
        if not lines or not lines[-1].startswith(f"checked={len(entries)} "):
            raise ValueError("missing summary")
        for (name, x, output), line in zip(entries, lines[:-1], strict=True):
            fn, key, got, want, _, status = line.split()
            if (fn, key, want) != (
                name,
                f"{x:08x}",
                f"want={output:08x}",
            ) or status == "unresolved":
                raise ValueError(f"{line} stored={output:08x}")
            if binary == "build/oracle" and got != f"got={output:08x}":
                raise ValueError(f"stored correction not returned: {line}")
            if binary != "build/oracle" and status == "match":
                print(f"unchanged {name} {key}")
                unchanged += 1
    print(f"verified={len(entries)} unchanged_without_tables={unchanged}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--generate"]:
        disable_tables()
    else:
        audit()
