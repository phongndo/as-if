"""Check that relative Markdown links and heading anchors in tracked files resolve."""

import re
import subprocess
import sys
from collections import Counter
from functools import cache
from pathlib import Path
from urllib.parse import unquote

FENCE = re.compile(r"^(```|~~~).*?^\1", re.MULTILINE | re.DOTALL)
CODE = re.compile(r"`[^`\n]*`")
LINK = re.compile(r"\]\(\s*<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\s*\)")
HEADING = re.compile(r"^#{1,6}\s+(.+?)\s*#*$", re.MULTILINE)


@cache
def anchors(path):
    """GitHub's slug: drop markup and punctuation, hyphenate, number repeats."""
    text = FENCE.sub("", path.read_text())
    seen, result = Counter(), set(re.findall(r'<a (?:id|name)="([^"]+)"', text))
    for title in HEADING.findall(text):
        title = re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", title).lower()
        slug = re.sub(r"[^\w\- ]", "", title).strip().replace(" ", "-")
        result.add(f"{slug}-{seen[slug]}" if seen[slug] else slug)
        seen[slug] += 1
    return result


def problems(path):
    text = CODE.sub("", FENCE.sub("", path.read_text()))
    for link in LINK.findall(text):
        if re.match(r"[a-z]+:", link):
            continue
        name, _, anchor = unquote(link).partition("#")
        target = (path.parent / name) if name else path
        if not target.exists():
            yield link, "missing file"
        elif (
            anchor
            and target.suffix == ".md"
            and anchor not in anchors(target.resolve())
        ):
            yield link, "missing heading"


def main():
    names = (
        sys.argv[1:]
        or subprocess.check_output(["git", "ls-files", "*.md"], text=True).splitlines()
    )
    files = [Path(name) for name in names if Path(name).exists()]
    if not files:
        raise SystemExit("no Markdown files")
    bad = [(path, *item) for path in files for item in problems(path)]
    for path, link, why in bad:
        print(f"{path}: {link}: {why}")
    if bad:
        raise SystemExit(f"{len(bad)} broken links")
    print(f"links resolve in {len(files)} Markdown files")


if __name__ == "__main__":
    main()
