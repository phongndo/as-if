"""Make the tables of docs/lightgbm-predict.md from the output of its screens. They are no evidence."""

import json
import re
from collections import defaultdict
from pathlib import Path
from statistics import median

from pages import says

RECORD = Path(__file__).with_name("evidence") / "lightgbm-screens.json"
WORK, LONGEST = 4800, 5000  # the limit of rows times trees; the rows of California
NAMES = {"covtype": "Cover types", "california": "California housing"}
CELLS = [(table, n) for table in NAMES for n in (1, 8)]
MODELS = {
    "cov100x31": "100 trees, 31 leaves",
    "cal300x31": "300 trees, 31 leaves",
    "cov100x255": "100 trees, 255 leaves",
    "syn500x63": "500 trees, 63 leaves",
}


def last_run(lines):
    """The gains where the new walk runs, and how often the patch and the copies lose where it does not."""
    cells = defaultdict(lambda: defaultdict(list))
    for line in lines:
        table, trees, each, threads, asked, _, _, place, new, speed, *_ = line.split()
        if table == "california" and int(each) * int(threads) > LONGEST:
            continue  # the calls read past the end of the table
        cell = int(trees), int(each), table, int(threads)
        cells[cell][new.split("-")[0], place, asked].append(float(speed))
    for trees, each in sorted({c[:2] for c in cells if c[0] * c[1] >= WORK}):
        row = []
        for where in CELLS:
            some = [s for k, s in cells[trees, each, *where].items() if k[0] == "pass"]
            row.append(f"{min(map(median, some)):.2f}" if some else "void")
        yield f"| {trees} | {each} | {' | '.join(row)} |"
    for (trees, each, table, threads), speeds in cells.items():
        if speeds and trees * each < WORK:
            lost = {"pass": 0, "twin": 0}
            for (new, *_), some in speeds.items():
                lost[new] += sum(x < 0.95 for x in some)
            if any(lost.values()):
                yield f"| {NAMES[table]}, {trees} trees, {each} rows, {threads} threads | {lost['pass']} of 12 | {lost['twin']} of 12 |"


def compilers(output):
    seconds, first = {}, {}
    for line in output["trees-1-lleaves.log"]:
        model, form, _, _, spent, *_ = line.split()
        seconds[model, form] = float(spent)
    for line in output["trees-24-lleaves.log"]:
        if line.startswith("# "):
            arm = line.split()[1]
        elif m := re.match(r"(\S+) +rows  20000 (.*)", line):
            tools = re.findall(r"(LightGBM|def|one) +([\d.]+) ms", m[2])
            first.setdefault((arm, m[1]), {name: float(ms) for name, ms in tools})
    for model, name in MODELS.items():
        now = first["arm5", model]
        row = f"| {name} | {first['stock', model]['LightGBM']:.1f} ms | {now['LightGBM']:.1f} ms |"
        for form in ("one", "def"):
            if form not in now:
                row += " not finished | | |"
                continue
            spent, saved = seconds[model, form], now["LightGBM"] - now[form]
            pays = f"{spent / saved * 20:.0f} million rows" if saved > 0 else "never"
            row += f" {now[form]:.1f} ms | {spent:.1f} s | {pays} |"
        yield row


def main():
    screens = json.loads(RECORD.read_text())["screens"]
    found = [
        *last_run(screens["last run"]["output"]["runs"]),
        *compilers(screens["compilers"]["output"]),
    ]
    says("docs/lightgbm-predict.md", found)
    print("\n".join(found))


if __name__ == "__main__":
    main()
