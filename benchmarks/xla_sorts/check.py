"""Check the changed passes of XLA over saved HLO, and write a record.

usage: check.py OUT unpack            programs, plans and arms of the archived sessions
       check.py OUT run RECORD.json.gz
OUT holds the programs of build.sh and the modules of inputs.py. The run needs NumPy
and JAX, on the CPU. CUB's call is evaluated as what it stands for, a stable sort
by an integer key. The steps:
  driver    opt-main prints what the passes inside of the JAX nightly print
  words     every changed module gives NumPy's words, with the limits and without
  control   the unchanged modules do so too
  arms      the arms of the archived sessions come out again, on a T4 and an L4
  jax       the patch for JAX, see jax_check.py
  decline   a declined module keeps its text and its serialized bytes
  ordinary  so does a module without a sort and a scatter
  defects   every planted defect fails the words or the decline rules
"""

import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE
LOG = OUT / "log"
sys.path[:0] = [str(OUT / "session"), str(HERE), str(HERE.parent)]
SESSIONS = {"session": "xla-sorts-main-t4", "session-l4": "xla-sorts-main-l4"}
SMALL = {"12", "17", "9x8", "14x8", "11x64"}  # sizes for the defects
LINE = r"^(\S+) changed=(\d) same_text=(\d) same_proto=(\d) verified=(\d)$"


def unpack():
    import xla_sorts_evidence as study

    for folder, session in SESSIONS.items():
        for name, data in study.load(session).items():
            files = study.unpack(data) if name == "arms.tar.gz" else {name: data}
            for path, content in files.items():
                to = OUT / folder / path
                to.parent.mkdir(parents=True, exist_ok=True)
                to.write_bytes(content)


def run(program, card, mode, passes, files):
    """{file: (changed, same text, same bytes, valid)} and the new texts."""
    LOG.mkdir(exist_ok=True)
    states, texts = {}, {}
    device = str(HERE / "cards" / f"{card}.txtpb")
    for start in range(0, len(files), 60):
        part = files[start : start + 60]
        pairs = [(str(f), str(LOG / f"{program}-{i}.hlo")) for i, f in enumerate(part)]
        for _, new in pairs:
            Path(new).unlink(missing_ok=True)
        command = [str(OUT / program), device, mode, passes, *sum(pairs, ())]
        done = subprocess.run(command, capture_output=True, text=True, check=False)
        if done.returncode in (2, 126, 127):  # it did not start or read its arguments
            raise SystemExit(f"{program}: {done.stderr}")
        found = {m[1]: m for m in re.finditer(LINE, done.stdout, re.MULTILINE)}
        for f, (old, new) in zip(part, pairs, strict=True):
            m = found.get(old)
            if m is None and len(part) > 1:  # a crash takes the rest with it
                state, text = run(program, card, mode, passes, [f])
                states |= state
                texts |= text
                continue
            states[f] = tuple(map(int, m.groups()[1:])) if m else (-1, 0, 0, 0)
            texts[f] = Path(new).read_text() if Path(new).exists() else ""
    return states, texts


def passes_for(path):
    return "scatter,sort" if path.name.startswith("rows") else "sort"


def split(path):
    case, _, size = path.name.split(".")[0].rpartition("-")
    return case, size


def inputs():
    def key(path):
        case, size = split(path)
        return case, [int(x) for x in size.split("x")]

    return sorted((OUT / "in").glob("*.in.hlo"), key=key)


def evaluate(text, args):
    import bench  # ty: ignore[import-not-found]
    import jax  # ty: ignore[import-not-found]
    import numpy as np  # ty: ignore[import-not-found]

    function, _ = bench.program(text, jax.devices("cpu")[0])
    return [np.asarray(a) for a in function([jax.device_put(a) for a in args])]


def expected(case, size):
    """Inputs, and NumPy's words in the order of a CPU, which flushes subnormals."""
    import bench  # ty: ignore[import-not-found]
    import numpy as np  # ty: ignore[import-not-found]

    if not case.startswith("cube"):
        args, words = bench.data(case, size)
        return args, words["cpu"]
    side = 1 << int(size) // 3
    args, words = bench.data("major" + case[4:], f"{int(size) // 3}x{side * side}")
    return [np.reshape(a, (side,) * 3) for a in args], [
        np.reshape(w, (side,) * 3) for w in words["cpu"]
    ]


def same(one, two):
    return len(one) == len(two) and all(
        a.dtype == b.dtype and a.shape == b.shape and a.tobytes() == b.tobytes()
        for a, b in zip(one, two, strict=True)
    )


def words(program, files, modes=("auto", "always")):
    """Rows of (case, size, mode, changed, radix sorts, other sorts, verdict)."""
    import bench  # ty: ignore[import-not-found]

    rows, known = [], {}
    for mode in modes:
        for passes in ("sort", "scatter,sort"):
            part = [f for f in files if passes_for(f) == passes]
            states, texts = run(program, "t4", mode, passes, part)
            alone = [f for f in part if split(f)[0] == "rowsD1"]
            # Main sorts single updates without stability, so NumPy has no say there.
            mains = run("opt-main", "t4", mode, passes, alone)[1]
            for f in part:
                text, (case, size) = texts[f], split(f)
                changed, _, _, valid = states[f]
                if not valid:
                    verdict = "refused"
                elif f in mains:
                    verdict = "main's HLO" if text == mains[f] else "other HLO"
                else:
                    if f not in known:
                        known[f] = expected(case, size)
                    args, want = known[f]
                    try:
                        good = same(evaluate(text, args), want)
                        verdict = "equal" if good else "different"
                    except Exception as e:  # noqa: BLE001 - a wrong pass can print anything
                        verdict = f"error {type(e).__name__}"
                    if len(want[0].ravel()) > 1 << 18:
                        del known[f]
                radix = len(bench.CUB.findall(text))
                other = len(
                    re.findall(r"^\s*(?:ROOT )?\S+ = .*? sort\(", text, re.MULTILINE)
                )
                rows.append([case, size, mode, changed, radix, other, verdict])
    return rows


def wrong_words(rows):
    return [r for r in rows if r[-1] not in ("equal", "main's HLO")]


def decline(program):
    """Rows of (name, card, kind, changed, same text, same bytes, valid, as main, good)."""
    import modules

    folder = OUT / "decline"
    folder.mkdir(exist_ok=True)
    rows = []
    paths = []
    for name, text in modules.modules().items():
        paths.append(folder / f"{name}.hlo")
        paths[-1].write_text(text)
    for card in ("t4", "l4"):
        for passes in ("sort", "scatter"):
            part = [
                p
                for p in paths
                if p.name.split(".")[1] == card
                and p.name.split(".")[2].startswith("scatter") == (passes == "scatter")
            ]
            if not part:
                continue
            states, texts = run(program, card, "auto", passes, part)
            before, mains = run("opt-main", card, "auto", passes, part)
            for p in part:
                name, _, kind, _ = p.name.split(".")
                changed, text, data, valid = states[p]
                as_main = texts[p] == mains[p]
                good = {
                    "no": (changed, text, data) == (0, 1, 1),
                    "yes": changed == 1 and not text and before[p][0] == 0,
                    "main": as_main,
                    "scatter-no": (changed, text, data) == (0, 1, 1),
                    "scatter-yes": changed == 1 and not as_main,
                    "scatter-main": changed == 1 and as_main,
                }[kind]
                state = [changed, text, data, valid, int(as_main)]
                rows.append([name, card, kind, *state, int(bool(valid and good))])
    return rows


def driver():
    """Names of the modules where opt-main and the nightly's own dump agree or not."""
    from jaxlib import _hlo  # ty: ignore[import-not-found]

    def normal(text):
        text = _hlo.hlo_module_from_text(text).to_string()  # one printer for both
        text = re.sub(r"constant\(\{.*\}\)", "constant({...})", text)
        seen = {}  # the dump has other names for some tuple elements
        text = re.sub(
            r"%[\w.\-]+", lambda m: f"%{seen.setdefault(m[0], len(seen))}", text
        )
        return [line for line in text.split("\n") if line.strip()]

    rows = []
    for f in inputs():
        dump = f.with_name(f.name.replace(".in.", ".xla."))
        if not dump.exists():
            continue
        one = "scatter" if passes_for(f) != "sort" else "sort"
        text = run("opt-main", "l4", "auto", one, [f])[1][f]
        rows.append(["-".join(split(f)), int(normal(text) == normal(dump.read_text()))])
    return rows


def arms(plan, folder):
    """Rows of (card, case, size, arm, state): the arms of a session again.

    itself    the passes write this arm with their own limits
    by force  only without the limits
    declined  they leave the module alone, the session came before that rule"""
    rows = []
    for c in plan["cases"]:
        source = folder / c["arms"]["M"]
        passes = passes_for(source)
        for arm in sorted({"P", "F"} & set(c["arms"])):
            want = (folder / c["arms"][arm]).read_text()
            auto, always = (
                run("opt", plan["card"], mode, passes, [source])[1][source]
                for mode in ("auto", "always")
            )
            if auto == want:
                state = "itself"
            elif arm == "F" and always == want:
                state = "by force"
            else:
                state = "declined" if auto == source.read_text() else "other"
            rows.append([plan["card"], c["case"], c["size"], arm, state])
    return rows


def memory(plan, folder):
    """Rows of (case, size, arm, temporary bytes for each element), compiled for a T4."""
    from jax._src.interpreters.mlir import ir, make_ir_context  # ty: ignore[import-not-found]
    from jax.experimental import topologies  # ty: ignore[import-not-found]
    from jaxlib import _hlo, _jax  # ty: ignore[import-not-found]

    config = (HERE / "cards" / "t4.txtpb").read_text()
    device = topologies.get_topology_desc(
        platform="cuda", target_config=config, topology="1x1x1"
    ).devices[0]
    rows = []
    for c in plan["cases"]:
        size = "19x8" if c["case"].startswith("major") else "22"
        if c["case"] == "rows" or c["size"] != size:
            continue  # rows need a flag that is read once in a process
        for arm in "MP":
            text = (folder / c["arms"][arm]).read_text()
            proto = _hlo.hlo_module_from_text(text).as_serialized_hlo_module_proto()
            module = _jax.mlir.xla_computation_to_mlir_module(
                _hlo.XlaComputation(proto)
            )
            with make_ir_context():
                done = device.client.compile(
                    ir.Module.parse(module),
                    _jax.DeviceList((device,)),
                    _jax.CompileOptions(),
                )
            temporary = done.get_compiled_memory_stats().temp_size_in_bytes
            rows.append([c["case"], size, arm, round(temporary / (1 << 22), 2)])
    return rows


def borders():
    """Rows of (card, rows as a power of two, column counts from 1 to 256 that change)."""
    import modules

    folder = OUT / "borders"
    folder.mkdir(exist_ok=True)
    rows = []
    for card in ("t4", "l4"):
        for m in (13, 14, 16, 18, 20, 22):
            files = []
            for columns in range(1, 257):
                files.append(folder / f"{m}x{columns}.hlo")
                files[-1].write_text(modules.sort1((1 << m, columns)))
            states, _ = run("opt", card, "auto", "sort", files)
            acts = [i + 1 for i, f in enumerate(files) if states[f][0] == 1]
            parts = []
            for a in acts:  # 1, 8 to 256
                if parts and parts[-1][1] == a - 1:
                    parts[-1][1] = a
                else:
                    parts.append([a, a])
            rows.append([card, m, parts])
    return rows


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def built():
    """build.sh names the patches and programs of its last complete run."""
    for line in (OUT / "built.txt").read_text().splitlines():
        old, name = line.split("  ")
        path = HERE / name if (HERE / name).exists() else OUT / name
        assert sha(path) == old, f"{name} changed since the build"


def record():
    import jaxlib  # ty: ignore[import-not-found]

    built()

    def tell(name, bad, rows):
        print(f"{name}: {len(rows)} rows, {len(bad)} wrong", *bad, flush=True)

    out: dict = {
        "patches": {p.name: sha(p) for p in sorted(HERE.glob("*.patch"))},
        "scripts": {
            p.name: sha(p) for p in sorted(HERE.iterdir()) if p.suffix in (".py", ".cc")
        },
        "jaxlib": jaxlib.__version__,
    }
    files = inputs()
    out["driver"] = driver()
    tell("driver", [r for r in out["driver"] if not r[-1]], out["driver"])
    out["control"] = []
    for f in files:
        case, size = split(f)
        first, _, columns = size.partition("x")
        if case.startswith("rows") or (1 << int(first)) * int(columns or 1) > 1 << 18:
            continue  # main sorts rows without stability
        args, want = expected(case, size)
        equal = same(evaluate(f.read_text(), args), want)
        out["control"].append([case, size, int(equal)])
    tell("control", [r for r in out["control"] if not r[-1]], out["control"])
    out["words"] = words("opt", files)
    tell("words", wrong_words(out["words"]), out["words"])
    plans = {f: json.loads((OUT / f / "plan.json").read_text()) for f in SESSIONS}
    out["arms"] = [r for f in SESSIONS for r in arms(plans[f], OUT / f / "arms")]
    bad = [r for r in out["arms"] if r[-1] not in ("itself", "by force")]
    tell("arms", bad, out["arms"])
    out["memory"] = memory(plans["session"], OUT / "session" / "arms")
    print("memory:", *out["memory"], flush=True)
    out["borders"] = borders()
    print("borders:", *out["borders"], flush=True)
    out["decline"] = decline("opt")
    tell("decline", [r for r in out["decline"] if not r[-1]], out["decline"])
    for name, args in (("jax", []), ("jax, wrong order", ["wrong"])):
        command = [sys.executable, "-B", str(HERE / "jax_check.py"), *args]
        done = subprocess.run(command, capture_output=True, text=True, check=True)
        out[name] = json.loads(done.stdout.splitlines()[-1])
        tell(name, [r for r in out[name]["rows"] if not r[1]], out[name]["rows"])
    plain = sorted((OUT / "ordinary").glob("*.hlo"))
    out["ordinary"] = [
        [f.stem, passes, *state]
        for passes in ("sort", "scatter", "scatter,sort")
        for f, state in run("opt", "t4", "always", passes, plain)[0].items()
    ]
    bad = [r for r in out["ordinary"] if r[2:] != [0, 1, 1, 1]]
    tell("ordinary", bad, out["ordinary"])
    small = [f for f in files if split(f)[1] in SMALL and split(f)[0] != "rowsD1"]
    small += [
        f for f in files if split(f)[0].startswith("cube") and split(f)[1] == "18"
    ]
    out["defects"] = {}
    for program in sorted(p.name for p in OUT.glob("bad-*")):
        rules = sum(not r[-1] for r in decline(program))
        values = len(wrong_words(words(program, small)))
        out["defects"][program[4:]] = [rules, values]
        print(
            program, "caught" if rules + values else "MISSED", rules, values, flush=True
        )
    return out


def main():
    os.environ.setdefault("JAX_PLATFORMS", "cpu")
    if sys.argv[2:] == ["unpack"]:
        unpack()
        return
    _, _, command, to = sys.argv
    assert command == "run"
    text = json.dumps(record(), separators=(",", ":"))
    Path(to).write_bytes(gzip.compress(text.encode(), mtime=0))


if __name__ == "__main__":
    main()
