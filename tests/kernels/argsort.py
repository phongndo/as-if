"""Compare the stable argsort and the sort of bytes of the patched NumPy with those of stock NumPy.

benchmarks/numpy_argsort/build.sh builds the arms. Without a mode this draws random calls for
both layouts, and checks the order of the keys. The mode "defects" plants errors in the C++
code, builds NumPy's core library again for each one, and requires a difference. It also makes
changes that may cost time but must not change a result, such as an allocation that fails.
"""

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "build/numpy-argsort"
FOLDER = "numpy/_core/src/npysort"
UNIT = "npysort_methods.cpp"  # includes the new headers
SEEDS = 8
TYPES = ["i4", "u4", "i8", "u8", "f4", "f8", "M8[ns]", "m8[s]", "q", "Q"]
BYTES = ["?", "i1", "u1"]  # these are counted
OTHERS = ["u2", "f2", "g", "c16", "S5"]  # the patches leave these alone
LENGTHS = (0, 1, 2, 17, 191, 192, 300, 511, 512, 513, 999, 4096, 5000, 40_000)

DEFECTS = {
    "a pass that is not stable": [
        (
            "for (i = 0; i < num; ++i) {\n            const npy_uint64 word",
            "for (i = num; i-- > 0;) {\n            const npy_uint64 word",
        )
    ],
    "the sign is flipped for the wrong integers": [
        ("if constexpr (std::is_signed_v<type>)", "if constexpr (!std::is_signed_v<type>)")
    ],
    "NaNs are ordered by their payload": [
        ("mag > inf ? UT(~UT(0))", "mag > inf ? UT(sign + mag)")
    ],
    "-0 comes before +0": [("? sign - mag :", "? sign - mag - 1 :")],
    "NaT comes first": [("UT(u - 1)", "UT(u)")],
    "the last pass is skipped": [
        ("p < passes; ++p) {\n        const int at", "p < passes - 1; ++p) {\n        const int at")
    ],
    "words with equal leading bits stay as they are": [("if (shift > 0)", "if (false)")],
    "equal keys change places in a short run": [
        ("key < keys[k - 1]", "key <= keys[k - 1]")
    ],
    "a later key of lexsort forgets the earlier ones": [
        (
            "return stable_argsort_<Tag, type, reverse>((type *)v,",
            "for (npy_intp i = 0; i < num; ++i) tosort[i] = i;\n return stable_argsort_<Tag, type, reverse>((type *)v,",
        )
    ],
    "only the first positions are tested for their order": [
        ("i < num && moved == 0;", "i < 1024 && moved == 0;")
    ],
    "bytes always go up": [
        (">= 16; ++k) {\n        const int x = reverse ? 255 - k : k;", ">= 16; ++k) {\n        const int x = k;")
    ],
    "a run of 17 equal bytes is written as 16": [("if (n > 16)", "if (n > 17)")],
    "the last bytes are not written": [("for (; start < end; ++k)", "for (; false; ++k)")],
}  # fmt: skip
SMALL = ("RADIX_MIN = 512;", "RADIX_MIN = 32;")  # the sample needs 32 elements
HARMLESS = {
    "bytes are counted from one element on": [
        ("COUNTINGSORT_MIN = 192;", "COUNTINGSORT_MIN = 1;"),
    ],
    "no memory for the words": [
        ("if (aux == NULL)", "PyMem_RawFree(aux);\n    if (true)")
    ],
    "radix passes from 32 elements": [SMALL],
    "radix passes also for sorted input": [
        SMALL,
        ("radix_leave_to_timsort_<Tag, type, reverse>(v, tosort, num)", "false"),
        ("!radix_looks_sorted_<type, reverse>(v, tosort, num)", "true"),
    ],
}


def elements(np, r, name, n):
    """Random words, few values, equal leading or trailing bits, sorted parts, an outlier."""
    if name == "S5":
        return r.integers(0, 10 ** r.integers(1, 6), n).astype(name)
    if name in ("g", "c16"):
        x = r.choice([0.0, -0.0, np.nan, 1, -2, np.inf], n).astype(name)
        return x + 1j * r.choice([0.0, -0.0, np.nan, 1], n) if name == "c16" else x
    if name == "?" and r.random() < 0.8:  # else any byte, which a view can give
        return r.random(n) < r.random()
    dt = np.dtype(name)
    word = np.dtype(f"u{dt.itemsize}")
    top = 8 * dt.itemsize
    raw = np.frombuffer(r.bytes(n * dt.itemsize), word)
    kind = r.integers(10)
    if kind == 0:
        x = raw.copy()
    elif kind == 1:
        x = (raw % 50).astype(dt)
    elif kind == 2:  # few leading bits, then many equal words
        x = raw & word.type(9 << (top - 4) | 3)
    elif kind == 3:
        x = raw >> word.type(r.integers(top))
    elif kind == 4:
        x = np.sort(raw.view(dt))[:: r.choice([-1, 1])]
    elif kind == 5:  # sorted parts
        x = np.concatenate([np.sort(p) for p in np.array_split(raw, r.integers(1, 40))])
    elif kind == 6:  # one sorted array in parts out of order
        parts = np.array_split(np.sort(raw.view(dt)), r.integers(2, 90))
        x = np.concatenate([parts[i] for i in r.permutation(len(parts))])
    elif kind == 7:  # almost sorted
        x = np.sort(raw.view(dt))
        at = r.integers(0, max(n, 1), n // 50)
        x[at] = x[at[::-1]]
    elif kind == 8:  # far from the others
        x = (raw % min(1000, 2**top - 1)).astype(dt)
        x[r.random(n) < 2 / max(n, 2)] = raw[:1].view(dt)[0] if n else 0
    else:
        x = np.full(n, raw[0] if n else 0, word)
        if n and r.random() < 0.5:  # as a key of lexsort it moves only what follows
            x[r.integers(n)] = raw[-1]
    x = x.astype(word) if x.dtype.kind == "u" and x.dtype != word else x
    x = np.array(x.view(dt) if x.dtype == word else x, dt)
    if kind in (1, 8) and dt.kind == "f":
        special = np.array([np.nan, -np.nan, np.inf, -np.inf, 0.0, -0.0], dt)
        special = np.append(special, (special[:1].view(word) | word.type(7)).view(dt))
        at = r.random(n) < 0.1
        x[at] = special[r.integers(len(special), size=at.sum())]
    if kind in (1, 8) and dt.kind in "mM":
        x[r.random(n) < 0.05] = np.array("NaT", dt)
    return x


def layout(np, r, a):
    """The same numbers in another memory layout."""
    kind = r.integers(8)
    if kind == 0 and a.dtype.itemsize > 1:
        return a.astype(a.dtype.newbyteorder())
    if kind == 1:
        return np.repeat(a, 2, axis=-1)[..., ::2]
    if kind == 2:
        return np.asfortranarray(a)
    if kind == 3:
        return a[..., ::-1]
    if kind == 4:  # not aligned
        room = np.zeros(a.nbytes + 1, np.uint8)
        room[1:] = np.frombuffer(a.tobytes(), np.uint8)
        return np.ndarray(a.shape, a.dtype, buffer=room, offset=1)
    return a


def results(np, a, keys, axis):
    yield np.argsort(a, axis=axis, kind="stable")
    yield np.argsort(a, axis=axis, stable=True, descending=True)
    yield np.lexsort([*keys, a], axis=axis)
    yield np.lexsort([a, *keys], axis=axis)
    yield from np.unique(a, return_index=True, return_inverse=True)[1:]


def of_bytes(np, a, axis):
    """The default sort: a copy, in place, in descending order, and of a masked array."""
    yield np.sort(a, axis=axis)
    yield np.sort(a, axis=axis, descending=True)
    b = a.copy(order="K")
    b.sort(axis=axis)
    yield b
    room = np.zeros((*a.shape, 2), a.dtype)  # a view with a stride, sorted in place
    room[..., 1] = a
    room[..., 1].sort(axis=axis)
    yield room
    yield (
        np.ma.sort(np.ma.masked_array(a, a == a.flat[0]), axis=axis).data
        if a.size
        else a
    )


def random_calls(np, seed, cases):
    for i in range(cases):
        r = np.random.default_rng([seed, i])
        some = r.choice([0, 1, 2], p=[0.75, 0.15, 0.1])
        name = str(r.choice((TYPES, BYTES, OTHERS)[some]))
        shape = [int(r.choice(LENGTHS))]
        if r.random() < 0.3:
            shape = [
                int(n) for n in r.choice((1, 2, 3, 40, 300, 700), r.integers(2, 4))
            ]
            shape = [min(n, 40) for n in shape] if np.prod(shape) > 60_000 else shape
        n, axis = int(np.prod(shape)), int(r.integers(-len(shape), len(shape)))
        a = layout(np, r, elements(np, r, name, n).reshape(shape))
        keys = [
            elements(np, r, str(r.choice(TYPES + BYTES + OTHERS)), n).reshape(shape)
            for _ in range(r.integers(1, 4))
        ]
        before = a.tobytes()
        h = hashlib.sha256()
        found = [*results(np, a, keys, axis)]
        found += of_bytes(np, a, axis) if name in BYTES else []
        for x in found:
            h.update(f"{x.dtype} {x.shape} ".encode() + x.tobytes())
        same = a.tobytes() == before
        yield f"{seed}.{i} {name} {shape} {axis} input kept {same} {h.hexdigest()}"


def large(np):
    """More than 2^20 elements, which take a fifth pass."""
    n = (1 << 20) + 77
    for i, name in enumerate(TYPES):
        r = np.random.default_rng([99, i])
        a = np.frombuffer(r.bytes(n * np.dtype(name).itemsize), name)
        b = r.integers(0, 1000, n)
        far = (b * 3).astype(name)
        far[n // 2] = a[0]
        h = hashlib.sha256()
        for x in (a, far):
            for y in results(np, x, [b], 0):
                h.update(y.tobytes())
        yield f"large {name} {h.hexdigest()}"


def worker(seed, cases):
    import numpy as np

    np.seterr(all="ignore")
    print(np._core._multiarray_umath.__file__)
    print(*(large(np) if seed < 0 else random_calls(np, seed, cases)), sep="\n")


def answers(site, seed, cases):
    env = {
        "PYTHONPATH": str(site),
        "PYTHONDONTWRITEBYTECODE": "1",
        "PATH": "/nonexistent",
    }
    python = str(BUILD / "venv/bin/python")
    command = [python, __file__, "worker", str(seed), str(cases)]
    p = subprocess.run(command, check=False, env=env, capture_output=True, text=True)
    if p.returncode > 0:  # an error of this test
        raise SystemExit(f"{site.name} seed {seed}: {p.stderr[-2000:]}")
    if p.returncode < 0:  # a signal: the build crashed, and that is an answer too
        return [f"stopped with {p.returncode}"]
    found, *lines = p.stdout.splitlines()
    if Path(found).parents[2] != site:
        raise SystemExit(f"{site.name} runs {found}")
    return lines


def compare(sites, cases, pool):
    """For each build but the first, the answers that differ from those of the first one, and
    how many of its runs crashed."""
    seeds = range(-1, SEEDS)
    jobs = [(site, seed) for site in sites for seed in seeds]
    found = dict(zip(jobs, pool.map(lambda j: answers(*j, cases), jobs), strict=True))
    first = {seed: found[sites[0], seed] for seed in seeds}
    count = sum(map(len, first.values()))
    if count != SEEDS * cases + len(TYPES) or "input kept False" in str(first):
        raise SystemExit(f"{sites[0].name} gave {count} answers, or changed its input")
    print(f"{count} answers of {sites[0].name}", flush=True)
    result = {}
    for site in sites[1:]:
        runs = [found[site, seed] for seed in seeds]
        other = [
            x
            for lines, seed in zip(runs, seeds, strict=True)
            for x in sorted(set(first[seed]) - set(lines))
        ]
        crashed = sum(lines[0].startswith("stopped with") for lines in runs)
        result[site.name] = other, crashed
    return result


def driver():
    sys.path.insert(0, str(ROOT / "benchmarks"))
    import argsort

    argsort.BUILD = BUILD
    return argsort


def commands():
    """Each file that the build of NumPy makes, and the command for it."""
    tool = ["ninja", "-t", "compdb", "-x"]
    where = BUILD / "tree/build"
    listed = subprocess.run(tool, cwd=where, check=True, capture_output=True)
    return {e["output"]: e["command"] for e in json.loads(listed.stdout)}


def compile_unit(name, new, output):
    """Compile `new` in the way of the file `name` of FOLDER. Returns the object that it replaces."""
    end = f"npysort_{name}.o"
    [(unit, command)] = [(k, c) for k, c in commands().items() if k.endswith(end)]
    for a, b in (
        (f"../{FOLDER}/{name}", str(new)),
        (f"-o {unit}", f"-o {output}"),
        (f"-MF {unit}.d", f"-MF {output}.d"),
    ):
        if command.count(a) != 1:
            raise SystemExit(f"{command.count(a)} times {a} in {command}")
        command = command.replace(a, b)
    subprocess.run(command, shell=True, cwd=BUILD / "tree/build", check=True)
    return unit


def plant(folder, name, changes, k):
    """Compile the patched headers with some changes and link the core library again."""
    source = BUILD / "tree" / FOLDER
    headers = "radixargsort.hpp", "countingsort.hpp"
    texts = {f: (source / f).read_text() for f in headers}
    for old, new in changes:
        sites = [f for f in headers for _ in range(texts[f].count(old))]
        if len(sites) != 1:
            raise SystemExit(f"{name}: {len(sites)} sites")
        texts[sites[0]] = texts[sites[0]].replace(old, new)
    # An include in quotes looks in the folder of the file first
    here = folder / f"source-{k}"
    here.mkdir()
    for f in source.iterdir():
        if f.is_file():
            (here / f.name).write_text(texts.get(f.name) or f.read_text())
    [stock] = (BUILD / "site/numpy/_core").glob("_multiarray_umath.*.so")
    target, library = f"numpy/_core/{stock.name}", folder / f"{k}.so"
    link = commands()[target].replace(f"-o {target}", f"-o {library}")
    output = f"{folder}/{k}.o"
    link = link.replace(compile_unit(UNIT, here / UNIT, output), output)
    subprocess.run(link, shell=True, cwd=BUILD / "tree/build", check=True)
    return driver().package(folder / f"changed-{k}", library)


def check_keys(folder):
    """Compile argsort_keys.cpp with the headers of the tree and run it."""
    new = Path(__file__).with_name("argsort_keys.cpp")
    compile_unit(UNIT, f"-I../{FOLDER} {new}", f"{folder}/keys.o")
    compiler = commands()[
        "numpy/_core/"
        + next((BUILD / "site/numpy/_core").glob("_multiarray_umath.*.so")).name
    ].split()[0]
    subprocess.run([compiler, f"{folder}/keys.o", "-o", f"{folder}/keys"], check=True)
    subprocess.run([f"{folder}/keys"], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    modes = "arms", "keys", "defects", "worker"
    p.add_argument("mode", nargs="?", choices=modes, default="arms")
    p.add_argument("numbers", nargs="*", type=int)
    p.add_argument("--cases", type=int, help="random calls per seed")
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.mode == "worker":
        worker(*a.numbers)
        return
    driver().check_build()
    with (
        tempfile.TemporaryDirectory(dir=BUILD) as folder,
        ThreadPoolExecutor(a.jobs) as pool,
    ):
        folder = Path(folder).resolve()
        if a.mode != "defects":
            check_keys(folder)
        if a.mode == "keys":
            return
        stock = driver().package(folder / "stock", BUILD / "numpy-stock.so")
        if a.mode == "arms":
            names = "radix", "radix-alt", "stock-alt"
            sites = [
                driver().package(folder / x, BUILD / f"numpy-{x}.so") for x in names
            ]
            wanted = dict.fromkeys(names, False)
            labels = {x: x for x in names}
            cases = a.cases or 2500
        else:
            changes = [*DEFECTS.items(), *HARMLESS.items()]
            jobs = [
                pool.submit(plant, folder, name, pairs, k)
                for k, (name, pairs) in enumerate(changes)
            ]
            sites = [j.result() for j in jobs]
            labels = {s.name: n for s, (n, _) in zip(sites, changes, strict=True)}
            wanted = {s: n in DEFECTS for s, n in labels.items()}
            cases = a.cases or 400
        failed = False
        for site, (other, crashed) in compare([stock, *sites], cases, pool).items():
            print(
                f"{labels[site]}: {len(other)} answers differ, "
                f"{crashed} of {SEEDS + 1} runs crashed {other[:1]}"
            )
            failed |= bool(other) != wanted[site]
        if failed:
            raise SystemExit("a build is wrong, or a defect was not found")


if __name__ == "__main__":
    main()
