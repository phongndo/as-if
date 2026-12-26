"""Add a uniform-only variant to the verified SciPy 1.18.1 build.

Only ni_filters.c changes. Rebuild its unmodified object first and require
the exact pinned bytes and dependencies. Reuse the other seven stock objects.
"""

import argparse
import difflib
import hashlib
import json
import shlex
import subprocess
from pathlib import Path

from record import require

from scipy_ndimage import bindings, plan
from scipy_ndimage import linked_build as base
from scipy_ndimage.uniform_patch import replace

ROOT = Path("build/ndimage-snapshot")
ARM = {"snap": "clang", "gccsnap": "gcc"}
UNIT = "ni_filters"
SOURCE = base.ROOT / "original/ni_filters.c"


def patched(stock: str, *, measured: bool) -> str:
    start = stock.index("int\nNI_UniformFilter1D(")
    end = stock.index("\n}", start)
    original = stock[start:end]
    alloc = "    if (!NI_AllocateLineBuffer(output, axis, 0, 0, &lines, BUFFER_SIZE,"
    body = replace(
        original,
        alloc,
        """    if (snapshot_eligible(input, output, axis, filter_size, mode, origin)) {
        const float *src = PyArray_DATA(input);
        float *dst = PyArray_DATA(output);
        npy_intp n = PyArray_DIM(input, axis);
        npy_intp total = PyArray_DIM(input, 1 - axis);
        NPY_BEGIN_THREADS;
        if (snapshot_filter(src, dst, axis, n, total, filter_size, lines, ibuffer)) {
            goto exit;
        }
        NPY_END_THREADS;
    }
"""
        + alloc,
    )
    helper = (base.HERE / "snapshot.h").read_text()
    if measured:
        helper = (base.HERE / "snapshot_trace.h").read_text() + "\n" + helper
        # The stock iterators advance their array_data pointers independently.
        # Compare the original base addresses before either cursor moves.
        body = replace(
            body,
            "    lines = -1;",
            """    const int same_base = PyArray_DATA(input) == PyArray_DATA(output);
    lines = -1;""",
        )
        marker = "    } while(more);"
        body = replace(
            body,
            marker,
            """        SNAPSHOT_VISIT(axis, length, iline_buffer.array_lines, filter_size,
                       iline_buffer.buffer_lines, oline_buffer.next_line - lines,
                       lines, 0, 0, same_base);
"""
            + marker,
        )
    return replace(stock, original, helper + "\n" + body)


def patch_file(root, name, before, after):
    label = "scipy/ndimage/src/ni_filters.c"
    text = "".join(
        difflib.unified_diff(
            before.splitlines(True), after.splitlines(True), "a/" + label, "b/" + label
        )
    )
    path = root / name
    path.write_text(text)
    trial = root / "trial.c"
    trial.write_text(before)
    subprocess.run(
        ["patch", "--batch", "--fuzz=0", "--quiet", trial],
        input=text.encode(),
        check=True,
    )
    require(trial.read_text() == after, "failed to replay source change")
    trial.unlink()
    return base.digest(path)


def images(root=ROOT):
    return {
        f"{arm}-{layout}": root / f"{arm}-{layout}.so"
        for arm in ARM
        for layout in base.LAYOUTS
    }


def stock_build():
    ref = plan.fixture()
    build = bindings.build_record()
    require(
        bindings.software() == ref["python"] and build == ref["build"],
        "wrong Python environment or reference images",
    )
    return build


def compilers(stock):
    gcc = (
        Path(
            base.capture(
                "nix",
                "build",
                "--no-link",
                "--print-out-paths",
                "--inputs-from",
                ".",
                "nixpkgs#gcc14.out",
            )
        )
        / "bin/gcc"
    )
    tools = {
        "clang": base.compiler(Path(stock["tools"]["link"])),
        "gcc": base.compiler(gcc),
    }
    for name, (path, _) in tools.items():
        require(
            str(path) == stock["tools"][name]
            and base.capture(path, "--version").splitlines()[0]
            == stock["versions"][name],
            "changed compiler",
        )
    return tools


class Builder:
    def __init__(self, root: Path):
        self.stock = stock_build()
        self.tools = compilers(self.stock)
        self.root = root
        root.mkdir(parents=True)
        self.log = root / "commands.log"

    def run(self, args):
        with self.log.open("a") as log:
            print(shlex.join(map(str, args)), file=log)
        subprocess.run(args, check=True)

    def compile(self, family, source, obj):
        args = dict(base.commands(*self.tools[family], base.ROOT, "original"))[UNIT]
        deps = obj.with_suffix(".d")
        require(args[-1] == SOURCE, "expected stock filter unit")
        self.run([*args[:-1], source, "-MD", "-MF", deps, "-o", obj])
        files = shlex.split(deps.read_text().split(":", 1)[1].replace("\\\n", " "))
        inputs = [(Path(f).name, base.digest(Path(f))) for f in files]
        return {
            "object": base.digest(obj),
            "dependencies": hashlib.sha256(json.dumps(inputs).encode()).hexdigest(),
            "count": len(files),
        }

    def link(self, family, obj, path, layout="main"):
        objects = base.ROOT / f"obj-{family}"
        files = [obj if k == UNIT else objects / f"{k}.o" for k in base.ORDER]
        if layout == "reverse":
            files.reverse()
            files.insert(files.index(obj), base.ROOT / "pad.o")
        self.run(
            [
                self.stock["tools"]["link"],
                "-shared",
                *files,
                "-lm",
                "-Wl,-Bsymbolic-functions,-z,now,-z,relro",
                "-o",
                path,
            ]
        )

    def build(self):
        raw = SOURCE.read_text()
        plain = patched(raw, measured=False)
        checked = patched(raw, measured=True)
        source = self.root / SOURCE.name
        source.write_text(checked)
        builds = {}
        symbols = {}
        paths = images(self.root)
        for arm, family in ARM.items():
            stock = self.compile(family, SOURCE, self.root / f"{family}.o")
            require(stock == self.stock["objects"][f"{family}/{UNIT}"], "stock build")
            obj = self.root / f"{arm}.o"
            builds[arm] = self.compile(family, source, obj)
            for layout in base.LAYOUTS:
                key = f"{arm}-{layout}"
                self.link(family, obj, paths[key], layout)
                symbols[key] = base.symbols(paths[key], "original")
        require(
            stock_build() == self.stock
            and SOURCE.read_text() == raw
            and source.read_text() == checked,
            "source or object changed",
        )
        return {
            "snapshot.patch": patch_file(self.root, "snapshot.patch", raw, plain),
            "instrument.patch": patch_file(
                self.root, "instrument.patch", plain, checked
            ),
            "source": base.digest(source),
            "objects": builds,
            "symbols": symbols,
            "images": {k: base.digest(p) for k, p in paths.items()},
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT)
    args = parser.parse_args()
    build = Builder(args.out).build()
    (args.out / "build.json").write_text(
        json.dumps(build, indent=2, sort_keys=True) + "\n"
    )
    for key, table in build["symbols"].items():
        print(key, hex(table["NI_UniformFilter1D"][0]), build["images"][key])


if __name__ == "__main__":
    main()
