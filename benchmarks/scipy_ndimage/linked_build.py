"""Rebuild the ndimage extension in a fresh directory on z.

Use raw compilers to avoid implicit code generation flags, especially
-fzero-call-used-regs. Link every rebuild with the same Clang wrapper.
"""

import argparse
import hashlib
import json
import shlex
import shutil
import subprocess
import sysconfig
from importlib import import_module
from pathlib import Path

from scipy_ndimage import uniform_patch

SDIST = "52c4b7422442aba924d03ad4019852b08a92e64ea187b933135687bfe2747307"
WHEEL = "adb8dd67507f4bc775f1ff66b3c2107673967620e36ceb6405612b188b6873ad"
ROOT = Path("build/ndimage-linked")
HERE = Path("benchmarks/scipy_ndimage")
LAYOUTS = ("main", "reverse")
VARIANTS = {
    "clang": ("clang", "original"),
    "gcc": ("gcc", "original"),
    "previous": ("clang", "previous"),
    "gccprevious": ("gcc", "previous"),
    "grouped": ("clang", "grouped"),
    "gccgroup": ("gcc", "grouped"),
    "checked": ("clang", "checked"),
}
ORDER = (
    "nd_image",
    "ni_filters",
    "ni_fourier",
    "ni_interpolation",
    "ni_measure",
    "ni_morphology",
    "ni_splines",
    "ni_support",
)
FLAGS = (
    "-std=c17",
    "-O3",
    "-DNDEBUG",
    "-fPIC",
    "-ffunction-sections",
    "-fvisibility=hidden",
    "-fcf-protection=none",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-fno-lto",
)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(*args):
    return subprocess.check_output(args, text=True).strip()


def verify(condition, message):
    if not condition:
        raise ValueError(message)


def module_paths(root=ROOT):
    return {
        "wheel": root / "wheel.so",
        **{
            f"{k}-{layout}": root / f"{k}-{layout}.so"
            for k in VARIANTS
            for layout in LAYOUTS
        },
    }


def extract(out, archive):
    verify(digest(archive) == SDIST, "unexpected SciPy source archive")
    base, inc = out / "source", out / "include"
    base.mkdir()
    inc.mkdir()
    subprocess.run(
        [
            "tar",
            "-xzf",
            archive,
            "-C",
            base,
            "--strip-components=1",
            "--wildcards",
            "*/scipy/ndimage/src/*",
            "*/ccallback.h",
            "*/npy_2_c*compat.h",
        ],
        check=True,
    )
    tree = base / "scipy"
    shutil.copy(tree / "_lib/src/ccallback.h", inc)
    for name in (tree / "_build_utils/src").glob("*.h"):
        shutil.copy(name, inc)
    (inc / "scipy_config.h").write_text(
        "#define HAVE__THREAD_LOCAL 1\n#define SCIPY_TLS _Thread_local\n"
    )
    (tree / "ndimage/src").rename(out / "original")
    uniform_patch.prepare(out, out / "original")


def compiler(wrapper: Path):
    support = wrapper.parent.parent / "nix-support"
    root = Path((support / "orig-cc").read_text().strip())
    libc = Path((support / "orig-libc-dev").read_text().strip()) / "include"
    return root / "bin" / wrapper.name, libc


def commands(tool, libc, out, kind):
    numpy = import_module("numpy")
    common = [tool, *FLAGS]
    if tool.name == "clang":
        common += ["--target=x86_64-unknown-linux-gnu", "-nostdlibinc"]
    common += [
        "-isystem",
        libc,
        "-I",
        out / "include",
        "-I",
        numpy.get_include(),
        "-I",
        sysconfig.get_path("include"),
        "-I",
        out / kind,
    ]
    for unit in ORDER:
        yield unit, [*common, "-c", out / kind / f"{unit}.c"]


def symbols(path, kind):
    symbols = {}
    needed = {
        "PyInit__nd_image",
        "Py_UniformFilter1D",
        "Py_MinOrMaxFilter1D",
        "NI_UniformFilter1D",
        "NI_ArrayToLineBuffer",
        "NI_LineBufferToArray",
    }
    if kind != "original":
        needed.update(
            {"_uniform_filter_groups", "NI_ArrayToLineGroups", "NI_LineGroupsToArray"}
        )
    for line in capture("llvm-nm", "--defined-only", "-S", path).splitlines():
        words = line.split()
        if words and words[-1] in needed:
            address, size, flag, name = words
            verify(name not in symbols and flag.lower() == "t", "unexpected symbol")
            symbols[name] = [int(address, 16), int(size, 16)]
    verify(symbols.keys() == needed, f"missing symbol in {path}")
    return symbols


def build(out, archive, gcc):
    if out.exists():
        raise ValueError(f"use a fresh build directory, {out} already exists")
    out.mkdir(parents=True)
    libs = module_paths(out)
    entry = import_module("scipy.ndimage._nd_image").__file__
    if not entry:
        raise ValueError("missing installed ndimage extension")
    wheel = Path(entry)
    verify(digest(wheel) == WHEEL, "expected pinned SciPy release wheel")
    shutil.copyfile(wheel, libs["wheel"])
    extract(out, archive)
    wrapper = shutil.which("clang")
    if not wrapper:
        raise ValueError("expected flake Clang")
    tools = {"clang": compiler(Path(wrapper)), "gcc": compiler(gcc)}
    versions = {
        k: capture(p, "--version").splitlines()[0] for k, (p, _) in tools.items()
    }
    verify(
        "23.1.5" in versions["clang"] and "14.4.0" in versions["gcc"],
        "compiler version",
    )
    results = {
        "sdist": SDIST,
        "wheel": WHEEL,
        "versions": versions,
        "flags": FLAGS,
        "tools": {k: str(p) for k, (p, _) in tools.items()} | {"link": wrapper},
        "patches": {p.name: digest(p) for p in sorted(out.glob("*.patch"))},
        "objects": {},
        "symbols": {},
    }
    # Keep full commands and dependency paths local. Hash their inputs
    # without archiving absolute user paths.
    log = []
    headers = {}

    def run(command):
        log.append(shlex.join(map(str, command)))
        subprocess.run(command, check=True)

    pad = out / "pad.o"
    run([tools["clang"][0], "-c", HERE / "pad.S", "-o", pad])
    results["pad"] = digest(pad)
    for name, (family, kind) in VARIANTS.items():
        objects = out / f"obj-{name}"
        objects.mkdir()
        files = []
        for stem, args in commands(*tools[family], out, kind):
            obj = objects / f"{stem}.o"
            deps = obj.with_suffix(".d")
            run([*args, "-MD", "-MF", deps, "-o", obj])
            paths = shlex.split(deps.read_text().split(":", 1)[1].replace("\\\n", " "))
            dependencies = []
            for item in paths:
                if item not in headers:
                    headers[item] = digest(Path(item))
                dependencies.append((Path(item).name, headers[item]))
            results["objects"][f"{name}/{stem}"] = {
                "object": digest(obj),
                "dependencies": hashlib.sha256(
                    json.dumps(dependencies).encode()
                ).hexdigest(),
                "count": len(dependencies),
            }
            files.append(obj)
        for layout in LAYOUTS:
            key = f"{name}-{layout}"
            inputs = files if layout == "main" else files[::-1]
            if layout == "reverse":
                inputs.insert(inputs.index(objects / "ni_filters.o"), pad)
            flags = ["-Wl,-T," + str(HERE / "uniform.ld")] if kind == "checked" else []
            run(
                [
                    wrapper,
                    "-shared",
                    *inputs,
                    "-lm",
                    "-Wl,-Bsymbolic-functions,-z,now,-z,relro",
                    *flags,
                    "-o",
                    libs[key],
                ]
            )
            results["symbols"][key] = symbols(libs[key], kind)
        # GCC requests 64-byte alignment for the caller. Respect that and
        # check page offsets instead. Clang must also vary within a line.
        modulus = 64 if family == "clang" else 4096
        offsets = {
            results["symbols"][f"{name}-{layout}"]["NI_UniformFilter1D"][0] % modulus
            for layout in LAYOUTS
        }
        verify(len(offsets) == len(LAYOUTS), f"{name} caller placement is unchanged")

    verify(
        all(digest(Path(p)) == sha for p, sha in headers.items()),
        "a source or header changed during compilation",
    )
    results["images"] = {name: digest(p) for name, p in libs.items()}
    (out / "commands.log").write_text("\n".join(log) + "\n")
    (out / "build.json").write_text(
        json.dumps(results, sort_keys=True, indent=2) + "\n"
    )
    print(f"Built {len(libs) - 1} extensions and checked the stock wheel")
    for k, s in results["symbols"].items():
        print(
            k,
            "caller",
            hex(s["NI_UniformFilter1D"][0]),
            "helper",
            hex(s.get("_uniform_filter_groups", [0])[0]),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdist", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=ROOT)
    args = parser.parse_args()
    gcc = (
        Path(
            capture(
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
    build(args.out, args.sdist, gcc)


if __name__ == "__main__":
    main()
