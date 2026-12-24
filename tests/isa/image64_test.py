"""Test tools/image64.py and the libraries that it builds.

  python3 -B tests/isa/image64_test.py defects  --arch x86|arm64   `check` refuses planted defects
  python3 -B tests/isa/image64_test.py compare  --arch x86|arm64   the image against a plain build
  python3 -B tests/isa/image64_test.py mpfr     --arch x86|arm64   the image against MPFR
  python3 -B tests/isa/image64_test.py sweep    --arch x86|arm64   the binary32 image on all inputs

`defects` takes `--width 32` for the binary32 image and `--width leaf` for the leaf functions.
`compare` calls each of the 38 functions of the binary64 image, and the same function from the
headers with usual flags, on `--inputs` words, 10^6 without this option. With `--width leaf` it does
that for the leaf functions. `mpfr` runs the tests in tests/kernels/math64 with the functions of the image
in place of those of the headers. Both are samples.

`sweep` calls each binary32 function on all 2^32 inputs. The digest of the results has to be the one
in tests/oracle/evidence/ports-full.json for the x86-64 build that the interval oracle checked.

`compare`, `mpfr` and `sweep` need a host that can load the library, and a build in build/.
`defects` builds on its own. These tests show that the build is no broken one. The proofs are about
the bytes.
"""

import argparse
import hashlib
import importlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import image64

FLAGS = ["-std=c11", "-O2", "-Wall", "-Wno-unused-function", "-ffp-contract=off"]
if platform.machine() == "x86_64":
    FLAGS.append("-mfma")


def public():
    """The public functions: the name, the type of the result and the number of arguments."""
    found = []
    for path in image64.headers(image64.Target("x86")):
        pattern = r"^static inline (double|float) (as_if_\w+_cr)\(([^)]*)\)"
        for kind, name, arguments in re.findall(
            pattern, path.read_text(), re.MULTILINE
        ):
            found.append((name, kind, arguments.count(",") + 1, path))
    if len(found) != 38:
        sys.exit(f"{len(found)} public functions instead of 38")
    return found


# The planted defects.


def flipped(path, at, output):
    data = bytearray(path.read_bytes())
    data[at] ^= 1
    output.write_bytes(data)
    if platform.system() == "Darwin":
        # The system kills a process that loads a page which does not fit the signature.
        subprocess.run(
            ["/usr/bin/codesign", "-f", "-s", "-", output],
            check=True,
            capture_output=True,
        )
    return output


def refused(what, wanted, action):
    """`action` has to raise Difference with a message that holds `wanted`."""
    try:
        action()
    except image64.Difference as problem:
        if wanted not in str(problem):
            sys.exit(f"{what}: refused for another reason: {problem}")
        print(f"refused: {what}: {problem}")
        return
    sys.exit(f"NOT refused: {what}")


# A function and a table where the bytes below change, one more function, and flags that change the
# code. The leaf functions have no a * b + c.
USUAL = ("-ffp-contract=fast", "-O1")
EXAMPLES = {
    64: ("asif_m64_exp_core", "ASIF_M64_EXP2", "asif_m64_whole", USUAL, "M64_STEP"),
    32: (
        "asif_exp2_df_core_regs",
        "ASIF_EXP2_HI",
        "asif_mc_rto_add3",
        USUAL,
        "M32_STEP",
    ),
    "leaf": (
        "as_if_mean_guard_leaf",
        None,
        "as_if_try_scale_leaf",
        ["-O0"],
        "LEAF_PUBLIC",
    ),
}


def calls_defects(target, image, bad):
    """One wrong register, tag, frame and list of kept registers in the file with the calls."""
    path, text = image64.calls_of(image)
    image64.compare_calls(image)
    # A function with one argument of 64 bits in front, or with one float.
    name = "asif_m64_cbrt_guess" if target.width == 64 else "asif_exp2_df_core_regs"
    call = re.search(
        rf"\.{name}\.offset \[\((\d+), \.(\w+)\).*?\]\s+(\d+)\n", text, re.DOTALL
    )
    keep = re.search(r"with keep := \[(\d+)", text)
    places = [
        ("a register", call, 1, "8"),
        ("a tag", call, 2, "half"),
        ("a frame", call, 3, "7"),
    ]
    if keep:
        places.append(("a kept register", keep, 1, "6"))
    for what, match, group, other in places:
        first, last = image64.sure(match).span(group)
        assert text[first:last] != other
        bad.write_text(text[:first] + other + text[last:])
        refused(
            f"{what} in {path.name}",
            "differs from what `calls`",
            partial(image64.compare_calls, image, bad),
        )


def defects(target):
    lean = ROOT / target.lean
    function, constants, other_function, flags, macro = EXAMPLES[target.width]
    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        image = image64.make(target, scratch / "good")
        image64.check(target, library=image.path)
        name = image.path.name
        start, size = image.functions[function]
        places = {
            "the first byte of a function": (start, "the text differs"),
            "a byte inside of a function": (start + size // 2, "the text differs"),
        }
        if constants:
            table = image.tables[constants][0]
            places["a byte of a table"] = (table + 100, "the rodata differs")
        if image.rodata[1]:
            last = sum(image.rodata) - 1
            places["the last byte of the constants"] = (last, "the rodata differs")
        for i, (what, (at, wanted)) in enumerate(places.items()):
            (scratch / str(i)).mkdir()
            bad = flipped(image.path, at, scratch / str(i) / name)
            refused(
                f"{what} in the library",
                wanted,
                partial(image64.check, target, library=bad),
            )
            # The memory of the bad library against the file of the good one.
            if image64.compare_memory(image, None):
                refused(
                    f"{what} in memory",
                    "in memory differ",
                    partial(image64.compare_memory, image, bad),
                )
        text = lean.read_text()
        bad = scratch / "Bad.lean"
        for constant in ("text", "rodata"):
            number = re.compile(r"0x[0-9a-f]+")
            digits = image64.sure(number.search(text, text.index(f"def {constant} :")))
            digit = min(digits.start() + 50, digits.end() - 1)
            other = "1" if text[digit] == "0" else "0"
            bad.write_text(text[:digit] + other + text[digit + 1 :])
            refused(
                f"a digit of `{constant}` in the Lean file",
                f"the {constant} differs",
                partial(image64.check, target, lean_file=bad, library=image.path),
            )
        old = f"def {function}.offset : Nat := {start:#x}"
        assert text.count(old) == 1
        bad.write_text(
            text.replace(old, f"def {function}.offset : Nat := {start + 1:#x}")
        )
        refused(
            "an offset in the Lean file",
            "another place or size",
            partial(image64.check, target, lean_file=bad, library=image.path),
        )
        bad.write_text(text + "\n")
        refused(
            "a line more in the Lean file",
            "differs from what",
            partial(image64.compare_lean, image, bad),
        )
        if target.width != "leaf":
            calls_defects(target, image, scratch / "Calls.lean")
        for flag in (*flags, f"-DASIF_{macro}=__attribute__((noinline))"):
            # Without the visibility no leaf function is public. The linker for x86 then drops them
            # and their constant.
            dropped = (target.arch, target.width) == ("x86", "leaf") and macro in flag
            refused(
                f"the flag {flag}",
                "unexpected sections" if dropped else "the library",
                partial(image64.check, target, extra=[flag]),
            )
        image.relocated[min(image.relocated, default=image.rodata[0])] = "malloc"
        refused("another import", "relocations", partial(image64.inspect, image))
        image = image64.Image(target, image.path)
        image.functions["memset"] = image.functions.pop(other_function)
        refused(
            "another function",
            "functions of the library",
            partial(image64.inspect, image),
        )


# The library against other programs.


def headers(names, tree):
    """The headers in the directory `tree`, where a public function calls the one of the image. It
    calls its own code before, because the tests count how often that takes the exact path. The
    calls go through shim.c, since the test has functions with the names of those in the image."""
    source = image64.Target("x86").headers
    shutil.copytree(ROOT / source, tree / source)
    shim = []
    for name, kind, count, path in names:
        header = tree / source / path.name
        words = [f"x{i}" for i in range(count)]
        arguments, values = (
            ", ".join(f"{kind} {word}" for word in words),
            ", ".join(words),
        )
        text = header.read_text()
        old = f"static inline {kind} {name}("
        if text.count(old) != 1:
            sys.exit(f"{path.name}: {name} twice")
        new = f"""{kind} image_{name}({arguments});
static inline {kind} plain_{name}({arguments});
static inline {kind} {name}({arguments}) {{
    volatile {kind} plain = plain_{name}({values});
    (void)plain;
    return image_{name}({values});
}}
static inline {kind} plain_{name}("""
        header.write_text(text.replace(old, new))
        shim.append(f"{kind} {name}({arguments});")
        shim.append(f"{kind} image_{name}({arguments}) {{ return {name}({values}); }}")
    (tree / "shim.c").write_text("\n".join(shim) + "\n")


def compare(target, count, library, jobs):
    names = public()
    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        lines = [
            f'#include "{path}"' for path in sorted({path for _, _, _, path in names})
        ]
        rows = [
            f'{{"{name}", {arguments + 10 * (kind == "float")}, {{.{kind[0]}{arguments} = {name}}}}}'
            for name, kind, arguments, _ in names
        ]
        lines.append("#define FUNCTIONS " + ", ".join(rows))
        (scratch / "functions.h").write_text("\n".join(lines) + "\n")
        exe = scratch / "image64"
        source = ROOT / "tests/isa/image64.c"
        subprocess.run(
            ["clang", *FLAGS, f"-I{scratch}", source, "-lm", "-o", exe], check=True
        )

        def one(name):
            command = [exe, library, name, str(count)]
            return subprocess.run(command, capture_output=True, text=True, check=False)

        def all_functions():
            with ThreadPoolExecutor(jobs) as pool:
                return list(pool.map(one, [name for name, *_ in names]))

        # A wrong constant has to show, or the run counts for nothing.
        image = image64.Image(target, library)
        (scratch / "bad").mkdir()
        table = image.tables["ASIF_M64_EXP2"][0]
        bad = flipped(library, table + 16 * 64 + 6, scratch / "bad" / library.name)
        planted = subprocess.run(
            [exe, bad, "as_if_exp_cr", str(count)],
            capture_output=True,
            text=True,
            check=False,
        )
        if planted.returncode != 1 or " differ" not in planted.stdout:
            sys.exit(f"a wrong table was not found: {planted}")
        print("with a wrong table:", planted.stdout.splitlines()[-1])
        failed = 0
        for run in all_functions():
            print(run.stdout + run.stderr, end="")
            failed += run.returncode != 0
        if failed:
            sys.exit(f"{failed} of {len(names)} failed")


def compare_leaves(target, count, library):
    with tempfile.TemporaryDirectory() as scratch:
        exe = Path(scratch) / "image_leaf"
        source = ROOT / "tests/isa/image_leaf.c"
        subprocess.run(["clang", *FLAGS, source, "-lm", "-o", exe], check=True)
        # One wrong bit in each function has to show, or the run counts for nothing: in the 1 of
        # `n - 1`, in the constant 1, and in the 0x7fff that as_if_bf16 adds. The bytes are of the
        # instruction with the number, and the constant 1 for x86 is the only one in the rodata.
        image = image64.Image(target, library)
        if target.arch == "arm64":
            sites = {
                "as_if_mean_guard_leaf": ("4a0500d1", 2),
                "as_if_try_scale_leaf": ("02102e1e", 2),
                "as_if_bf16": ("e3ff8f52", 2),
            }
        else:
            sites = {
                "as_if_mean_guard_leaf": ("488d7eff", 3),
                "as_if_try_scale_leaf": None,
            }
        assert set(sites) == set(image.functions)
        for name, site in sites.items():
            at = image.rodata[0]
            if site:
                start, size = image.functions[name]
                code = bytes.fromhex(site[0])
                at = image.data.index(code, start, start + size) + site[1]
            (Path(scratch) / name).mkdir()
            bad = flipped(library, at, Path(scratch) / name / library.name)
            text, code = compared_leaves(exe, bad, count)
            found = re.search(rf"^{name}: .* (\d+) differ$", text, re.MULTILINE)
            if code != 1 or not found or found[1] == "0":
                sys.exit(f"a wrong bit in {name} was not found: {text}")
            print("with a wrong bit:", found[0])
        text, code = compared_leaves(exe, library, count)
        print(text, end="")
        if code:
            sys.exit("failed")


def compared_leaves(exe, library, count):
    command = [exe, library, str(count)]
    done = subprocess.run(command, capture_output=True, text=True, check=False)
    return done.stdout + done.stderr, done.returncode


def mpfr(library, scale, jobs, only):
    sys.path.insert(0, str(ROOT / "tests/kernels/math64"))
    run = importlib.import_module("run")
    names = public()
    with tempfile.TemporaryDirectory() as scratch:
        tree = Path(scratch)
        library = Path(shutil.copy(library, tree))
        headers(names, tree)
        shutil.copytree(ROOT / "tests/kernels/math64", tree / "tests/kernels/math64")
        wanted = only or sorted({path.stem for *_, path in names})

        def one(name):
            exe = tree / name
            extra = [str(tree / "shim.c"), str(library), f"-Wl,-rpath,{library.parent}"]
            made = run.build(name, tree, exe, extra)
            if made.returncode:
                return 1, f"{name}: does not compile\n{made.stderr[-2000:]}"
            command = [exe, *([str(scale)] if scale else [])]
            done = subprocess.run(command, capture_output=True, text=True, check=False)
            return done.returncode, (done.stdout + done.stderr).strip()

        with ThreadPoolExecutor(jobs) as pool:
            results = list(pool.map(one, wanted))
    for _, text in results:
        print(text)
    failed = sum(code != 0 for code, _ in results)
    if failed:
        sys.exit(f"{failed} of {len(results)} failed")
    print(f"{len(results)} tests of tests/kernels/math64 pass with the image")


def sweep(target, library, threads, only):
    record = json.loads((ROOT / "tests/oracle/evidence/ports-full.json").read_text())[
        "x86-64"
    ]
    digest = hashlib.sha256((ROOT / target.headers).read_bytes()).hexdigest()
    if record["sources"][str(target.headers)] != digest:
        sys.exit(f"the archived digests are of another {target.headers}")
    pattern = re.compile(r"(\w+) .* scalar=(\w+)")
    rows = [image64.sure(pattern.fullmatch(row)) for row in record["results"]]
    wanted = {row[1]: row[2] for row in rows} | {"sincosf": "0" * 16}
    exported = {
        name[6:-3] for name in image64.boundary(target) if name.startswith("as_if_")
    }
    if set(wanted) != exported:
        sys.exit(f"the archive has other functions: {sorted(set(wanted) ^ exported)}")
    with tempfile.TemporaryDirectory() as scratch:
        exe = Path(scratch) / "image32"
        source = ROOT / "tests/isa/image32.c"
        command = ["clang", *FLAGS, "-pthread", source, "-lm", "-o", exe]
        subprocess.run(command, check=True)

        def digest_of(path, name):
            command = [exe, path, str(threads), name]
            done = subprocess.run(command, capture_output=True, text=True, check=False)
            found = re.fullmatch(
                r"\w+ inputs=4294967296 wrong=0 digest=(\w{16})\n", done.stdout
            )
            return found and found[1], (done.stdout + done.stderr).strip()

        # One wrong bit in a table has to change the digest, or the run counts for nothing.
        table = image64.Image(target, library).tables["ASIF_EXP2_HI"][0]
        (Path(scratch) / "bad").mkdir()
        bad = flipped(library, table + 4 * 21, Path(scratch) / "bad" / library.name)
        found, text = digest_of(bad, "exp2f")
        if not found or found == wanted["exp2f"]:
            sys.exit(f"a wrong table was not found: {text}")
        print("with a wrong table:", text, flush=True)
        failed = 0
        for name in only or wanted:
            found, text = digest_of(library, name)
            failed += found != wanted[name]
            print(
                text,
                "" if found == wanted[name] else f"WRONG: {wanted[name]}",
                flush=True,
            )
    if failed:
        sys.exit(f"{failed} of {len(only or wanted)} failed")
    archived = [name for name in only or wanted if name != "sincosf"]
    print(len(archived), "functions have the archived digest on all 2^32 inputs")
    if len(archived) < len(only or wanted):
        print("sincosf gives the results of sinf and cosf on all 2^32 inputs")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("command", choices=("defects", "compare", "mpfr", "sweep"))
    parser.add_argument("--arch", choices=sorted(image64.ARCHES), required=True)
    parser.add_argument(
        "--width",
        type=image64.width,
        choices=list(image64.WIDTHS),
        help="defects, compare: 64 without this",
    )
    parser.add_argument("--inputs", type=int, default=1_000_000)
    parser.add_argument(
        "--scale", type=int, help="mpfr: random inputs for each program"
    )
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("names", nargs="*", help="mpfr, sweep: these functions only")
    options = parser.parse_args()
    width = 32 if options.command == "sweep" else options.width or 64
    target = image64.Target(options.arch, width)
    if options.command == "defects":
        return defects(target)
    if not target.loads:
        sys.exit("this host cannot load the library")
    library = target.directory / target.library
    image64.check(target, library=library)
    if options.command == "compare" and width == "leaf":
        compare_leaves(target, options.inputs, library)
    elif options.command == "compare":
        compare(target, options.inputs, library, options.jobs)
    elif options.command == "mpfr":
        mpfr(library, options.scale, options.jobs, options.names)
    else:
        sweep(target, library, options.jobs, options.names)


if __name__ == "__main__":
    main()
