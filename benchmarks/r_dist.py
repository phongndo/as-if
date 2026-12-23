"""Time R's dist() with many pairs summed side by side, inside one R process.

See r-dist-plan.md. --check compares every output without timing. R 4.6.2 and the arms come from
benchmarks/r_dist/build.sh. An arm is a copy of the stats library. Both arms of a pair are
loaded into the same R, and only the C function behind dist() differs.
"""

import argparse
import ctypes as ct
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from fresh import fresh_libraries
from trial import Buffer, Session, digest

BUILD = Path("build/r-dist")
HOME = BUILD / "R-4.6.2"
SOURCE = Path(__file__).with_name("r_dist")
SEEDS = (11, 29, 47)
TARGETS = ("v1", "v3")
ALTS = ("", "-alt")

SETUP = r"""
suppressPackageStartupMessages(library(stats))
norm <- function(n, p) matrix(rnorm(n * p), n, p)
holes <- function(x, q) { x[sample(length(x), length(x) * q)] <- NA; x }
ones <- function(n, p, q) matrix((runif(n * p) < q) + 0, n, p)
arm <- function(file) { # stats::dist with the C function of another copy of the library
  e <- new.env(parent = asNamespace("stats"))
  e$C_Cdist <- getNativeSymbolInfo("Cdist", dyn.load(file))
  f <- stats::dist; environment(f) <- e
  compiler::cmpfun(f) } # a new environment drops the byte code, and R would restore it for the first arm only
tree <- function(x, D, link = "complete") { h <- hclust(D(x), link); c(h$merge, h$height, h$order) }
heat <- function(x, D) { pdf(NULL); on.exit(dev.off()); unlist(heatmap(x, distfun = D)[1:2]) }
arms <- list(); data <- list(); f <- list()
last <- NULL
run <- function(case, name, k) { D <- arms[[name]]; g <- f[[case]]; x <- data[[case]]
  for (i in seq_len(k)) r <- g(x, D); last <<- r; NULL } # the driver reads last, untimed
"""
# Name, data and call. D is the dist() of the arm, x the data. A group takes 20 to 40 seconds
# with all seeds. It is one part of a session for each target and link order.
GROUPS = (
    (("dist", "norm(2500, 50)", "D(x)"),),
    (("tree", "norm(2500, 50)", "tree(x, D)"),),
    (
        ("d2000x100", "norm(2000, 100)", "D(x)"),
        ("d500x1000", "norm(500, 1000)", "D(x)"),
    ),
    (
        ("d256x1024", "norm(256, 1024)", "D(x)"),
        ("d100x20000", "norm(100, 20000)", "D(x)"),
        ("d2000x10", "norm(2000, 10)", "D(x)"),
    ),
    (
        ("d1000x2", "norm(1000, 2)", "D(x)"),
        ("d50x4", "norm(50, 4)", "D(x)"),
        ("d20x3", "norm(20, 3)", "D(x)"),
        ("d10x5", "norm(10, 5)", "D(x)"),
        ("d3x4", "norm(3, 4)", "D(x)"),
        ("iris", "as.matrix(iris[1:4])", "tree(x, D)"),
        ("quakes", "scale(as.matrix(quakes))", 'tree(x, D, "average")'),
    ),
    (
        ("maximum", "norm(1000, 100)", 'D(x, "maximum")'),
        ("manhattan", "norm(1000, 100)", 'D(x, "manhattan")'),
        ("canberra", "norm(300, 100)", 'D(x, "canberra")'),
        ("binary", "ones(500, 100, 0.5)", 'D(x, "binary")'),
        ("binary-sparse", "ones(500, 100, 0.05)", 'D(x, "binary")'),
    ),
    (
        ("na", "holes(norm(1000, 100), 0.01)", "D(x)"),
        ("na-few", "holes(norm(1000, 100), 4e-5)", "D(x)"),
        ("na-manhattan", "holes(norm(1000, 100), 0.01)", 'D(x, "manhattan")'),
        ("na-binary", "holes(ones(300, 100, 0.5), 0.01)", 'D(x, "binary")'),
    ),
    (
        ("heatmap", "norm(500, 50)", "heat(x, D)"),
        ("cmdscale", "norm(300, 20)", "cmdscale(D(x))"),
        ("minkowski", "norm(200, 20)", 'D(x, "minkowski", p = 3)'),
    ),
)
CASES = tuple(c for group in GROUPS for c in group)
# The patch leaves these to R's own loop, so it can only lose there. The driver checks that
# the loop is the same code in both arms.
DECLINED = {
    "canberra": "R_canberra",
    "minkowski": "R_minkowski",
    "na-binary": "R_dist_binary",
    "d3x4": "R_euclidean",
}
PARTS = len(TARGETS) * len(ALTS) * len(GROUPS)


def plan(part=None):
    """Targets and link orders with their cases: those of one part, or all."""
    whole = [(t, alt, group) for t in TARGETS for alt in ALTS for group in GROUPS]
    return whole if part is None else [whole[part]]


class R:
    """One embedded R. It can be started once per process."""

    def __init__(self, home):
        home = home.resolve()
        os.environ["R_HOME"] = str(home)
        self.lib = lib = ct.CDLL(str(home / "lib/libR.so"), ct.RTLD_GLOBAL)
        ptr = ct.c_void_p
        for name, result, arguments in (
            ("Rf_mkString", ptr, [ct.c_char_p]),
            ("Rf_protect", ptr, [ptr]),
            ("Rf_unprotect", None, [ct.c_int]),
            ("R_ParseEvalString", ptr, [ct.c_char_p, ptr]),
            ("R_tryEval", ptr, [ptr, ptr, ct.POINTER(ct.c_int)]),
            ("Rf_length", ct.c_int, [ptr]),
            ("REAL", ptr, [ptr]),
        ):
            f = getattr(lib, name)
            f.restype, f.argtypes = result, arguments
        argv = [b"R", b"--no-save", b"--no-restore", b"--vanilla", b"--quiet"]
        lib.Rf_initEmbeddedR(len(argv), (ct.c_char_p * len(argv))(*argv))
        self.env = ptr.in_dll(lib, "R_GlobalEnv")

    def __call__(self, code):
        """Evaluate code. An R error ends the session."""
        status = ct.c_int(0)
        value = self.lib.R_tryEval(self.parse(code), self.env, ct.byref(status))
        if status.value:
            raise ValueError(f"R: {code[:80]}")
        return value

    def parse(self, code):
        # quote() gives the call itself, which stays protected
        call = self.lib.R_ParseEvalString(f"quote({code})".encode(), self.env)
        return self.lib.Rf_protect(call)

    def words(self, value):
        return ct.string_at(self.lib.REAL(value), 8 * self.lib.Rf_length(value))

    def measure(self, case, name, reps, out):
        """Total ns for reps calls. The result goes to out outside the timed region."""
        call = self.parse(f'run("{case}", "{name}", {reps}L)')
        self("gc(FALSE)")
        status = ct.c_int(0)
        start = time.perf_counter_ns()
        self.lib.R_tryEval(call, self.env, ct.byref(status))
        elapsed = time.perf_counter_ns() - start
        if status.value:
            raise ValueError(f"R: {case} {name}")
        data = self.words(self("as.double(last)"))
        if len(data) != len(out.view):
            raise ValueError(f"{case} {name}: {len(data)} bytes")
        out.view[:] = data
        self.lib.Rf_unprotect(3)
        return elapsed


def restart():
    """libR.so and libRblas.so need each other, so the loader must know their directory at the start."""
    lib = str((HOME / "lib").resolve())
    if os.environ.get("LD_LIBRARY_PATH") != lib:
        os.environ["LD_LIBRARY_PATH"] = lib
        os.execv(sys.executable, [sys.executable, *sys.orig_argv[1:]])


def built():
    """The digests of the build. An error if a source or a built file has changed since."""
    stamp = {}
    for line in (BUILD / "SHA256SUMS").read_text().splitlines():
        want, name = line.split()
        path = (SOURCE if name in ("build.sh", "dist.patch") else BUILD) / name
        if digest(path.read_bytes()) != want:
            raise ValueError(f"{path} is not that of the build, run build.sh again")
        stamp[name] = want
    if not {"build.sh", "dist.patch"} < stamp.keys():
        raise ValueError("incomplete stamp")
    return stamp


def tool(*args):
    return subprocess.run(args, capture_output=True, check=True).stdout


def code(path, name):
    """The instructions of a function without the labels of its constants, and their bytes."""
    text = tool("objdump", "-dr", "--no-show-raw-insn", "--no-addresses", path).decode()
    found = re.search(rf"^<{name}>:\n(.*?)(?:\n\n|\Z)", text, re.DOTALL | re.MULTILINE)
    if not found:
        raise ValueError(f"no {name} in {path}")
    label = r"([0-9a-f]+) .* (\.rodata\S*)\t[0-9a-f]+ (\.LC\d+)"
    places = {}
    for line in tool("objdump", "-t", path).decode().splitlines():
        if m := re.fullmatch(label, line):
            places[m[3]] = m[2], int(m[1], 16)
    constants = []
    for m in re.finditer(r"\.LC\d+", found[1]):
        section, at = places[m[0]]
        data = tool("objcopy", "-O", "binary", "-j", section, path, "/dev/stdout")[at:]
        size = re.fullmatch(r"\.rodata\.cst(\d+)", section)
        constants.append(data[: int(size[1]) if size else data.index(0) + 1])
    body = re.sub(r"\.LC\d+", "constant", found[1])
    if re.search(r"R_X86_64_\w+\s+\.", body):
        raise ValueError(f"{name}: a constant without a label")
    return body, constants


def same_code(old, new, name):
    """Whether a function has the same instructions and reads the same constants in two objects.

    GCC may store a constant as the first part of a longer one. The instruction reads no more
    than the shorter of the two, so only their common length counts.
    """
    (a, x), (b, y) = code(old, name), code(new, name)
    return a == b and all(c[: len(d)] == d[: len(c)] for c, d in zip(x, y, strict=True))


def same_loops(target):
    """The declined cases of a target whose loop is the same code in both arms."""
    old, new = (BUILD / f"{target}-{a}.o" for a in ("stock", "patch"))
    return sorted(
        f"{target}-{c}" for c, f in DECLINED.items() if same_code(old, new, f)
    )


def libraries(todo):
    names = dict.fromkeys(
        f"rdist-{t}-{a}{alt}.so" for t, alt, _ in todo for a in ("stock", "patch")
    )
    return [BUILD / name for name in names]


def load(r, copy, name):
    """R finds the entry point by the name of the file, so every copy is opened as stats.so."""
    link = copy.with_suffix(".d") / "stats.so"
    if link.exists():  # by an earlier group
        return
    link.parent.mkdir()
    link.symlink_to(copy.resolve())
    r(f'arms[["{name}"]] <- arm("{link.absolute()}")')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument(
        "--only", nargs="*", help="names of cases, with --exploratory or --check"
    )
    p.add_argument("--part", type=int, help=f"0 to {PARTS - 1}, see parts.py")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if a.only and a.out and not a.exploratory:
        p.error("a session runs every case")
    if a.part is not None and not 0 <= a.part < PARTS:
        p.error("no such part")
    restart()
    stamp = built()
    todo = [
        (t, alt, cases)
        for t, alt, group in plan(a.part)
        if (cases := [c for c in group if not a.only or c[0] in a.only])
    ]
    loops = [c for t in dict.fromkeys(t for t, _, _ in todo) for c in same_loops(t)]
    with fresh_libraries(libraries(todo), SEEDS) as copies:
        session = None
        if a.out:
            session = Session(a.out, a.cpu, copies.paths, a.exploratory)
            session.metadata["artifacts"] = stamp
            session.metadata["controls"] = loops
        r = R(HOME)
        r(f"eval(parse(text = {json.dumps(SETUP)}), globalenv())")
        for name, _, call in CASES:
            r(f'f[["{name}"]] <- function(x, D) {call}')
        drive(session, r, copies, todo)
        if session:
            session.finish()
    if a.check:
        print("every call returns the bytes of stock R")


def drive(session, r, copies, todo):
    for target, alt, cases in todo:
        for seed in SEEDS:
            compare(session, r, copies, target, alt, seed, cases)


def compare(session, r, copies, target, alt, seed, cases):
    """One seed: other data and fresh copies of the libraries."""
    arms = {a: f"{target}-{a}{alt}-s{seed}" for a in ("stock", "patch")}
    for a, name in arms.items():
        load(r, copies.path(f"rdist-{target}-{a}{alt}.so", seed), name)
    for name, data, _ in cases:
        r(f'{{ set.seed({seed}); data[["{name}"]] <- {data} }}')
        source = digest(r.words(r(f'as.double(data[["{name}"]])')))
        r(f'run("{name}", "{arms["stock"]}", 1L)')
        want = r.words(r("as.double(last)"))
        out = Buffer(len(want))

        def measure(arm, reps, case=name, to=out):
            return r.measure(case, arms[arm], reps, to)

        if session:
            session.pair(
                f"bench-rdist{alt}", seed, f"{target}-{name}", source, want, out,
                "stock", "patch", measure, units=1,
            )  # fmt: skip
        else:
            for arm in arms:
                out.view[:] = bytes(255 - b for b in want)
                measure(arm, 1)
                if out.view != want:
                    raise ValueError(
                        f"{target}{alt} {name} {arm} seed {seed}: outputs differ"
                    )
        r(f'{{ data[["{name}"]] <- NULL; gc(FALSE) }}')


if __name__ == "__main__":
    main()
