"""Print build.ninja for the driver. build.sh calls it in the build folder and gives the paths on stdin."""

import re
import sys
from pathlib import Path

RULES = """
flags = -std=c++20 -O1 -w -fPIC -DNDEBUG -DEIGEN_MPL2_ONLY -DEIGEN_MAX_ALIGN_BYTES=64 -D_GNU_SOURCE -ffunction-sections -fdata-sections
rule cc
  command = $cxx $flags $extra $includes -MMD -MF $out.d -c $in -o $out
  depfile = $out.d
  deps = gcc
rule c
  command = $cxx -x c -O1 -w -fPIC -c $in -o $out
rule ar
  command = rm -f $out && ar rcs $out $in
rule link
  command = $cxx -fuse-ld=lld --ld-path=$lld -Wl,--gc-sections $in -Wl,--start-group $archives -Wl,--end-group $$(ls $absl/libabsl_*.so) $libs -o $out
"""
PASSES = "xla/backends/gpu/hlo/transforms"
PAIR = ("sort_rewriter", "scatter_determinism_expander")
RE2 = [
    "bitmap256",
    "bitstate",
    "compile",
    "dfa",
    "filtered_re2",
    "mimics_pcre",
    "nfa",
    "onepass",
    "parse",
    "perl_groups",
    "prefilter",
    "prefilter_tree",
    "prog",
    "re2",
    "regexp",
    "set",
    "simplify",
    "tostring",
    "unicode_casefold",
    "unicode_groups",
]
HASH = {
    "arch_specific": "",
    "instruction_sets": "",
    "os_specific": "",
    "hh_portable": "",
    "hh_sse41": "-msse4.1",
    "hh_avx2": "-mavx2",
}


def objects(tag, sources, extra=None):
    made = []
    for source in sources:
        out = f"obj/{tag}/{re.sub(r'[^\w.]', '_', source)}.o"
        print(f"build {out}: cc {source}")
        if extra and extra(source):
            print(f"  extra = {extra(source)}")
        made.append(out)
    return made


def main():
    print(sys.stdin.read() + RULES)
    lines = Path("sources.txt").read_text().split()
    generated = [f"gen/{p[:-6]}.pb.cc" for p in lines if p.endswith(".proto")]
    passes = [f"{PASSES}/{p}.cc" for p in PAIR]
    xla = [f"xla/{p}" for p in lines if p.endswith(".cc") and p not in passes]
    lists = Path("dep/protobuf/src/file_lists.cmake").read_text()
    found = re.search(r"set\(libprotobuf_srcs(.*?)\n\)", lists, re.DOTALL)
    assert found
    protobuf = [
        f"dep/protobuf/{p}"
        for p in re.findall(r"\$\{protobuf_SOURCE_DIR\}/(\S+\.cc)", found[1])
        if not p.endswith(("gzip_stream.cc", "io_win32.cc"))
    ]
    re2 = [f"$re2/re2/{n}.cc" for n in RE2]
    re2 += [f"$re2/util/{n}.cc" for n in ("rune", "strutil")]
    archives = {
        "protobuf": objects("protobuf", protobuf) + ["obj/utf8.o"],
        "re2": objects("re2", re2),
        "hash": objects(
            "hash",
            [f"dep/highwayhash/highwayhash/{n}.cc" for n in HASH],
            lambda s: HASH[Path(s).stem],
        ),
        "xla": objects(
            "xla",
            xla,
            lambda s: (
                "-DLIBNVPTXCOMPILER_SUPPORT=false"
                if s.endswith("ptx_compiler_support.cc")
                else ""
            ),
        ),
    }
    print("build obj/utf8.o: c dep/protobuf/third_party/utf8_range/utf8_range.c")
    for name, files in archives.items():
        print(f"build obj/lib{name}.a: ar {' '.join(files)}")
    made = " ".join(f"obj/lib{name}.a" for name in archives)
    # Descriptors register themselves, so the generated files are linked whole.
    whole = objects("gen", generated) + objects("opt", ["opt.cc"])
    new = objects("new", [f"xla/{p}" for p in passes])
    programs = {"opt": new, "opt-main": objects("main", [f"main/{p}.cc" for p in PAIR])}
    for folder in sorted(Path("bad").iterdir()):
        rest = [
            o
            for o, p in zip(new, PAIR, strict=True)
            if not (folder / f"{p}.cc").exists()
        ]
        bad = [str(p) for p in sorted(folder.iterdir())]
        programs[f"bad-{folder.name}"] = objects(f"bad/{folder.name}", bad) + rest
    for name, files in programs.items():
        print(f"build {name}: link {' '.join(files + whole)} | {made}")
        print(f"  archives = {made}")


if __name__ == "__main__":
    main()
