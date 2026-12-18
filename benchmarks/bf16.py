"""Paired packed BF16 timings, Linux x86-64 only. See bf16-plan.md."""

import argparse
import ctypes as ct
from pathlib import Path

from trial import Buffer, Session, digest


def run(lib, session, label, n, offset, kind, seed, baseline, candidates):
    src = Buffer(4*n, 4*offset)
    dst = Buffer(2*n, 2*offset)
    oracle = Buffer(2*n)
    lib.inputs(src.ptr, oracle.ptr, n, seed, kind)
    src_hash = digest(src.view)
    workload = f"{n}-o{offset}-k{kind}"
    for name in candidates:
        session.pair(label, seed, workload, src_hash, oracle.view, dst, baseline, name,
                     lambda k, reps: lib.measure(getattr(lib, k), src.ptr, dst.ptr, n, reps),
                     units=n, logical_bytes=6)
    if digest(src.view) != src_hash:
        raise ValueError("input mutated")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--explore", action="store_true")
    args = p.parse_args()
    flags = set(Path("/proc/cpuinfo").read_text().split())
    if not {"avx512f", "avx512dq", "avx512bw", "avx512vl", "avx512_bf16", "bmi2"} <= flags:
        p.error("requires native AVX-512 BF16 host")
    libraries = [Path("build/bench-bf16.so")]
    session = Session(args.out, args.cpu, libraries, args.explore)
    for path in libraries:
        lib = ct.CDLL(str(path.resolve()))
        lib.inputs.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_uint]
        lib.inputs.restype = None
        lib.measure.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t] * 2
        lib.measure.restype = ct.c_uint64
        if args.explore:
            for n, off, kind in [(4096, 0, 0), (4096, 0, 1), (4096, 0, 2),
                                 (4099, 1, 3), (33, 0, 0), (65536, 0, 0)]:
                names = ["packed_integer", "packed_lift", "packed_single", "packed_adaptive"]
                names += ["pair32", "pair64", "pair128", "pair256", "single64", "single128",
                          "probe32", "probe64", "probe128", "as_if_bf16_row"]
                if kind < 2:
                    names.append("packed_flush")
                run(lib, session, path.stem, n, off, kind, 17, "as_if_row", names)
        else:
            p.error("no candidate frozen yet; use --explore")


if __name__ == "__main__":
    main()
