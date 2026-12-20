"""Paired packed BF16 timings, Linux x86-64 only. See bf16-plan.md."""

import argparse
import ctypes as ct
from pathlib import Path

from trial import Buffer, Session, digest

CANDIDATE = "as_if_bf16_row"
CODE = "dbdde472aec78b02ead9645ca3e6275cdf6537b0c99730cce258f2eb8483fea9"
BASE = Path("build/llama/bin/libggml-base.so")
CPU = Path("build/llama/bin/libggml-cpu.so")
GGML = ("ggml_cpu_fp32_to_bf16", "ggml_fp32_to_bf16_row_ref", "ggml_fp32_to_bf16_row")


def confirm(suite):
    common = ["as_if_row", "packed_integer"]
    if suite == "primary":
        yield (
            4096,
            0,
            0,
            common
            + [
                *GGML,
                "packed_flush",
                "packed_lift",
                "packed_adaptive",
                "pair128",
                "probe64",
            ],
        )
    elif suite == "controls":
        for n, off, kind in [
            (33, 0, 0),
            (4099, 1, 3),
            (4096, 0, 1),
            (4096, 0, 2),
            (576, 0, 0),
            (1536, 0, 0),
        ]:
            yield n, off, kind, common + [GGML[0], "packed_lift"]
    elif suite == "stream":
        yield 16777216, 0, 0, common


def run(lib, session, label, n, offset, kind, seed, pairs, external):
    src = Buffer(4 * n, 4 * offset)
    dst = Buffer(2 * n, 2 * offset)
    oracle = Buffer(2 * n)
    lib.inputs(src.ptr, oracle.ptr, n, seed, kind)
    src_hash = digest(src.view)
    workload = f"{n}-o{offset}-k{kind}"

    def measure(k, reps):
        fn = external[k] if k in external else getattr(lib, k)
        return lib.measure(fn, src.ptr, dst.ptr, n, reps)

    for baseline, name in pairs:
        session.pair(
            label,
            seed,
            workload,
            src_hash,
            oracle.view,
            dst,
            baseline,
            name,
            measure,
            units=n,
            logical_bytes=6,
        )
    if digest(src.view) != src_hash:
        raise ValueError("input mutated")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--explore", action="store_true")
    group.add_argument("--suite", choices=["primary", "controls", "stream"])
    args = p.parse_args()
    flags = set(Path("/proc/cpuinfo").read_text().split())
    if (
        not {"avx512f", "avx512dq", "avx512bw", "avx512vl", "avx512_bf16", "bmi2"}
        <= flags
    ):
        p.error("requires native AVX-512 BF16 host")
    libraries = [Path("build/bench-bf16.so")]
    if not args.explore:
        libraries.append(Path("build/bench-bf16-alt.so"))
    extra = [BASE, CPU] if args.suite in ("primary", "controls") else []
    session = Session(args.out, args.cpu, libraries + extra, args.explore)
    external = {}
    if extra:
        base, cpu = [ct.CDLL(str(f.resolve())) for f in extra]
        external = {
            name: getattr(cpu if name == GGML[0] else base, name) for name in GGML
        }
    for path in libraries:
        lib = ct.CDLL(str(path.resolve()))
        if digest(ct.string_at(getattr(lib, CANDIDATE), 316)) != CODE:
            session.reject(f"unexpected mapped candidate at {path}")
        lib.inputs.argtypes = [
            ct.c_void_p,
            ct.c_void_p,
            ct.c_size_t,
            ct.c_uint,
            ct.c_uint,
        ]
        lib.inputs.restype = None
        lib.measure.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t] * 2
        lib.measure.restype = ct.c_uint64
        if args.explore:
            for n, off, kind in [
                (4096, 0, 0),
                (4096, 0, 1),
                (4096, 0, 2),
                (4099, 1, 3),
                (33, 0, 0),
                (65536, 0, 0),
            ]:
                names = [
                    "packed_integer",
                    "packed_lift",
                    "packed_single",
                    "packed_adaptive",
                ]
                names += [
                    "pair32",
                    "pair64",
                    "pair128",
                    "pair256",
                    "single64",
                    "single128",
                    "probe32",
                    "probe64",
                    "probe128",
                    "as_if_bf16_row",
                ]
                if kind < 2:
                    names.append("packed_flush")
                run(
                    lib,
                    session,
                    path.stem,
                    n,
                    off,
                    kind,
                    17,
                    [("as_if_row", name) for name in names],
                    external,
                )
        else:
            for n, off, kind, baselines in confirm(args.suite):
                for seed in (11, 29, 47):
                    run(
                        lib,
                        session,
                        path.stem,
                        n,
                        off,
                        kind,
                        seed,
                        [(b, CANDIDATE) for b in baselines],
                        external,
                    )
    session.finish()


if __name__ == "__main__":
    main()
