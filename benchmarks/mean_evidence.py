"""Replay the ordered RMSNorm measurements. No accelerator or model is required."""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

import paired_evidence
import record
from driver_history import before_utc_change
from record import digest, require

ROOT = Path(__file__).with_name("evidence")
REFERENCE = Path(__file__).with_name("mean-reference.json")
PIN = "4444e14177d185972b77c8b8ccd870974a3835d1c6ca26f96a8475ea946bd946"
SEEDS = (11, 29, 47)
# Explicitly specify the matrix independently of the timing driver.
CASES = {
    "d0": (1081344, "ggml serial tile8"),
    "d1": (1081344, "ggml tile8"),
    "one": (2304, "ggml serial"),
    "short": (32 * 128, "serial tile8 tile16"),
    "head": (128 * 128, "serial tile8 tile16"),
    "wide": (2304 * 128, "ggml serial tile8 tile16"),
    "odd": (2309 * 131, "serial tile8 tile16"),
    "cliff": (2304 * 16, "ggml serial tile8"),
    "stream": (4096 * 512 * 5, "serial"),
}


@dataclass(frozen=True)
class Plan:
    name: str
    archive: str
    libraries: str
    driver = "benchmarks/mean.py"
    revision = "27bd51757de67f5cc21679720302e1d6bd1ad63c"
    artifacts = "49d97636618e5b36e755c0415e0d811aa140f5e84707f23cb511b7d8a5cf10f1"

    @property
    def options(self):
        return f"--cpu 14 --layout {self.name} --out .local/lead/mean/{self.name}"

    @property
    def layouts(self):
        return (self.name,)


PLANS = (
    Plan(
        "mean",
        "3dbbb83a89c0bcf4ef53caa84d3073f98c416ce499110fa551a12d5992ab7fb0",
        "9baae7afe4ecd87965489496e356ce7ec6d2cfc114a9c78531106dde78f3bc7d",
    ),
    Plan(
        "mean-alt",
        "d01b9146ced9396c02fb81a06acc7c8e0a92794e406cf4455dd94785f080648b",
        "f5f88e56f50c25a8c2c4f5d776bb91e68dbbfde035775c1a3bef1135d758def5",
    ),
)


def schedule(plan):
    for seed in SEEDS:
        for case, (n, bases) in CASES.items():
            for b in bases.split():
                yield f"{plan.name}-{case}-{b}-vs-guarded-s{seed}", (case, n, seed)


def pins():
    data = REFERENCE.read_bytes()
    require(digest(data) == PIN, "changed RMSNorm orders or inputs")
    ids = json.loads(data, object_pairs_hook=record.unique_fields)
    require(
        set(ids) == {f"{s}/{c}" for s in SEEDS for c in CASES},
        "incomplete oracle matrix",
    )
    for case, (n, _) in CASES.items():
        rows = [ids[f"{s}/{case}"] for s in SEEDS]
        require(all(v[0] == n and len(v) == 3 for v in rows), "reference extent")
        require(
            len({v[1] for v in rows}) == (1 if case in ("d0", "d1") else 3),
            "seed inputs",
        )
    return ids


def regenerate(root, ids):
    import mean

    for seed in SEEDS:
        for case in CASES:
            if case in ("d0", "d1"):
                if not root or seed != SEEDS[0]:
                    continue
                w = mean.capture(root, case)
            else:
                w = mean.synthetic(case, seed)
            require(
                ids[f"{seed}/{case}"] == [len(w.x) // 4, w.source(), digest(w.y)],
                ("regeneration", seed, case),
            )


def measured_header(path, data):
    if path == "kernels/square_mean.h":
        # This exact exclusion was added after both ordered studies.
        # It cannot change the preprocessed kernel on the measured Zen 5.
        check = b"""#if (defined(__x86_64__) || defined(__i386__)) && !defined(__SSE2_MATH__)
#error "Ordered reductions on x86 require SSE2 arithmetic"
#endif

"""
        require(
            data.count(check + b"#if defined(__FAST_MATH__)") == 1,
            "missing or changed x87 exclusion",
        )
        return data.replace(check, b"")
    return data


def measured_source(path, data):
    return measured_header(path, before_utc_change(path, data))


def measured_bytes(path, data):
    # The benchmark revision staged the checked header with cp. Recreate
    # exactly that line for the archive digest after the read-only fix.
    # Offset no other changes, even to the compile or link recipes.
    if path == "benchmarks/mean.mk":
        return data.replace(
            b'\tinstall -m 644 "$(GGML_INCLUDE)/ggml.h" build/mean-abi/ggml.h\n',
            b'\tcp "$(GGML_INCLUDE)/ggml.h" build/mean-abi/ggml.h\n',
            1,
        )
    return measured_source(path, data)


def verify_objects(manifest, rebuilt):
    for path, sha in manifest["artifacts"].items():
        if path.startswith("build/") or path == "ggml.h":
            require(rebuilt[path] == sha, f"rebuilt artifact differs {path}")
    for path, info in manifest["libraries"].items():
        require(
            digest(Path(path).read_bytes()) == info["sha256"],
            f"rebuilt library differs {path}",
        )


def current(files, objects=False):
    m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
    for p, sha in m["artifacts"].items():
        if p.startswith(("kernels/", "benchmarks/", "tests/")):
            require(
                digest(measured_bytes(p, Path(p).read_bytes())) == sha,
                f"historical source differs {p}",
            )

    if objects:
        import mean

        verify_objects(m, mean.artifacts())


def study(plan, files):
    ids = pins()

    def hashes(n, seed, case):
        k = f"{seed}/{case}"
        require(ids[k][0] == n, "observation size")
        return ids[k][1:]

    result = paired_evidence.study(
        plan,
        files,
        plan.driver,
        schedule,
        hashes,
        observed_cpus=[f"cpu{i}" for i in range(32)],
    )
    record.validate(files)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--historical",
        action="store_true",
        help="Check frozen evidence without claiming source correspondence",
    )
    p.add_argument(
        "--full",
        type=Path,
        metavar="CPU_CAPTURE",
        help="Also replay the two private tap files",
    )
    p.add_argument(
        "--objects", action="store_true", help="Compare rebuilt objects and timers"
    )
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    require(
        not ((args.full or args.objects) and args.historical),
        "regeneration requires the matching implementation",
    )
    for plan in PLANS:
        path = ROOT / (plan.name + ".tar.gz")
        require(digest(path.read_bytes()) == plan.archive, "archive identity")
        files = record.load(path)
        if not args.historical:
            current(files, args.objects)
        stats, losses = study(plan, files)
        if args.show:
            for key, v in stats.items():
                print(
                    key,
                    v["baseline_ns_per_unit"],
                    v["candidate_ns_per_unit"],
                    v["median_speedup"],
                    *v["bootstrap_95"],
                    *losses[key],
                )
    if args.historical:
        print("Historical RMSNorm timings verified against the frozen experiment")
        return
    regenerate(args.full, pins())
    print(
        "RMSNorm timings matched sources after restoring staging, UTC reads and pre-x87-check header, schedules, synthetic replay and both link orders"
    )
    if args.objects:
        print("RMSNorm rebuilt objects and linked timers matched the recorded bytes")
    if args.full:
        print("RMSNorm CPU capture inputs and output words matched the integer oracle")


if __name__ == "__main__":
    main()
