"""Replay the paired compiler trial, including the cases where speculation loses."""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

import mean_evidence as ref
import paired_evidence
import record
from record import digest, require

REFERENCE = Path(__file__).with_name("ordered-reference.json")
PIN = "aff7bfece1cb6217e3b47f7601d7e51191b5b05c9973b7efa1c445dc58b73475"
# Specify the exact trial order independently of ordered.schedule.
EXTRA = {"mixed": 128 * 2304, "merged": 16 * 2304}
CASES = {
    "d0": "ggml tile8 scale",
    "d1": "ggml tile8",
    "one": "ggml",
    "short": "tile8 scale",
    "head": "tile8",
    "wide": "ggml tile8 scale",
    "odd": "tile8",
    "stream": "ggml",
    "mixed": "tile8",
    "cliff": "tile8 scale",
    "merged": "tile8 scale tile-scale",
}


@dataclass(frozen=True)
class Plan:
    name: str
    archive: str
    libraries: str
    driver = "benchmarks/ordered.py"
    revision = "1f567dc636534e251f6180810def388b61c95415"
    artifacts = "43daede0b99c22dbec0f57bff400e1a428e1c6479b72063cff887973222aeff2"

    @property
    def options(self):
        return f"--cpu 14 --layout {self.name} --out .local/lead/optmean/{self.name}"

    @property
    def layouts(self):
        return (self.name,)


PLANS = (
    Plan(
        "ordered",
        "e2c33af84e7644c3fddd3ae4f7991a9baf9d29c6763ab3369219c6b121a8964a",
        "3077684160f10255dcdce3e26d4ecaa5ba04bd9a8ef14b690b98d8d61420a2a5",
    ),
    Plan(
        "ordered-alt",
        "9fd39a39ef0d03223d844fe7221dcfd40855a554a2a285acd94de25752672bd1",
        "c05cd18244c65e4ccfddad1365fdede15b6c04fbd1a789beba77d0e9cba822f4",
    ),
)


def schedule(plan):
    for seed in ref.SEEDS:
        for case, extras in CASES.items():
            n = EXTRA[case] if case in EXTRA else ref.CASES[case][0]
            for label in ("stock", "gcc", "guarded", *extras.split()):
                pair = {
                    "scale": "optimized-vs-observed",
                    "tile-scale": "tile8-vs-observed",
                }.get(label, label + "-vs-optimized")
                yield f"{plan.name}-{case}-{pair}-s{seed}", (case, n, seed)


def pins():
    data = REFERENCE.read_bytes()
    require(digest(data) == PIN, "changed mixture references")
    ids = json.loads(data, object_pairs_hook=record.unique_fields)
    require(
        set(ids) == {f"{s}/{c}" for s in ref.SEEDS for c in EXTRA},
        "incomplete mixture matrix",
    )
    for case, n in EXTRA.items():
        rows = [ids[f"{s}/{case}"] for s in ref.SEEDS]
        require(all(v[0] == n and len(v) == 3 for v in rows), "mixture extent")
        require(len({v[1] for v in rows}) == 3, "seed inputs")
    return ref.pins() | ids


def regenerate(root):
    import mean
    import ordered

    ids = pins()
    ref.regenerate(root, ids)
    for seed in ref.SEEDS:
        cases = ordered.extra(
            mean.synthetic("wide", seed), mean.synthetic("cliff", seed)
        )
        require(cases.keys() == EXTRA.keys(), "missing mixture")
        for case, w in cases.items():
            # Independently regenerate all mixed output rows from the
            # spliced inputs. Do not trust the spliced reference itself.
            y = mean.answer(w.x, 2304)
            require(
                w.y == y
                and ids[f"{seed}/{case}"] == [len(w.x) // 4, w.source(), digest(y)],
                ("regeneration", seed, case),
            )


# Compiler used for the post-x87 replay only. The archived compiler stays
# pinned by the plan, including the complete old artifact map. Keep the
# replay pins separate from that map. No *timed* object changes here.
REPLAY_COMPILER = {
    "llvm/OrderedMean.cpp": "bdfe586924aae7fa0ff84f400955eecc1e43ff71545cb965acace0d81efa028c",
    "llvm/ordered.mk": "a1bc16fbcfcdf6c550099d448a741fdc568b34cfc358cef26454825acd2ef604",
    "llvm/HardwareFP.h": "f0dbea71988fd74db45f0040d73ce2ba7ab5df0b4346699865124c67dc3991c3",
    "llvm/OrderedTarget.h": "c4637c60bdedf92b34c432659e96d577744c963472233288ec7b2da218f98f96",
    "build/OrderedMean.so": "597bd4cb81dee9dbf30e504b305fb450c2bf75ea8beb57fdc6be3932a8a1a977",
}


def current(files, objects):
    m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
    # Check implementation and driver files. Top-level build graph and
    # global options are archived at the measured revision. --objects
    # additionally checks their compiled consequences on the study host.
    inputs = m["artifacts"] | REPLAY_COMPILER
    for path, sha in inputs.items():
        if (
            path.startswith(("benchmarks/", "tests/", "kernels/", "llvm/"))
            and path != "llvm/targets.mk"
        ):
            require(
                digest(Path(path).read_bytes()) == sha,
                f"historical source differs {path}",
            )
    if objects:
        import ordered

        built = ordered.files()
        for path, sha in inputs.items():
            if path.startswith("build/") or path == "ggml.h":
                require(built[path] == sha, f"rebuilt artifact differs {path}")
        for path, info in m["libraries"].items():
            require(
                digest(Path(path).read_bytes()) == info["sha256"],
                f"rebuilt library differs {path}",
            )


def study(plan, files):
    ids = pins()

    def hashes(n, seed, case):
        reference = ids[f"{seed}/{case}"]
        require(reference[0] == n, "observation size")
        return reference[1:]

    m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
    body = [
        m["artifacts"][f"build/loop-{a}.o.body"]
        for a in ("stock", "prepared", "gcc", "optimized")
    ]
    require(body[0] == body[1] and len(set(body)) == 3, "preparation control")
    result = paired_evidence.study(
        plan,
        files,
        plan.driver,
        schedule,
        hashes,
        observed_cpus=[f"cpu{i}" for i in range(32)],
        gcc="gcc (GCC) 16.2.0",
    )
    record.validate(files)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--historical", action="store_true", help="Only check archived data")
    p.add_argument("--objects", action="store_true", help="Compare rebuilt binaries")
    p.add_argument(
        "--full", type=Path, metavar="CPU_CAPTURE", help="Also check private inputs"
    )
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    require(
        not (args.historical and (args.full or args.objects)), "historical mode only"
    )
    for plan in PLANS:
        path = ref.ROOT / (plan.name + ".tar.gz")
        require(digest(path.read_bytes()) == plan.archive, "archive identity")
        files = record.load(path)
        stats, losses = study(plan, files)
        if not args.historical:
            current(files, args.objects)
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
        print("Historical compiler timings matched the frozen experiment")
        return
    regenerate(args.full)
    print(
        "Ordered compiler timings checked against archived inputs and replay compiler sources in both link orders"
    )
    if args.full:
        print("Compiler trial CPU captures matched the integer oracle")
    if args.objects:
        print(
            "Rebuilt with the pinned replay plugin. All timed objects and linked timers matched the recorded bytes"
        )


if __name__ == "__main__":
    main()
