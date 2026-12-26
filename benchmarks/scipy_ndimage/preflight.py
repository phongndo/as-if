"""Compare all extension outputs, direct references and complete SSIM maps."""

import json
from itertools import product

from record import require
from trial import digest

from scipy_ndimage import bindings, plan, visit_controls
from scipy_ndimage.linked_build import ROOT
from scipy_ndimage.scenes import SCENES, SEEDS, make
from scipy_ndimage.visits import Trace, predict


def compare(case, seed, work, binding):
    """Two public calls, plus the full-map SSIM call when applicable."""
    source = work.digest()
    binding.select()
    trace = Trace(binding.lib, predict(work.spec)) if binding.checked else None
    if trace:
        trace.reset()
    words = work.encode(work.call())
    detail = work.verify()
    binding.check()
    if trace:
        trace.finish(3 if work.spec.kind == "ssim" else 2)
    require(work.digest() == source, "changed input after reference call")
    return plan.input_record(
        case, seed, source, digest(words), detail, len(words)
    ), words


def check(root=ROOT, *, prepare=False):
    """Generate a candidate for review or regenerate and compare with the pin."""
    from scipy_ndimage import boundaries, mutants

    data = {
        "build": bindings.build_record(root),
        "python": bindings.software(),
        "entries": {},
        "helpers": {},
        "inputs": {},
    }
    names = sorted(data["build"]["images"]) + [f"repeat-{k}" for k in plan.LAYOUTS]
    with bindings.staged(names, data["build"], root) as links:
        before = bindings.verify(links, data, prepare=True)
        tests = visit_controls.exercise(links)
        data["boundaries"] = boundaries.check(
            links, sorted(data["build"]["images"]), SEEDS[0]
        )
        print(
            f"Checked {sum(data['boundaries']['cases'].values())} boundary cases on {len(data['boundaries']['arms'])} extensions"
        )
        arms = 0
        for case, seed in product(SCENES, SEEDS):
            work = make(case, seed)
            record, want = compare(case, seed, work, links[f"wheel-s{seed}"])
            arms += 1
            for name in names:
                if name == "wheel" or (name.startswith("repeat-") and case != "spots"):
                    continue
                found, raw = compare(case, seed, work, links[f"{name}-s{seed}"])
                require(
                    found == record and raw == want, f"{case} {seed} {name} differs"
                )
                arms += 1
            data["inputs"][f"{case}-s{seed}"] = record
        require(before == bindings.verify(links, data), "changed preflight image")
    helper = data["helpers"]["checked-main"]["ranges"]["_uniform_filter_groups"]
    data["mutants"] = mutants.check(root, helper["sha256"])
    print("Rejected caller changes", ", ".join(data["mutants"]))
    plan.validate(data)
    if prepare:
        candidate = root / plan.FIXTURE.name
        with candidate.open("x") as f:
            json.dump(data, f, indent=2, sort_keys=True)
            f.write("\n")
        print(f"Review {candidate} sha256={digest(candidate.read_bytes())}")
    else:
        require(data == plan.fixture(), "linked inputs or build changed")
    print(
        f"Checked {arms} workload and image combinations across {len(before)} copies, "
        f"{len(tests)} trace images and {sum(map(len, tests.values()))} controls"
    )
