"""Run the fixed Inkling experiment on a private M5 Pro host.

Supply a trusted build of trace.cpp and the pinned text GGUF. Each completed
subexperiment has its own manifest. Use study.py for independent postprocessing.
"""

import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

import carry
import controls
import project
from state import mix, require

GGUF = "d4fcaf47c7f3efbbe057bcf2e516076b7a517017308284b2032c92851edfbd37"
ENGINES = ("cpu", "metal")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def prepare(model, out):
    require(digest(model) == GGUF, "unrecognized model")
    with model.open("rb") as f:
        f.seek(7077213024)
        tensor = f.read(7520256)
    require(hashlib.sha256(tensor).hexdigest() == project.WO10, "projection bytes")
    out.mkdir(mode=0o700)
    (out / "wo10.bin").write_bytes(tensor)


def save_states(folder, name, inputs, count):
    folder.mkdir()
    observed = set()
    for i, data in zip(range(count), inputs, strict=True):
        observed.add(hashlib.sha256(data).hexdigest())
        (folder / f"{name}{i}.state").write_bytes(data)
    require(len(observed) == count, "ineffective intervention")


def record(program, model, out):
    def directory(engine, i):
        return out / f"ink-{engine}{i:02}"

    def run(engine, i, mode, *args):
        folder = directory(engine, i)
        folder.mkdir()
        print(folder.name, mode, flush=True)
        with (
            (folder / "trace.log").open("xb") as log,
            (folder / "init.log").open("xb") as init,
        ):
            subprocess.run(
                [program, model, engine, mode, *args],
                cwd=folder,
                env=dict(os.environ, VECLIB_MAXIMUM_THREADS="1", OMP_NUM_THREADS="1"),
                check=True,
                stdout=log,
                stderr=init,
            )
        require(
            (folder / "trace.log").read_bytes().endswith(b"pilot complete\n"), folder
        )
        manifest = "".join(f"{digest(p)}  {p.name}\n" for p in sorted(folder.iterdir()))
        (folder / "manifest").write_text(manifest)

    prefix = [directory(e, 7) / "last-p.state" for e in ENGINES]
    for eng in ENGINES:
        run(eng, 7, "base")
    sources = [p.read_bytes() for p in prefix]
    save_states(out / "mix", "mix", (mix(*sources, m) for m in range(8)), 8)
    for j, eng in enumerate(ENGINES):
        run(eng, 5, "capture")
        run(eng, 6, "mix", out / "mix")
        run(eng, 8, "swap", prefix[1 - j])
        run(eng, 9, "width")
        run(eng, 10, "walk", out / "mix")
    pairs = [
        [
            (directory(eng, 10) / f"{side}-reload.state").read_bytes()
            for side in ("left", "right")
        ]
        for eng in ENGINES
    ]
    save_states(out / "controls", "mix", controls.controls(sources, pairs), 8)
    for j, eng in enumerate(ENGINES):
        mask = "32767" if eng == "cpu" else "31999"
        walk = directory(eng, 10)
        run(eng, 11, "mix", out / "controls")
        run(eng, 12, "layers", walk)
        run(eng, 13, "survey", walk)
        if eng == "metal":
            run(eng, 14, "layers", walk, mask)
        run(eng, 15, "layers", walk, mask)
        run(
            eng,
            16,
            "projection",
            directory("cpu", 10),
            prefix[0],
            out / "controls" / "mix4.state",
        )
        # The projection above uses the CPU pair on both engines. The
        # expert observer must instead match each engine's layer observer.
        run(eng, 17 + j, "experts", walk, prefix[0])
        control = out / ("donor-" + eng)
        control.mkdir()
        for name, src in (("left", "donor"), ("right", "right")):
            data = (directory(eng, 17 + j) / (src + "-reload.state")).read_bytes()
            (control / (name + "-reload.state")).write_bytes(data)
        run(eng, 20, "layers", control, mask)
        folder = out / ("carry-" + eng)
        save_states(folder, "carry", carry.frames(walk), 16)
        run(eng, 21, "carry", folder)
    # Same CPU prefix on both devices. Reverse engine order for the repeat.
    for index, donor in ((24, "cpu"), (25, "metal")):
        for eng in reversed(ENGINES) if index == 24 else ENGINES:
            run(eng, index, "rms", directory(donor, 20) / "left-reload.state")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("program", "model", "out"):
        p.add_argument(key, type=Path)
    a = p.parse_args()
    out = a.out.absolute()
    program = a.program.resolve(strict=True)
    model = a.model.resolve(strict=True)
    prepare(model, out)
    provenance = {"program": digest(program), "model": GGUF}
    (out / "inputs.json").write_text(json.dumps(provenance, sort_keys=True) + "\n")
    record(program, model, out)
    require(digest(program) == provenance["program"], "changed program")
    print("Captured Inkling traces. Verify with study.py, experts.py and rms.py.")


if __name__ == "__main__":
    main()
