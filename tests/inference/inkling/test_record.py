"""Exercise producer wiring with labeled input bytes and no native runtime."""

import contextlib
import io
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import record
from state import require
from test_state import rejects


def rehearsal(root):
    sentinel = root / "wrong.gguf"
    sentinel.write_bytes(b"wrong")
    out = root / "batch"
    rejects(record.prepare, sentinel, out)
    require(not out.exists(), "invalid input created a batch")
    out.mkdir()
    seen = {}

    def pretend(argv, *, cwd, stdout, check, **kw):
        _, _, backend, mode, *args = argv
        suffix = cwd.name.removeprefix("ink-" + backend)
        key = backend, int(suffix)
        require(check and key not in seen, key)
        seen[key] = mode
        if mode == "base":
            (cwd / "last-p.state").write_text(backend)
        elif mode == "walk":
            for side in ("left", "right"):
                (cwd / f"{side}-reload.state").write_text(backend + side)
                (cwd / f"{side}-d0.state").write_text(backend + side)
        elif mode == "projection":
            pair, donor, edit = args
            require(
                pair.name == "ink-cpu10"
                and donor.read_text() == "cpu"
                and edit.name == "mix4.state",
                key,
            )
        elif mode == "experts":
            pair, donor = args
            require(
                (pair / "left-reload.state").read_text() == backend + "left",
                ("wrong expert input pair", backend),
            )
            require(donor.read_text() == "cpu", "expert donor")
            (cwd / "donor-reload.state").write_bytes(donor.read_bytes())
            (cwd / "right-reload.state").write_bytes(
                (pair / "right-reload.state").read_bytes()
            )
        elif mode == "layers":
            if int(suffix) == 20:
                (cwd / "left-reload.state").write_bytes(
                    (args[0] / "left-reload.state").read_bytes()
                )
                require(
                    (args[0] / "left-reload.state").read_text() == "cpu",
                    "donor observer",
                )
            else:
                require(
                    (args[0] / "left-reload.state").read_text() == backend + "left",
                    "observer",
                )
            require(
                (args[0] / "right-reload.state").read_text() == backend + "right",
                "matched pair",
            )
        elif mode == "rms":
            donor = {24: "cpu", 25: "metal"}[int(suffix)]
            require(
                args == [out / f"ink-{donor}20" / "left-reload.state"]
                and args[0].read_text() == "cpu",
                "norm donor",
            )
        elif mode == "swap":
            require(
                args[0].read_text() == {"cpu": "metal", "metal": "cpu"}[backend], "swap"
            )
        stdout.write(b"pilot complete\n")

    with (
        patch.object(record.subprocess, "run", pretend),
        patch.object(record, "save_states"),
        contextlib.redirect_stdout(io.StringIO()),
    ):
        record.record(None, None, out)
    for name, suffixes in (("cpu", (17,)), ("metal", (14, 18))):
        common = {5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 21, 24, 25}
        require(
            {i for engine, i in seen if engine == name} == common.union(suffixes), name
        )
        require(
            seen[name, suffixes[-1]] == "experts" and seen[name, 20] == "layers",
            "expert coverage",
        )
        require(
            seen[name, 16] == "projection" and seen[name, 21] == "carry",
            "projection and carry",
        )
    require(
        list(seen)[-4:] == [("metal", 24), ("cpu", 24), ("cpu", 25), ("metal", 25)],
        "repeat order",
    )
    require(list(seen.values())[-4:] == ["rms"] * 4, "repeat modes")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        rehearsal(Path(tmp))
    print(
        "Inkling recorder paired each expert observer with its own intervention and CPU donor"
    )
