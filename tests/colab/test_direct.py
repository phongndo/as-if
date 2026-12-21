"""Exercise the generated private-runner boundary without a Colab account."""

import contextlib
import io
import json
import sys
import tempfile
from pathlib import Path

import bundle
import transfer

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "inference/qwen"))
import t4

sys.path.pop(0)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def reject(test):
    try:
        test()
    except (OSError, ValueError):
        return
    raise ValueError("bad transfer accepted")


def exercise(root, job):
    script = bundle.requested(job)
    compile(script, f"{job}-t4.py", "exec")
    require('"-u", script, str(dest)]' in script, "output directory not passed")
    find = bundle.transfer_dir
    expected = bundle.request(job).encode()
    require(set(json.loads(expected)) == set(bundle.BATCHES[job]), "request file set")
    cwd, files = root / "cwd", root / "files"
    cwd.mkdir()
    files.mkdir()
    locations = (cwd, files, files / ".")

    def locate():
        return find(locations, expected, job)

    reject(locate)
    request = files / f"asif-{job}.request"
    request.write_bytes(expected[:-1])
    reject(locate)
    request.write_bytes(expected)
    require(locate() == files, "cwd is not necessarily the transfer directory")
    extra = cwd / request.name
    extra.write_bytes(expected)
    reject(locate)
    extra.unlink()
    payloads = {
        f"{job}-{kind}": b"content:" + kind.encode()
        for kind in ("code", "check", "times")
    }
    if job == "force":
        payloads["force-output"] = b"records"
    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        for label, data in payloads.items():
            t4.export(files, label, data)
        print(f"ASIF END {job}.py")
    reject(locate)
    lines = stream.getvalue().splitlines()

    def read(log):
        return transfer.pieces(files, log, job)

    require(read(lines) == payloads, "transfer round trip")
    for i in range(len(lines)):
        reject(lambda i=i: read(lines[:i] + lines[i + 1 :]))
    reject(lambda: read([lines[0], *lines]))
    part = files / f"asif-{job}-code.00"
    data = part.read_bytes()
    part.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
    reject(lambda: read(lines))


if __name__ == "__main__":
    for name in ("direct", "force"):
        with tempfile.TemporaryDirectory() as d:
            exercise(Path(d), name)
    print(
        "Direct and force transfers rejected stale, ambiguous, corrupted and incomplete artifacts"
    )
