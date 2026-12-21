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


def exercise(root):
    script = bundle.direct()
    compile(script, "direct-t4.py", "exec")
    require('"-u", script, str(dest)]' in script, "output directory not passed")
    find = bundle.transfer_dir
    expected = bundle.direct_request().encode()
    require(
        set(json.loads(expected)) == set(bundle.BATCHES["direct"]), "request file set"
    )
    cwd, files = root / "cwd", root / "files"
    cwd.mkdir()
    files.mkdir()
    locations = (cwd, files, files / ".")

    def locate():
        return find(locations, expected)

    reject(locate)
    request = files / "asif-direct.request"
    request.write_bytes(expected[:-1])
    reject(locate)
    request.write_bytes(expected)
    require(locate() == files, "cwd is not necessarily the transfer directory")
    extra = cwd / request.name
    extra.write_bytes(expected)
    reject(locate)
    extra.unlink()
    payloads = {
        name: b"content:" + name.encode()
        for name in ("direct-code", "direct-check", "direct-times")
    }
    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        for label, data in payloads.items():
            t4.export(files, label, data)
        print("ASIF END direct.py")
    reject(locate)
    lines = stream.getvalue().splitlines()

    def read(log):
        return transfer.pieces(files, log, "direct")

    require(read(lines) == payloads, "transfer round trip")
    for i in range(len(lines)):
        reject(lambda i=i: read(lines[:i] + lines[i + 1 :]))
    reject(lambda: read([lines[0], *lines]))
    part = files / "asif-direct-code.00"
    data = part.read_bytes()
    part.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
    reject(lambda: read(lines))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        exercise(Path(d))
    print(
        "Direct transfer rejected stale, ambiguous, corrupted and incomplete artifacts"
    )
