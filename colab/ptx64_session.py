"""Run one batch of the PTX test on a Colab VM and release the VM.

  python3 -B colab/ptx64_session.py NAME --bundle FILE... --out DIR [--gpu T4] [--minutes N] -- ARG...

The bundles are archives that the VM unpacks into one folder. It then runs `ptx64_device.py ARG...`
there in the background, so a lost connection does not stop the work. This program asks for the state
of the run until a file says that it ended, gets the results as one archive, and stops the VM in every
case, also after an error, a signal or too much time. It ends with the list of the sessions that are
left. The account pays for the VM: see docs/running.md.
"""

import argparse
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COLAB = os.environ.get("COLAB", str(ROOT / ".venv/bin/colab"))
# The Python of the CLI does not know where NixOS has its certificates.
CERTIFICATES = Path("/etc/ssl/certs/ca-bundle.crt")
if CERTIFICATES.exists():
    os.environ.setdefault("WEBSOCKET_CLIENT_CA_BUNDLE", str(CERTIFICATES))
    os.environ.setdefault("SSL_CERT_FILE", str(CERTIFICATES))
START = """
import pathlib, subprocess, sys
d = pathlib.Path('/content/ptx64'); d.mkdir(exist_ok=True)
for f in {files!r}:
    subprocess.run(['tar', 'xzf', '/content/' + f, '-C', str(d)], check=True)
if not (d / 'started').exists():
    (d / 'started').write_text('1')
    code = '''import subprocess, pathlib
with open("log.jsonl", "w") as log:
    code = subprocess.run([{python!r}, "ptx64_device.py", *{args!r}], stdout=log, stderr=subprocess.STDOUT).returncode
for i, words in enumerate({then!r}):
    with open("then-%d.log" % i, "w") as log:
        try:
            subprocess.run([{python!r}, *words], stdout=log, stderr=subprocess.STDOUT, timeout=300)
        except subprocess.TimeoutExpired:
            print("timeout", file=log)
names = [str(p) for g in ("*.jsonl", "then-*.log", "*.cubin", "*.bad", "*.counts") for p in pathlib.Path(".").glob(g)
         if g != "*.cubin" or {keep!r}]
subprocess.run(["tar", "czf", "result.tgz", *names], check=True)
pathlib.Path("ended").write_text(str(code))'''
    null = subprocess.DEVNULL
    subprocess.Popen([sys.executable, '-c', code], cwd=d, start_new_session=True, stdin=null, stdout=null,
                     stderr=null)
print('MARK started')
"""
STATE = """
import pathlib
d = pathlib.Path('/content/ptx64')
print('MARK', (d / 'ended').read_text() if (d / 'ended').exists() else 'running')
log = d / 'log.jsonl'
print(log.read_text()[-600:] if log.exists() else 'no log')
"""


def colab(*args, text=None, limit=120):
    try:
        run = subprocess.run(
            [COLAB, *args],
            input=text,
            capture_output=True,
            text=True,
            timeout=limit,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return 124, "timeout"
    return run.returncode, run.stdout + run.stderr


def marked(name, code):
    """Run Python on the VM until it answers. The connection may break before the code runs."""
    for _ in range(4):
        _, out = colab("exec", "-s", name, "--timeout", "30", text=code, limit=45)
        for line in out.splitlines():
            if line.startswith("MARK "):
                return line[5:].strip(), out
        print("no answer:", out.strip()[-200:], flush=True)
        time.sleep(3)
    raise SystemExit("the VM does not answer")


def moved(*args, tries=3):
    for _ in range(tries):
        code, out = colab(*args, limit=900)
        if code == 0:
            return
        print(args[0], "failed:", out.strip()[-300:], flush=True)
    raise SystemExit(f"{args[0]} failed")


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("name")
    parser.add_argument("--bundle", type=Path, nargs="+", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--gpu")
    parser.add_argument("--minutes", type=float, default=20)
    parser.add_argument(
        "--keep-cubins", action="store_true", help="get the native code too"
    )
    parser.add_argument(
        "--then",
        action="append",
        default=[],
        help="another Python command for the same VM, with at most 300 s and a log then-N.log",
    )
    parser.add_argument("args", nargs="+")
    args = parser.parse_args()
    if not args.name.startswith("vasm-"):
        raise SystemExit("the name of a session starts with vasm-")
    for number in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(number, lambda *_: sys.exit("stopped by a signal"))
    args.out.mkdir(parents=True, exist_ok=True)
    print(colab("usage")[1].strip(), flush=True)
    begin = time.time()

    def clock():
        return f"{time.time() - begin:.0f} s"

    try:
        code, out = colab(
            "new",
            "-s",
            args.name,
            *(["--gpu", args.gpu] if args.gpu else []),
            limit=300,
        )
        print(clock(), "new:", out.strip()[-300:], flush=True)
        if code:
            raise SystemExit("no VM")
        for file in args.bundle:
            moved("upload", "-s", args.name, str(file), f"/content/{file.name}")
            print(clock(), "sent", file.name, file.stat().st_size, flush=True)
        start = START.format(files=[f.name for f in args.bundle], args=args.args, python="python3",
                             keep=args.keep_cubins, then=[c.split() for c in args.then])  # fmt: skip
        marked(args.name, start)
        state = "running"
        while state == "running":
            if time.time() - begin > 60 * args.minutes:
                print(clock(), "too long", flush=True)
                break
            time.sleep(8)
            state, out = marked(args.name, STATE)
            print(clock(), state, out.strip().splitlines()[-1][-200:], flush=True)
        if state != "running":
            moved(
                "download",
                "-s",
                args.name,
                "/content/ptx64/result.tgz",
                str(args.out / "result.tgz"),
            )
        else:
            moved(
                "download",
                "-s",
                args.name,
                "/content/ptx64/log.jsonl",
                str(args.out / "log.jsonl"),
            )
        (args.out / "session.json").write_text(json.dumps(
            {"session": args.name, "gpu": args.gpu, "status": state, "seconds": round(time.time() - begin)}
        ) + "\n")  # fmt: skip
        print(clock(), "status", state, flush=True)
    finally:
        for _ in range(3):
            colab("stop", "-s", args.name)
            _, left = colab("sessions")
            if args.name not in left:
                break
        print(clock(), "sessions left:", left.strip(), flush=True)
        print(colab("usage")[1].strip(), flush=True)


if __name__ == "__main__":
    main()
