"""Prepare isolated jj workspaces and run one explicitly requested leaf task."""

import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

MODEL = "opencode-go/deepseek-v4.1-flash-fast"
ROOT = Path(__file__).resolve().parents[1]
WORK = Path.home() / ".local" / "share" / "as-if" / "kernel-workers"


def output(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def worker_name(name):
    if not re.fullmatch(r"[a-z][a-z0-9-]{0,47}", name) or name == "default":
        raise argparse.ArgumentTypeError(
            "use a short lowercase worker name, e.g. edges-a"
        )
    return name


def check():
    for name in ("jj", "opencode"):
        if not shutil.which(name):
            raise SystemExit(f"{name} missing from PATH")
        print(output(name, "--version"))
    models = output("opencode", "--standalone", "models").splitlines()
    if MODEL not in models:
        raise SystemExit(
            f"{MODEL} is unavailable; check the provider before assigning tasks"
        )
    print(f"Listed: {MODEL}. No inference or billing test performed.")


def prepare(name, base):
    revision = output("jj", "log", "--no-graph", "-r", base, "-T", "commit_id")
    if not re.fullmatch(r"[0-9a-f]{40}", revision) or not revision.strip("0"):
        raise SystemExit("base must select one non-root revision")
    WORK.mkdir(parents=True, exist_ok=True)
    dest = WORK / name
    if dest.exists() or dest.is_symlink():
        raise SystemExit(f"refusing to reuse {dest}")
    subprocess.run(
        ["jj", "workspace", "add", "--colocate", "--name", name, "-r", revision, dest],
        cwd=ROOT,
        check=True,
    )
    print(f"{name}: {dest} based on {revision}")


def run(name, dry_run):
    dest = WORK / name
    recorded = Path(output("jj", "workspace", "root", "--name", name))
    if (
        dest.is_symlink()
        or not dest.is_dir()
        or not dest.samefile(recorded)
        or dest.samefile(ROOT)
    ):
        raise SystemExit("worker path differs from the registered jj workspace")
    current = output(
        "jj", "workspace", "list", "-T", "if(current_workspace, name)", cwd=dest
    )
    if current != name or not (dest / "lean-toolchain").is_file():
        raise SystemExit(f"expected an as-if workspace named {name}")
    if dry_run:
        print(f"Ready: {dest} → {MODEL}. No model contacted.")
        return
    if sys.stdin.isatty():
        raise SystemExit("pipe one scoped task on stdin")
    task = sys.stdin.read().strip()
    if not task or len(task.encode()) > 24000:
        raise SystemExit("expected 1–24000 bytes of instructions")
    prompt = (
        f"You are as-if leaf worker {name}. Read AGENTS.md. Work only in this jj workspace. "
        "Do not spawn agents, edit shared repositories, push, change bookmarks, or publish. "
        "Leave any assigned changes in @ for the lead to review. Report changed paths, "
        "checks actually run, uncertainties and a concrete way to falsify your result.\n\n"
        + task
    )
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        CMAKE_BUILD_PARALLEL_LEVEL="1",
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
    )
    subprocess.run(
        [
            "opencode",
            "--standalone",
            "run",
            "--model",
            MODEL,
            "--title",
            f"as-if: {name}",
            prompt,
        ],
        cwd=dest,
        env=env,
        stdin=subprocess.DEVNULL,
        check=True,
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    commands.add_parser("check", help="check CLI availability without sending a prompt")
    add = commands.add_parser("prepare", help="create a fresh workspace; no inference")
    add.add_argument("name", type=worker_name)
    add.add_argument(
        "--base", default="@-", help="jj revision; defaults to the lead's parent"
    )
    launch = commands.add_parser(
        "run", help="send the task on stdin to one DeepSeek worker"
    )
    launch.add_argument("name", type=worker_name)
    launch.add_argument("--dry-run", action="store_true")
    args = cli.parse_args()
    if args.command == "check":
        check()
        return
    if Path(output("jj", "workspace", "root", "--name", "default")).resolve() != ROOT:
        raise SystemExit("invoke the helper in the default workspace")
    if args.command == "prepare":
        prepare(args.name, args.base)
    else:
        run(args.name, args.dry_run)


if __name__ == "__main__":
    main()
