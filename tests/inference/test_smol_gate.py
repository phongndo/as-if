"""Exercise the fixed-prompt Make recipes without a GPU or a model download."""

import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import replay


def executable(path, commands):
    path.write_text("#!/usr/bin/env bash\nset -eu\n" + commands + "\n")
    path.chmod(0o700)


def verify(command, root, env, error=None):
    result = subprocess.run(
        command,
        check=False,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if (result.returncode == 0) != (error is None) or (
        error is not None and error not in result.stdout
    ):
        raise ValueError(f"{command} expected {error=}\n{result.stdout}")


def output_controls(root, env, trace):
    write = [sys.executable, "-BO", "tests/inference/replay.py", "--write"]
    alias = root / "alias"
    for name in ("wrong", replay.MODEL, "build/smol-words"):
        source = root / name
        original = source.read_bytes()
        alias.hardlink_to(source)
        verify(
            [*write, "alias", "--compare", "control", "wrong"],
            root,
            env,
            "output would overwrite an input",
        )
        if source.read_bytes() != original:
            raise ValueError(f"overwrote {source} via hard link")
        alias.unlink()

    # Compare before publishing, and replace only the named output.
    reference = root / "reference"
    reference.write_bytes(b"old")
    alias.hardlink_to(reference)
    # A repeated --compare must not discard the first file.
    verify(
        [*write, "reference", "--compare", "wrong", "--compare", "control"],
        root,
        env,
        "logits wrong=1/",
    )
    if reference.read_bytes() != b"old":
        raise ValueError("published a reference after a failed comparison")
    verify([*write, "reference", "--compare", "control"], root, env)
    if reference.read_bytes() != trace or alias.read_bytes() != b"old":
        raise ValueError("failed to replace just the requested reference")


def main():
    # Use the real reader with just the two digests replaced. An all-zero
    # trace has finite caches, all scores tied, and greedy token zero.
    weights = b"test model"
    words = replay.COUNT * (replay.VOCAB + 1) + 2 * 30 * 3 * replay.STRIDE * 64
    trace = bytes(4 * words)
    reader = Path(replay.__file__).read_text()
    reader = reader.replace(replay.WEIGHTS, hashlib.sha256(weights).hexdigest())
    reader = reader.replace(replay.TRACE_SHA256, hashlib.sha256(trace).hexdigest())
    env = os.environ.copy()
    for key in ("MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKEFILES", "LP_NUM_THREADS"):
        env.pop(key, None)

    with tempfile.TemporaryDirectory(dir="build") as tmp:
        root = Path(tmp)
        model = root / replay.MODEL
        model.parent.mkdir(parents=True)
        model.write_bytes(weights)
        scripts = root / "tests/inference"
        scripts.mkdir(parents=True)
        (scripts / "replay.py").write_text(reader)
        (root / "control").write_bytes(trace)
        build = root / "build"
        build.mkdir()
        executable(build / "smol-words", "cat control")
        launch = root / "launch"

        def run(target, command, expected_launch, error=None):
            launch.unlink(missing_ok=True)
            executable(
                build / "test-vulkan-llm-smol",
                'echo "$AS_IF_VK_STRICT $VK_DRIVER_FILES ${4:-} ${LP_NUM_THREADS:-}" >launch\n'
                f'test "$1" = "{replay.MODEL}" && test "$2" = --trace || exit 2\n'
                + command,
            )
            verify(
                [
                    "make",
                    "-f",
                    str(Path(__file__).with_name("targets.mk").resolve()),
                    "SHELL=bash",
                    "ICD=$(1)",
                    "-o",
                    "build/smol-words",
                    "-o",
                    "build/test-vulkan-llm-smol",
                    "-o",
                    "llm-spirv-strict",
                    target,
                ],
                root,
                env,
                error,
            )
            actual = launch.read_text().strip() if launch.exists() else None
            if actual != expected_launch:
                raise ValueError(f"{target} {command} {actual=} {expected_launch=}")

        for target, expected in (
            ("inference-vulkan", "0 radeon"),
            ("inference-strict", "1 radeon"),
            ("inference-soft", "0 lvp --software 1"),
        ):
            output = build / f"{target}.words"
            output.write_bytes(b"old")
            run(target, 'cp control "$3"', expected)
            if output.read_bytes() != trace:
                raise ValueError(f"{target} did not retain the verified trace")

        # The preceding invocation left a valid but stale trace in build/.
        env["LP_NUM_THREADS"] = "2"
        soft = "0 lvp --software 2"
        run("inference-soft", "exit 0", soft, "missing fresh SmolLM2 trace")
        run(
            "inference-soft",
            'cp control "$3"; echo fail-after-write; exit 1',
            soft,
            "fail-after-write",
        )
        # Change only a losing logit to -0. Greedy selection still agrees.
        wrong = bytearray(trace)
        replay.planes(wrong)["logits"][1] = 0x80000000
        (root / "wrong").write_bytes(wrong)
        run("inference-soft", 'cp wrong "$3"', soft, "logits wrong=1/")
        output_controls(root, env, trace)
        model.write_bytes(b"changed")
        run("inference-soft", "exit 0", None, "unexpected Q4_0 file SHA-256")
        if (build / "inference-soft.words").read_bytes() != trace:
            raise ValueError("a failed run replaced the verified trace")
    print("SmolLM2 weight and trace controls passed")


if __name__ == "__main__":
    main()
