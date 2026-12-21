"""Check sequential GPU prompts and strides against the serial CPU traces."""

import argparse
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

import replay
import schedules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--model", type=Path, default=replay.MODEL)
    device = parser.add_mutually_exclusive_group()
    device.add_argument("--metal", type=Path, help="supply the Metal library source")
    device.add_argument("--software", action="store_true", help="require CPU Vulkan")
    parser.add_argument("--control", type=Path, help="use precomputed serial traces")
    parser.add_argument("--only", choices=[name for name, _, _ in schedules.cases()])
    parser.add_argument("--padding", type=int, choices=(0, 1, 17), default=0)
    parser.add_argument("--token", type=int, help="one input token and one choice")
    args = parser.parse_args()
    if args.token is not None and (
        args.control or args.only or not 0 <= args.token < replay.VOCAB
    ):
        parser.error("use --token 0..49151 without --control or --only")
    replay.check_weight(args.model)
    program = [str(args.binary.resolve()), str(args.model)]
    if args.metal:
        program.append(str(args.metal))

    records = Path(__file__).with_name("schedules.jsonl")
    index = {
        row["name"]: row for row in map(json.loads, records.read_text().splitlines())
    }
    failures = []
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        path = Path(tmp) / "observed.words"
        examples = (
            [(f"token-{args.token}", [args.token], 1)]
            if args.token is not None
            else schedules.cases()
        )
        for name, prompt, count in examples:
            if args.only and name != args.only:
                continue
            live = len(prompt) + count - 1
            stride = live + args.padding
            serial = replay.request(prompt, count, live)
            if args.control:
                expected = (args.control / f"{name}.words").read_bytes()
            else:
                expected = replay.run(args.model, serial, Path("build/smol-words"))
            digest = replay.controls(expected, count, live)
            if args.token is None and (
                hashlib.sha256(serial).hexdigest() != index[name]["input_sha256"]
                or digest != index[name]["compact_sha256"]
            ):
                raise ValueError(f"changed serial reference for {name}")
            path.unlink(missing_ok=True)
            command = [*program, "--trace", str(path), "--request"]
            if args.software:
                command.append("--software")
            subprocess.run(
                command,
                input=replay.request(prompt, count, stride),
                stdout=subprocess.DEVNULL,
                check=True,
            )
            got = path.read_bytes()
            replay.controls(got, count, stride)
            compact = schedules.normalize(got, count, live, stride)
            if compact != expected:
                failures.append(name)
                print(
                    "failed",
                    name,
                    stride,
                    hashlib.sha256(compact).hexdigest(),
                    flush=True,
                )
                replay.compare(expected, compact, count, live)
                continue
            print(
                name,
                stride,
                len(compact) // 4,
                hashlib.sha256(compact).hexdigest(),
                flush=True,
            )

    if failures:
        raise SystemExit("different words for " + ", ".join(failures))


if __name__ == "__main__":
    main()
