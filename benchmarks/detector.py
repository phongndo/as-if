"""Capture and replay all CPU torchvision NMS requests in a pinned Faster R-CNN."""

import argparse
import ctypes as ct
import hashlib
import io
import json
import os
import struct
import sys
import time
import zipfile
from contextlib import contextmanager
from pathlib import Path

sys.path[:0] = [".local/torch-2.16.0+cpu", ".local/torchvision-0.29.2+cpu"]
sys.path.append(str(Path(__file__).resolve().parent))
import torch  # ty: ignore[import-not-found]
import torchvision  # ty: ignore[import-not-found]
from nms import CAPTURE, IMAGES, LAYOUTS, captures
from nms_time import BUILDS, PRIMARY, TRACE, runtime
from PIL import Image  # ty: ignore[import-not-found]
from trial import Buffer, Session

ROOT = Path(".local/refs")
OUTPUT = Path("build/detector")
WEIGHTS = ROOT / "fasterrcnn_resnet50_fpn_v2_coco-dd69338a.pth"
WEIGHT_HASH = "dd69338a24b8d7381807e247652bdc356325bcbaf1cd3e092e00e0a1a58706bf"
SAMPLES = {
    "astronaut": "88431cd9653ccd539741b555fb0a46b61558b301d4110412b5bc28b5e3ea6cb5",
    "chelsea": "596aa1e7cb875eb79f437e310381d26b338a81c2da23439704a73c4651e8c4bb",
    "coffee": "cc02f8ca188b167c775a7101b5d767d1e71792cf762c33d6fa15a4599b5a8de7",
}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def model():
    if (torch.__version__, torchvision.__version__, torch.get_num_threads()) != (
        "2.16.0+cpu",
        "0.29.2+cpu",
        1,
    ):
        raise ValueError("wrong detector environment")
    if digest(WEIGHTS.read_bytes()) != WEIGHT_HASH:
        raise ValueError("unexpected weights")
    torch.manual_seed(257)
    net = torchvision.models.detection.fasterrcnn_resnet50_fpn_v2(
        weights=None, weights_backbone=None
    )
    net.load_state_dict(
        torch.load(WEIGHTS, map_location="cpu", weights_only=True), strict=True
    )
    return net.eval()


def image(name):
    with zipfile.ZipFile(ROOT / "skimage-samples-0.26.whl") as z:
        png = z.read(f"skimage/data/{name}.png")
    if digest(png) != SAMPLES[name]:
        raise ValueError("unexpected image")
    with Image.open(io.BytesIO(png)) as im:
        return torchvision.transforms.functional.to_tensor(im.convert("RGB"))


def raw(t):
    return t.detach().resolve_neg().contiguous().numpy().tobytes()


def outputs(result):
    (record,) = result
    if (
        set(record) != {"boxes", "labels", "scores"}
        or record["scores"].dtype != torch.float32
        or record["scores"].ndim != 1
        or record["boxes"].dtype != torch.float32
        or record["labels"].dtype != torch.int64
        or record["labels"].shape != record["scores"].shape
        or record["boxes"].shape != (record["scores"].numel(), 4)
    ):
        raise ValueError("unexpected detection outputs")
    return b"".join(raw(record[k]) for k in ("boxes", "labels", "scores"))


@contextmanager
def intercept(fn):
    boxes = torchvision.ops.boxes
    original = boxes.nms
    boxes.nms = fn
    try:
        yield
    finally:
        boxes.nms = original


def observed_calls(net, x, op, trace=None, sorted_scan=False):
    requests, indices, calls = bytearray(), bytearray(), []

    def record(boxes, scores, threshold):
        keep = op(boxes, scores, threshold)
        if trace:
            if trace.nms_path() != {0.5: 4, 0.7: 5}[threshold]:
                raise ValueError("unexpected NMS fast path")
            if trace.nms_order() != (2 if sorted_scan and threshold == 0.7 else 1):
                raise ValueError("unexpected NMS score sort")
        if (
            boxes.dtype != torch.float32
            or scores.dtype != torch.float32
            or keep.dtype != torch.int64
            or boxes.shape != (scores.numel(), 4)
            or boxes.device.type != "cpu"
            or scores.device.type != "cpu"
            or keep.device.type != "cpu"
            or scores.ndim != 1
            or keep.ndim != 1
            or not boxes.is_contiguous()
            or not scores.is_contiguous()
        ):
            raise ValueError("unsupported tensor layout")
        requests.extend(struct.pack("<Qd", scores.numel(), threshold))
        requests.extend(raw(boxes))
        requests.extend(raw(scores))
        indices.extend(struct.pack("<q", keep.numel()))
        indices.extend(raw(keep))
        calls.append([scores.numel(), threshold, keep.numel()])
        return keep

    with intercept(record):
        observed = outputs(net([x]))
    return observed, requests, indices, calls


def capture(net, name):
    x = image(name)
    expected = outputs(net([x]))
    observed, requests, indices, calls = observed_calls(
        net, x, torchvision.ops.boxes.nms
    )
    if observed != expected or {c[1] for c in calls} != {0.5, 0.7}:
        raise ValueError(f"capture diverged: {name}, {calls}")
    (OUTPUT / f"{name}.requests").write_bytes(requests)
    (OUTPUT / f"{name}.indices").write_bytes(indices)
    (OUTPUT / f"{name}.outputs").write_bytes(expected)
    info = {
        "image": SAMPLES[name],
        "rgb": digest(raw(x)),
        "requests": digest(requests),
        "indices": digest(indices),
        "outputs": digest(expected),
        "calls": calls,
        "detections": len(expected) // 28,
    }
    print(name, json.dumps(info), flush=True)
    return info


def operators():
    # The wheel already registers torchvision::nms. Load only the
    # candidates; rejected calls fall through to the wheel's native CPU op.
    for layout in (*LAYOUTS, "trace"):
        torch.ops.load_library(str(Path(f"build/nms-{layout}.so").resolve()))
    return ct.CDLL(str(Path("build/nms-trace.so").resolve()))


def tensor_controls():
    stock = torch.ops.torchvision.nms
    b = torch.tensor([[0, 0, 3, 1], [1, 0, 4, 1], [2, 0, 5, 1]], dtype=torch.float32)
    s = torch.tensor([2.0, 1.0, 1.0])
    views = [
        (b, s),
        (b.T.contiguous().T, s),
        (b[:1].expand_as(b), s[:1].expand_as(s)),
        (torch.cat([b[:1], b])[1:], torch.cat([s[:1], s])[1:]),
        (torch._neg_view(b), torch._neg_view(s)),
        (b.double(), s.double()),
    ]
    variants = [
        torch.ops.asif_nms_main.forward_fma,
        torch.ops.asif_nms_main.reverse_fma,
        torch.ops.asif_nms_main.sorted_forward_fma,
        torch.ops.asif_nms_main.sorted_reverse_fma,
    ]
    for boxes, scores in views:
        before = raw(boxes), raw(scores)
        for threshold in (0.3, 0.5, 0.7, -0.5, float("nan")):
            expected = stock(boxes, scores, threshold)
            for op in variants:
                got = op(boxes, scores, threshold)
                if (
                    got.dtype != torch.int64
                    or got.shape != expected.shape
                    or raw(got) != raw(expected)
                    or before != (raw(boxes), raw(scores))
                ):
                    raise ValueError("tensor view mismatch")
    for boxes, scores in [
        (b[:, :3], s),
        (b[0], s),
        (b, s[:2]),
        (b, s[:, None]),
        (b, s.double()),
    ]:
        for op in [stock, *variants]:
            try:
                op(boxes, scores, 0.7)
            except RuntimeError:
                continue
            raise ValueError("invalid tensors accepted")
    print(
        f"detector: {len(views)} tensor views x five thresholds, five invalid controls",
        flush=True,
    )


def check(net):
    path = operators()
    tensor_controls()
    for name, info in captures().items():
        x = image(name)
        expected = outputs(net([x]))
        if (
            digest(expected) != info["outputs"]
            or digest(raw(x)) != info["rgb"]
            or expected != (OUTPUT / f"{name}.outputs").read_bytes()
        ):
            raise ValueError(f"reference detector drift: {name}")
        for label in ("trace", *LAYOUTS):
            for variant in (
                "forward_fma",
                "reverse_fma",
                "sorted_forward_fma",
                "sorted_reverse_fma",
            ):
                op = getattr(getattr(torch.ops, f"asif_nms_{label}"), variant)
                out, requests, indices, calls = observed_calls(
                    net,
                    x,
                    op,
                    path if label == "trace" else None,
                    variant.startswith("sorted_"),
                )
                if (
                    out != expected
                    or calls != info["calls"]
                    or digest(requests) != info["requests"]
                    or digest(indices) != info["indices"]
                ):
                    raise ValueError(f"detector mismatch: {name} {label} {variant}")
                print(
                    f"detector: {name} {label} {variant} all {len(calls)} calls, "
                    f"{info['detections']} final detections, {digest(out)}",
                    flush=True,
                )


def benchmark(net, out, cpu, layout):
    """Keep the Python NMS entry point the same for both dispatcher arms."""
    trace = operators()
    runtimes = runtime(detector=True)
    ops = {
        "wheel": torch.ops.torchvision.nms,
        PRIMARY: getattr(getattr(torch.ops, f"asif_nms_{layout}"), PRIMARY),
    }
    session = Session(out, cpu, [*BUILDS, TRACE], False)
    session.metadata.update(
        suite="detector",
        layout=layout,
        weights=WEIGHT_HASH,
        runtime=runtimes,
        capture=CAPTURE,
        clock="CLOCK_MONOTONIC_RAW",
        dispatch={},
        versions=[torch.__version__, torchvision.__version__],
    )
    for seed, name in IMAGES.items():
        info = captures()[name]
        x = image(name)
        expected = (OUTPUT / f"{name}.outputs").read_bytes()
        if (
            digest(expected) != info["outputs"]
            or digest(raw(x)) != info["rgb"]
            or outputs(net([x])) != expected
        ):
            raise ValueError(f"reference drift: {name}")
        observed, requests, indices, calls = observed_calls(
            net, x, getattr(torch.ops.asif_nms_trace, PRIMARY), trace, True
        )
        if (
            observed != expected
            or digest(requests) != info["requests"]
            or digest(indices) != info["indices"]
            or calls != info["calls"]
        ):
            raise ValueError(f"trace drift: {name}")
        session.metadata["dispatch"][name] = info
        dst = Buffer(len(expected))

        def measure(arm, reps, x=x, dst=dst):
            if reps != 1 or torch.get_num_threads() != 1:
                raise ValueError("expected one inference with one CPU worker")
            with intercept(ops[arm]):
                start = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
                result = net([x])
                end = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
            dst.view[:] = outputs(result)
            return end - start

        session.pair(
            layout,
            seed,
            "detector",
            info["rgb"],
            expected,
            dst,
            "wheel",
            PRIMARY,
            measure,
            units=1,
        )
        if digest(raw(x)) != info["rgb"]:
            raise ValueError("detector input changed")
    session.finish()


@torch.inference_mode()
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--capture", action="store_true")
    group.add_argument("--check", action="store_true")
    group.add_argument("--time", choices=LAYOUTS)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.time:
        if args.cpu is None or not args.out:
            parser.error("timing requires --out and --cpu")
        os.sched_setaffinity(0, {args.cpu})
    net = model()
    if args.time:
        benchmark(net, args.out, args.cpu, args.time)
        return
    if args.check:
        check(net)
        return
    OUTPUT.mkdir(parents=True, exist_ok=True)
    info = {name: capture(net, name) for name in SAMPLES}
    (OUTPUT / "inputs.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    main()
