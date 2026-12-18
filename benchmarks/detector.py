"""Capture all CPU torchvision NMS requests from a pinned Faster R-CNN."""

import argparse
from contextlib import contextmanager
import hashlib
import io
import json
from pathlib import Path
import struct
import sys
import zipfile

sys.path[:0] = [".local/torch-2.16.0+cpu", ".local/torchvision-0.29.2+cpu"]
import torch
import torchvision
from PIL import Image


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
            "2.16.0+cpu", "0.29.2+cpu", 1):
        raise ValueError("wrong detector environment")
    if digest(WEIGHTS.read_bytes()) != WEIGHT_HASH:
        raise ValueError("unexpected weights")
    torch.manual_seed(257)
    net = torchvision.models.detection.fasterrcnn_resnet50_fpn_v2(
        weights=None, weights_backbone=None)
    net.load_state_dict(torch.load(WEIGHTS, map_location="cpu", weights_only=True), strict=True)
    return net.eval()


def image(name):
    with zipfile.ZipFile(ROOT / "skimage-samples-0.26.whl") as z:
        png = z.read(f"skimage/data/{name}.png")
    if digest(png) != SAMPLES[name]:
        raise ValueError("unexpected image")
    with Image.open(io.BytesIO(png)) as im:
        return torchvision.transforms.functional.to_tensor(im.convert("RGB"))


def raw(t):
    return t.detach().contiguous().numpy().tobytes()


def outputs(result):
    record, = result
    if set(record) != {"boxes", "labels", "scores"}:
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


def capture(net, name):
    x = image(name)
    expected = outputs(net([x]))
    requests, indices, calls = bytearray(), bytearray(), []
    stock = torchvision.ops.boxes.nms

    def record(boxes, scores, threshold):
        keep = stock(boxes, scores, threshold)
        if (boxes.dtype != torch.float32 or scores.dtype != torch.float32 or
                keep.dtype != torch.int64 or boxes.shape != (scores.numel(), 4) or
                boxes.device.type != "cpu" or scores.device.type != "cpu" or
                keep.device.type != "cpu" or scores.ndim != 1 or keep.ndim != 1 or
                not boxes.is_contiguous() or not scores.is_contiguous()):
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
    if observed != expected or {c[1] for c in calls} != {0.5, 0.7}:
        raise ValueError(f"capture diverged: {name}, {calls}")
    (OUTPUT / f"{name}.requests").write_bytes(requests)
    (OUTPUT / f"{name}.indices").write_bytes(indices)
    (OUTPUT / f"{name}.outputs").write_bytes(expected)
    info = {"image": SAMPLES[name], "rgb": digest(raw(x)), "requests": digest(requests),
            "indices": digest(indices), "outputs": digest(expected), "calls": calls,
            "detections": len(expected) // 28}
    print(name, json.dumps(info), flush=True)
    return info


@torch.inference_mode()
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", action="store_true", required=True)
    parser.parse_args()
    net = model()
    OUTPUT.mkdir(parents=True, exist_ok=True)
    info = {name: capture(net, name) for name in SAMPLES}
    (OUTPUT / "inputs.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    main()
