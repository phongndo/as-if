"""Derive arithmetic-only controls without editing the pinned torchvision source."""

import hashlib
from pathlib import Path

ROOT = Path(".local/vision-4174d08e42fb04453a373a1208bb086913347adf")


def read(path, oid):
    data = (ROOT / path).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != oid:
        raise ValueError(f"unexpected torchvision source: {path}")
    return data.decode()


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"not unique: {old!r}")
    return text.replace(old, new)


def main():
    license = read("LICENSE", "1edcf92c3317b90fedd187e2eaad101bd1c1efc5")
    text = read(
        "torchvision/csrc/ops/cpu/nms_kernel.cpp",
        "7be32c5e7040f3b02b2ff9d9fd58a0033f57796d",
    )
    # Keep ATen slices and allocations, stable sort, scalar order, both
    # suppressed[] checks and the output view. Only the float path enters.
    body = text[
        text.index("template <typename scalar_t>") : text.index("Tensor nms_kernel(")
    ]
    body = replace(
        body,
        "template <typename scalar_t>\nTensor nms_kernel_impl(",
        "template <Rule rule>\n__attribute__((noinline)) Tensor scalar(",
    )
    body = replace(
        body, "double iou_threshold) {", "Choice choice) {\n  using scalar_t = float;"
    )
    body = replace(
        body,
        "  int64_t num_to_keep = 0;",
        """  if (needs_area(rule)) {
    for (int64_t k = 0; k < ndets; ++k)
      if (!iou_safe(choice.plan, areas[k]))
        return fallback(dets, scores, choice.threshold);
  }
  int64_t num_to_keep = 0;""",
    )
    body = replace(
        body,
        """      auto ovr = inter / (iarea + areas[j] - inter);
      if (ovr > iou_threshold) {""",
        "      if (pass<rule>(inter, iarea + areas[j], choice)) {",
    )
    Path("build/nms-scalar.inc").write_text(
        "/* Derived from torchvision/csrc/ops/cpu/nms_kernel.cpp\n"
        + license
        + "*/\n"
        + body
    )


if __name__ == "__main__":
    main()
