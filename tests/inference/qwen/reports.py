"""Raw comparisons for 16-bit traces, plus binary64 distribution diagnostics."""

import hashlib
from dataclasses import dataclass

import numpy as np  # ty: ignore[import-not-found]
import torch  # ty: ignore[import-not-found]


def words(x):
    if x.dtype not in (torch.bfloat16, torch.float16):
        raise ValueError("expected 16-bit floats")
    return x.contiguous().view(torch.int16).cpu().numpy().view("<u2")


def floats(x, bf):
    mask = 0x7F80 if bf else 0x7C00
    if np.any((x & mask) == mask):
        raise ValueError("nonfinite observation")
    if bf:
        a = (x.astype("<u4") << 16).view("<f4")
    else:
        a = x.view("<f2")
    return a.astype(np.float64)


def sha(x):
    return hashlib.sha256(x.tobytes()).hexdigest()


def ordered(x):
    m = (x & 32767).astype(np.int32)
    return np.where(x < 32768, m, -m)


def error(a, b, bf):
    """Include raw signs of zero in 'changed'. ULP distance coalesces zeros."""
    if a.shape != b.shape or a.dtype != b.dtype:
        raise ValueError("wrong shape or precision")
    u, v = a.ravel(), b.ravel()
    x, y = floats(u, bf), floats(v, bf)
    changed = u != v
    d = int(np.count_nonzero(changed))
    if not d:
        return [0, int(u.size)]
    i = int(changed.argmax())
    ab = np.abs(x - y)
    divisor = np.maximum(np.abs(x), np.abs(y))
    rel = np.divide(ab, divisor, out=np.zeros_like(ab), where=divisor != 0)
    dist = np.abs(ordered(u) - ordered(v))
    return [
        d,
        int(u.size),
        float(ab.max()),
        float(rel.max()),
        int(dist.max()),
        i,
        f"{u[i]:04x}",
        f"{v[i]:04x}",
    ]


def decisions(a, b, bf):
    if a.shape != b.shape or a.shape != (151936,):
        raise ValueError("bad logit rows")
    x, y = floats(a, bf), floats(b, bf)

    def analyze(v):
        # Stable ordering for ties. No truncation of reserved output rows.
        top = np.argsort(-v, kind="stable")[:5]
        weights = np.exp(v - v.max())
        p = weights / weights.sum()
        return top.tolist(), float(v[top[0]] - v[top[1]]), p

    first, m, p = analyze(x)
    second, n, q = analyze(y)
    gap = float(np.max(np.abs(x - y)))
    # For the observed perturbation the unperturbed argmax is guaranteed
    # unique in the entire independent L-infinity ball if margin > 2*r.
    if m > 2 * gap and first[0] != second[0]:
        raise ValueError("inconsistent margin certificate")
    return {
        "a": first,
        "b": second,
        "margin": [m, n],
        "tv": float(np.abs(p - q).sum() / 2),
        "linf": gap,
        "certified": bool(m > 2 * gap),
    }


@dataclass
class Capture:
    bf: bool
    scores: np.ndarray
    kv: np.ndarray
    trace: dict

    def fingerprint(self):
        return [
            sha(self.scores),
            sha(self.kv),
            hashlib.sha256(
                b"".join(x.tobytes() for x in self.trace.values())
            ).hexdigest(),
        ]


def collect(chunks, lane):
    """Materialize the persistent KV object independently from the trace."""
    full = chunks[-1]
    bf = full.scores.dtype == torch.bfloat16
    score = words(full.scores[lane, -1])
    kv = words(
        torch.stack(
            [
                torch.stack([t[lane].transpose(0, 1) for t in pair])
                for pair in full.cache
            ]
        )
    )
    keys = tuple(full.trace)
    if not keys or any(tuple(c.trace) != keys for c in chunks):
        raise ValueError("inconsistent trace")
    # One transfer. Rebuild each observation in token order.
    flat = words(torch.cat([c.trace[k].reshape(-1) for k in keys for c in chunks]))
    trace = {}
    pos = 0
    for k in keys:
        end = pos + sum(c.trace[k].numel() for c in chunks)
        trace[k] = flat[pos:end].reshape((-1, *full.trace[k].shape[1:]))
        pos = end
    if pos != flat.size:
        raise ValueError("short trace")
    for i in range(len(kv)):
        for j, name in enumerate(("k", "v")):
            if not np.array_equal(kv[i, j], trace[f"{i:02d}." + name]):
                raise ValueError(f"persistent {i} {name} differs from recorded values")
    return Capture(bf, score, kv, trace)


def compare(a, b):
    if a.bf != b.bf or list(a.trace) != list(b.trace):
        raise ValueError("incompatible captures")
    report = {
        "scores": error(a.scores, b.scores, a.bf),
        "K": error(a.kv[:, 0], b.kv[:, 0], a.bf),
        "V": error(a.kv[:, 1], b.kv[:, 1], a.bf),
        "decision": decisions(a.scores, b.scores, a.bf),
    }
    # Per-stage counts track where changes enter and disappear. Preserve
    # extrema and coordinates of the first different observed operation.
    stages = {}
    first = None
    exp = 0x7F80 if a.bf else 0x7C00
    for name, x in a.trace.items():
        y = b.trace[name]
        if x.shape != y.shape or np.any((x & exp) == exp) or np.any((y & exp) == exp):
            raise ValueError(f"bad observation {name}")
        d = int(np.count_nonzero(x != y))
        tag = name.rsplit(".", 1)[-1]
        stages.setdefault(tag, []).append(d)
        if d and first is None:
            first = [name, list(x.shape), error(x, y, a.bf)]
    report["first_recorded"] = first
    report["last_hidden"] = error(a.trace["final"][-1], b.trace["final"][-1], a.bf)
    report["stages"] = stages
    return report
