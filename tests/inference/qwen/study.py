"""Schedule probes on a single machine. Wall times are for resource accounting only."""

import argparse
import json
import platform
import subprocess
import sys
import time
from pathlib import Path

import checkpoint
import dot16
import numpy as np  # ty: ignore[import-not-found]
import reports as rep
import sequence as seq
import torch  # ty: ignore[import-not-found]

PLANS = ("repeat", "batch", "reverse", "split", "serial", "sdpa", "rows")


def emit(kind, **data):
    print(kind, json.dumps(data, separators=(",", ":"), allow_nan=False), flush=True)


def initialize(device, dtype):
    torch.set_num_threads(1)
    emit(
        "environment",
        python=sys.version.split()[0],
        torch=torch.__version__,
        numpy=np.__version__,
        platform=platform.machine(),
        dtype=str(dtype),
        device=device,
        threads=torch.get_num_threads(),
    )
    if device == "cuda":
        info = subprocess.check_output(
            [
                "nvidia-smi",
                "--query-gpu=name,compute_cap,memory.total,driver_version",
                "--format=csv,noheader",
            ],
            text=True,
        ).strip()
        nvcc = subprocess.check_output(["nvcc", "--version"], text=True)
        emit(
            "hardware",
            gpu=info,
            nvcc=nvcc,
            torch_cuda=torch.version.cuda,
            device=torch.cuda.get_device_name(0),
            capability=torch.cuda.get_device_capability(0),
            memory=torch.cuda.mem_get_info(),
            arch=torch.cuda.get_arch_list(),
        )
        if dtype == torch.bfloat16 and torch.cuda.get_device_capability(0)[0] < 8:
            raise ValueError("use a native BF16 GPU")
        m = torch.backends.cuda.matmul
        m.allow_fp16_reduced_precision_reduction = False
        m.allow_bf16_reduced_precision_reduction = False
        emit(
            "arithmetic",
            allow_tf32=m.allow_tf32,
            half_reduced=m.allow_fp16_reduced_precision_reduction,
            bfloat_reduced=m.allow_bf16_reduced_precision_reduction,
            cudnn=torch.backends.cudnn.version(),
        )
    # Fail early on a build without the target GPU or selected dtype.
    a = torch.ones((32, 128), device=device, dtype=dtype)
    if not torch.all(a @ a.T == 128).item():
        raise ValueError("matmul control")


def make_ids(ids, plan, device):
    x = torch.tensor([ids], device=device, dtype=torch.long)
    if plan == "batch":
        return torch.cat((x, x.flip(1))), 0
    if plan == "reverse":
        return torch.cat((x.flip(1), x)), 1
    return x, 0


def prefill(model, ids, plan, tile=0, aligned=False):
    inputs, focus = make_ids(ids, plan, model.device)
    n = inputs.shape[1]
    if plan == "split":
        cuts = [n - 1, n]
    elif plan == "chunk7":
        cuts = list(range(7, n, 7)) + [n]
    elif plan == "serial":
        cuts = list(range(1, n + 1))
    else:
        cuts = [n]
    results = []
    start = 0
    past = None
    for end in cuts:
        item = model.forward(
            inputs[:, start:end],
            past,
            focus=focus,
            rows=plan == "rows",
            tile=tile,
            attention="aligned" if aligned else "sdpa" if plan == "sdpa" else "eager",
        )
        results.append(item)
        past = item.cache
        start = end
    # Copy the selected cache into the same one-request decoder layout.
    selected = [
        (
            k[focus : focus + 1].contiguous().clone(),
            v[focus : focus + 1].contiguous().clone(),
        )
        for k, v in results[-1].cache
    ]
    return rep.collect(results, focus), selected


def resume(model, cache, inputs):
    rows = []
    for token in inputs:
        ids = torch.tensor([[token]], device=model.device)
        result = model.forward(ids, cache, capture=False)
        cache = result.cache
        rows.append(result.scores[0, 0])
    return rep.words(torch.stack(rows))


def baseline(model, history, first, steps):
    choices = [int(rep.floats(first.scores, first.bf).argmax())]
    rows = []
    cache = history
    for _ in range(steps):
        ids = torch.tensor([[choices[-1]]], device=model.device)
        result = model.forward(ids, cache, capture=False)
        cache = result.cache
        rows.append(result.scores[0, 0])
        choices.append(int(rows[-1].argmax()))
    return choices, rep.words(torch.stack(rows))


def readout(model, cap):
    # Cross the shape boundary with repeated copies of one final hidden
    # vector. Check whether changes arise even without any prefix work.
    active = torch.from_numpy(cap.trace["final"][-1].copy().view("<i2"))
    active = active.view(model.dtype).to(model.device)
    head = model.w["lm_head.weight"]
    variants = {}
    for size in (1, 2, 3, 4, 8, 16, 32):
        logits = torch.nn.functional.linear(active.expand(size, -1).contiguous(), head)
        words = rep.words(logits)
        rep.floats(words, cap.bf)
        variants[size] = words[0]
        if size != 1:
            emit(
                "projection",
                rows=size,
                error=rep.error(variants[1], words[0], cap.bf),
                within=int(np.count_nonzero(words != words[:1])),
            )
    return variants


def exact_report(model, label, weight, x, y, z, cap=96):
    """Probe changed components plus controls with exact integer dot sums."""
    if y.shape != z.shape or len(y.shape) != 1 or len(y) != weight.shape[0]:
        raise ValueError("projection dimensions")
    different = np.flatnonzero(y != z)
    # Include a small, deterministic control panel. Indices of the largest
    # positive values are resolved by vocabulary order in case of ties.
    bf = model.dtype == torch.bfloat16
    top = np.argsort(-rep.floats(y, bf), kind="stable")[:8]
    indices = np.unique(np.concatenate((different[:cap], top, np.arange(4))))
    source = rep.words(
        weight.index_select(0, torch.tensor(indices, device=model.device))
    )
    stats = [0] * 6
    examples = []
    for row, i in zip(source.tolist(), indices.tolist(), strict=True):
        exact, via = dot16.dot(x.tolist(), row, bf)
        a, b = int(y[i]), int(z[i])
        for j, test in enumerate(
            (a != b, exact != via, a != exact, b != exact, a != via, b != via)
        ):
            stats[j] += int(test)
        if (a != b or exact != via or a != exact) and len(examples) < 6:
            examples.append([i, *[f"{v:04x}" for v in (a, b, exact, via)]])
    emit(
        "exact",
        label=label,
        changed=len(different),
        checked=len(indices),
        checked_stats=stats,
        examples=examples,
    )


def fixed(model, ids, name, base, projected, tile, aligned):
    """Hold per-linear shapes fixed and still vary row position and attention."""
    exact_report(
        model,
        name + ".readout",
        model.w["lm_head.weight"],
        base.trace["final"][-1],
        projected[1],
        projected[2],
    )
    fixed_base, _ = prefill(model, ids, "base", tile)
    for plan in ("base", "batch", "reverse", "split"):
        if plan == "base":
            a, b = base, fixed_base
        else:
            a = fixed_base
            b, _ = prefill(model, ids, plan, tile)
        emit(
            "fixed",
            name=name,
            tile=tile,
            plan=plan,
            summary=rep.compare(a, b),
            hashes=b.fingerprint(),
        )

    if aligned:
        reference, _ = prefill(model, ids, "base", tile, True)
        for plan in ("base", "batch", "reverse", "split", "chunk7"):
            if plan == "base":
                a, b = fixed_base, reference
            else:
                a = reference
                b, _ = prefill(model, ids, plan, tile, True)
            emit(
                "aligned",
                name=name,
                tile=tile,
                plan=plan,
                summary=rep.compare(a, b),
                hashes=b.fingerprint(),
            )


def initial_projections(model, name, base, batch):
    if not np.array_equal(base.trace["00.norm"], batch.trace["00.norm"]):
        emit("changed_norm", name=name)
        return
    for letter, stage in (("q", "q_raw"), ("k", "k_raw"), ("v", "v")):
        weight = model.w[f"model.layers.0.self_attn.{letter}_proj.weight"]
        x = base.trace["00.norm"]
        a = base.trace["00." + stage].reshape(len(x), -1)
        b = batch.trace["00." + stage].reshape(len(x), -1)
        pos = int(np.argmax(np.count_nonzero(a != b, axis=1)))
        exact_report(model, f"{name}.{letter}.{pos}", weight, x[pos], a[pos], b[pos])


@torch.inference_mode()
def study(model, name, steps, plans, tile, aligned):
    ids = seq.prompts()[name]["ids"]
    base, history = prefill(model, ids, "base")
    choices, later = baseline(model, history, base, steps)
    rep.compare(base, base)
    rep.floats(later, base.bf)
    emit(
        "anchor",
        name=name,
        ids=ids,
        greedy=choices,
        hashes=base.fingerprint(),
        continuation=rep.sha(later),
        kv_shape=list(base.kv.shape),
    )
    projected = readout(model, base)
    if not np.array_equal(projected[1], base.scores):
        raise ValueError("readout replay failed")
    batch = None
    for plan in plans:
        candidate, cache = prefill(model, ids, plan)
        summary = rep.compare(base, candidate)
        if plan == "repeat" and (
            summary["first_recorded"] is not None
            or summary["scores"][0]
            or summary["K"][0]
            or summary["V"][0]
        ):
            raise ValueError("identical prefill changed")
        if plan == "batch":
            batch = candidate
        if plan == "reverse" and batch is not None:
            emit("permutation", name=name, summary=rep.compare(batch, candidate))
        if not summary["K"][0] and not summary["V"][0] and plan != "repeat":
            # Even a divergent readout cannot change a common continuation
            # given the same live cache and teacher-forced inputs.
            follow = None
        else:
            got = resume(model, cache, choices[:-1])
            follow = [
                [rep.error(x, y, base.bf), rep.decisions(x, y, base.bf)]
                for x, y in zip(later, got, strict=True)
            ]
            if plan == "repeat" and not np.array_equal(later, got):
                raise ValueError("identical resume changed")
        emit(
            "comparison",
            name=name,
            plan=plan,
            hashes=candidate.fingerprint(),
            summary=summary,
            shape_only=[
                n for n, x in projected.items() if np.array_equal(x, candidate.scores)
            ],
            common_inputs=follow,
        )
    if tile:
        if batch is not None:
            initial_projections(model, name, base, batch)
        fixed(model, ids, name, base, projected, tile, aligned)
    emit("finished", name=name)


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("key", choices=checkpoint.ARCH)
    arg.add_argument("device", choices=("cpu", "cuda"))
    arg.add_argument("dtype", choices=("fp16", "bf16"))
    arg.add_argument("--base", type=Path, default=Path(".local/refs"))
    arg.add_argument("--fetch", action="store_true")
    arg.add_argument("--steps", default=4, type=int, choices=range(1, 65))
    arg.add_argument(
        "--prompts", nargs="+", choices=seq.prompts(), default=["sequence"]
    )
    arg.add_argument("--plans", nargs="+", choices=PLANS, default=list(PLANS))
    arg.add_argument("--tile", type=int, choices=(0, 8, 16, 32, 64), default=0)
    arg.add_argument("--aligned", action="store_true")
    arg.add_argument("--export", type=Path)
    arg.add_argument("--foreign", type=Path)
    arg.add_argument("--exchange-only", action="store_true")
    args = arg.parse_args()
    if (args.foreign or args.export or args.exchange_only) and (
        not args.export or args.key != "8B" or args.dtype != "bf16"
    ):
        arg.error("exchange requires an output and BF16 8B")
    if args.aligned and not args.tile:
        arg.error("--aligned requires a tile")
    start = time.monotonic()
    dtype = torch.float16 if args.dtype == "fp16" else torch.bfloat16
    initialize(args.device, dtype)
    _, config, source = checkpoint.inspect(args.key, args.base, args.fetch)
    tied = config["tie_word_embeddings"]
    bytes_needed = sum(
        t.size for k, t in source.items() if k != "lm_head.weight" or not tied
    )
    if args.device == "cuda" and torch.cuda.mem_get_info()[0] < bytes_needed + (
        1 << 30
    ):
        raise ValueError("insufficient device memory")
    model = seq.Decoder(config, seq.weights(source, dtype, args.device, tied=tied))
    emit(
        "loaded",
        key=args.key,
        parameter_bytes=bytes_needed,
        elapsed=round(time.monotonic() - start, 3),
    )
    if args.export:
        import exchange

        exchange.exchange(model, args.export, args.foreign)
    for name in [] if args.exchange_only else args.prompts:
        study(model, name, args.steps, args.plans, args.tile, args.aligned)
    emit(
        "complete",
        key=args.key,
        elapsed=round(time.monotonic() - start, 3),
        peak=torch.cuda.max_memory_allocated() if args.device == "cuda" else None,
    )


if __name__ == "__main__":
    main()
