"""Small eager decoder for the three pinned Qwen3 checkpoints.

These schedules are probes. Preserve values rather than merely hashing a
generated string. Positions start at zero, all requests have equal length,
there is no padding, dropout, BOS insertion, chat template or sampling.
"""

import hashlib
from dataclasses import dataclass
from pathlib import Path

import checkpoint
import torch  # ty: ignore[import-not-found]
import torch.nn.functional as F  # ty: ignore[import-not-found]


def prompts():
    data = checkpoint.load(Path(__file__).with_name("prompts.json"))
    for name, item in data.items():
        if not item["ids"] or any(
            type(t) is not int or not 0 <= t < 151669 for t in item["ids"]
        ):
            raise ValueError(f"bad input IDs for {name}")
    return data


def verify_tokens(folder):
    # Optional host check against the byte-pinned tokenizer. The accelerator
    # consumes exactly these integers, regardless of its tokenizer packages.
    from tokenizers import Tokenizer  # ty: ignore[import-not-found]

    t = Tokenizer.from_file(str(folder / "tokenizer.json"))
    if t.get_vocab_size() != 151669:
        raise ValueError("changed tokenizer vocabulary")
    for name, item in prompts().items():
        ids = t.encode(item["text"], add_special_tokens=False).ids
        if ids != item["ids"] or t.decode(ids) != item["text"]:
            raise ValueError(f"tokenization changed for {name}")


def weights(tensors, dtype, device, *, tied):
    """No model Python from the checkpoint. Map only checksummed BF16 shards."""
    files = {}
    params = {}
    for name, spec in tensors.items():
        path = spec.path
        if path not in files:
            files[path] = torch.from_file(
                str(path),
                shared=False,
                dtype=torch.bfloat16,
                size=path.stat().st_size // 2,
            )
        if spec.start % 2 or spec.size % 2:
            raise ValueError("misaligned tensor")
        if tied and name == "lm_head.weight":
            # Checkpoint inspection has already compared the two copies.
            continue
        part = files[path].narrow(0, spec.start // 2, spec.size // 2)
        params[name] = part.reshape(spec.shape).to(device=device, dtype=dtype)
    if tied:
        params["lm_head.weight"] = params["model.embed_tokens.weight"]
    return params


def norm(x, scale):
    a = x.float()
    r = torch.rsqrt(a.square().mean(-1, keepdim=True) + 1e-6)
    return scale * (a * r).to(x.dtype)


def rotate(x, co, si):
    # The two halves are paired. There is no adjacent-component permutation.
    first, second = x.chunk(2, dim=-1)
    return x * co + torch.cat((-second, first), dim=-1) * si


def aligned_attention(q, k, v, past, tile):
    """Anchor causal query tiles at absolute multiples of tile.

    A fragment of the same query tile always sees the same matrix shapes
    and row coordinates. Extra key slots to the right are masked in every
    active query. Inactive query rows are discarded. This deliberately
    duplicates work for split tiles and makes no claim about throughput.
    """
    if tile <= 0 or q.shape[2] + past != k.shape[2] or k.shape != v.shape:
        raise ValueError("attention layout")
    end = k.shape[2]
    parts = []
    for origin in range(past - past % tile, end, tile):
        stop = origin + tile
        lo = max(origin, past)
        hi = min(stop, end)
        active = q[:, :, lo - past : hi - past, :]
        queries = F.pad(active, (0, 0, lo - origin, stop - hi)).contiguous()
        keys = F.pad(k[:, :, :hi, :], (0, 0, 0, stop - hi)).contiguous()
        vals = F.pad(v[:, :, :hi, :], (0, 0, 0, stop - hi)).contiguous()
        scores = (queries @ keys.transpose(-2, -1)) * (128**-0.5)
        blocked = torch.ones((tile, stop), device=q.device, dtype=torch.bool).triu(
            1 + origin
        )
        probs = F.softmax(
            scores.masked_fill(blocked, -torch.inf), dim=-1, dtype=torch.float32
        ).to(q.dtype)
        output = probs @ vals
        parts.append(output[:, :, lo - origin : hi - origin, :])
    return torch.cat(parts, dim=2)


@dataclass
class Result:
    scores: torch.Tensor
    cache: list
    trace: dict


def raw(x):
    return x.detach().contiguous().view(torch.uint8).cpu().numpy().tobytes()


def digest(x):
    return hashlib.sha256(raw(x)).hexdigest()


def identical(a, b):
    return (
        a.shape == b.shape
        and a.dtype == b.dtype
        and torch.equal(
            a.contiguous().view(torch.uint8), b.contiguous().view(torch.uint8)
        )
    )


class Decoder:
    def __init__(self, config, params):
        self.width = config["hidden_size"]
        self.layers = config["num_hidden_layers"]
        self.heads = config["num_attention_heads"]
        self.kv = config["num_key_value_heads"]
        self.w = params
        self.device = params["model.embed_tokens.weight"].device
        self.dtype = params["model.embed_tokens.weight"].dtype
        # Form inverse frequencies on CPU before moving. The subsequent
        # position products and trigonometric instructions are device-local.
        idx = torch.arange(0, 128, 2, dtype=torch.float32, device="cpu")
        self.freq = (1.0 / (config["rope_theta"] ** (idx / 128))).to(self.device)

    def rope(self, start, end):
        pos = torch.arange(start, end, device=self.device, dtype=torch.float32)
        phase = self.freq[:, None] * pos[None, :]
        phase = torch.cat([phase.T, phase.T], dim=-1)[None, None, :, :]
        return phase.cos().to(self.dtype), phase.sin().to(self.dtype)

    @torch.inference_mode()
    def forward(
        self,
        ids,
        cache=None,
        *,
        focus=0,
        attention="eager",
        rows=False,
        tile=0,
        capture=True,
        all_scores=False,
    ):
        """Return all lanes' scores and KV, plus diagnostics for lane focus.

        rows confines each linear invocation to one token. A positive tile
        fixes the row count instead, padding a final short tile with zeros.
        Neither changes the definition of attention or normalization.
        """
        b, n = ids.shape
        if attention not in ("eager", "sdpa", "aligned") or not n or not 0 <= focus < b:
            raise ValueError("unsupported request")
        past = cache[0][0].shape[2] if cache is not None else 0
        if past + n > 40960 or (cache is not None and len(cache) != self.layers):
            raise ValueError("unsupported cache")
        result = []
        trace = {}

        def watch(name, data):
            if capture:
                # Always [tokens,...]. Clone before a consumer could mutate.
                trace[name] = data[focus].clone()

        def linear(x, w):
            if tile:
                if rows or tile < 1:
                    raise ValueError("ambiguous tile")
                # Pad each independent GEMM to the same shape. The final
                # projection only needs a small fixed request batch.
                width = 2 if w is self.w["lm_head.weight"] else tile
                flat = x.reshape(-1, x.shape[-1])
                count = flat.shape[0]
                rest = -count % width
                padded = F.pad(flat, (0, 0, 0, rest)) if rest else flat.contiguous()
                result = torch.cat([F.linear(t, w) for t in padded.split(width)])
                return result[:count].view(*x.shape[:-1], -1)
            if not rows or b * n == 1:
                return F.linear(x, w)
            flat = x.reshape(-1, x.shape[-1])
            return torch.cat([F.linear(z[None], w) for z in flat], dim=0).view(
                *x.shape[:-1], -1
            )

        h = F.embedding(ids, self.w["model.embed_tokens.weight"])
        watch("embedding", h)
        cos, sin = self.rope(past, past + n)
        mask = torch.full(
            (n, past + n),
            torch.finfo(self.dtype).min,
            device=self.device,
            dtype=self.dtype,
        ).triu(1 + past)
        for i in range(self.layers):
            label = f"{i:02d}."
            prefix = f"model.layers.{i}."

            def w(s, prefix=prefix):
                return self.w[prefix + s + ".weight"]

            def attn(s):
                return w("self_attn." + s)

            x = norm(h, w("input_layernorm"))
            watch(label + "norm", x)
            q = linear(x, attn("q_proj")).view(b, n, self.heads, 128)
            k = linear(x, attn("k_proj")).view(b, n, self.kv, 128)
            v = linear(x, attn("v_proj")).view(b, n, self.kv, 128)
            watch(label + "q_raw", q)
            watch(label + "k_raw", k)
            watch(label + "v", v)
            q = norm(q, attn("q_norm")).transpose(1, 2)
            k = norm(k, attn("k_norm")).transpose(1, 2)
            v = v.transpose(1, 2)
            watch(label + "q_norm", q.transpose(1, 2))
            watch(label + "k_norm", k.transpose(1, 2))
            q, k = rotate(q, cos, sin), rotate(k, cos, sin)
            watch(label + "q", q.transpose(1, 2))
            watch(label + "k", k.transpose(1, 2))
            if cache is not None:
                keys, values = cache[i]
                for saved in (keys, values):
                    if (
                        saved.shape != (b, self.kv, past, 128)
                        or saved.dtype != self.dtype
                        or saved.device != self.device
                    ):
                        raise ValueError("wrong cache layout")
                k, v = torch.cat([keys, k], 2), torch.cat([values, v], 2)
            result.append((k, v))
            k = k.repeat_interleave(self.heads // self.kv, dim=1)
            v = v.repeat_interleave(self.heads // self.kv, dim=1)
            if attention == "eager":
                # Keep the scaling separate. Only softmax promotes to binary32.
                scaled = (q @ k.transpose(-2, -1)) * (128**-0.5)
                probs = F.softmax(scaled + mask, dim=-1, dtype=torch.float32).to(
                    q.dtype
                )
                y = probs @ v
            elif attention == "aligned":
                y = aligned_attention(q, k, v, past, tile)
            else:
                y = F.scaled_dot_product_attention(
                    q, k, v, attn_mask=mask, dropout_p=0.0
                )
            y = y.transpose(1, 2).reshape(b, n, -1).contiguous()
            watch(label + "attention", y)
            y = linear(y, attn("o_proj"))
            watch(label + "projection", y)
            h = h + y
            watch(label + "residual", h)
            x = norm(h, w("post_attention_layernorm"))
            watch(label + "post", x)
            gate = linear(x, w("mlp.gate_proj"))
            up = linear(x, w("mlp.up_proj"))
            watch(label + "gate", gate)
            watch(label + "up", up)
            mid = F.silu(gate) * up
            watch(label + "activated", mid)
            h = h + linear(mid, w("mlp.down_proj"))
            watch(label + "hidden", h)
        x = norm(h, self.w["model.norm.weight"])
        watch("final", x)
        selected = x if all_scores else x[:, -1:]
        logits = linear(selected, self.w["lm_head.weight"])
        return Result(logits, result, trace)
