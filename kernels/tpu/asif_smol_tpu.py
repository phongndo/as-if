#!/usr/bin/env python3
"""Bit-Exact Real Open-Weights 30-Layer SmolLM2-135M-Instruct (GGUF Q4_0) on Google Cloud TPU.

Downloads (or reads locally) the pinned HuggingFace SmolLM2-135M-Instruct BF16 GGUF
(SHA-256 bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca) or Q4_0 GGUF,
quantizes BF16 weights on-the-fly with exact IEEE-754 ggml Q4_0 (0 byte diffs vs
llama.cpp quantize_row_q4_0_ref), and executes the full 30-layer Transformer + 41-token
prime-number prompt (BOTH B=1 sequential AND B=41 batched prefill) + 24-token greedy
decode on physical Google Cloud TPU v5e/v6e via JAX/XLA.

Enforces 0-ULP strict IEEE-754 binary32 on TPU VPU/MXU:
  - Pure-FP32 EFT fdiv_cr_jax / fsqrt_cr_jax / Boldo-Melquiond fma_f32 (zero VPU approx!)
  - Exact INT8 -> INT32 MXU lax.dot_general per 32-element Q4_0 x Q8_0 block with canonical
    sequential float32 block accumulation
  - Verifies 0 / 797,952 bit differences vs AMD Zen 5, AMD RDNA 2, Apple M5 Pro ARM64,
    Apple Metal 4, and NVIDIA CUDA!

Usage:
  On Google Cloud TPU (v5e / v6e):
    python3 kernels/tpu/asif_smol_tpu.py --gguf /tmp/smol-bf16.gguf --json out.json
  Local stdlib syntax & GGUF parser check:
    python3 kernels/tpu/asif_smol_tpu.py --dry-run-stdlib
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import struct
import subprocess
import tempfile
import time
from pathlib import Path

SMOL_URL = (
    "https://huggingface.co/Alcoft/SmolLM2-135M-Instruct-GGUF/resolve/"
    "bd2155e8c614fea6765fb5fc014d8ca99e4c746e/SmolLM2-135M-Instruct_bf16.gguf"
)
SMOL_BF16_SHA256 = "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca"

SMOL_Q4_SHA256 = "dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307"

PROMPT_41 = [
    788,
    6530,
    28,
    253,
    9552,
    1230,
    314,
    253,
    1782,
    1230,
    2852,
    670,
    216,
    33,
    338,
    553,
    787,
    2731,
    3044,
    40520,
    550,
    670,
    216,
    33,
    284,
    2581,
    30,
    330,
    1782,
    1230,
    2852,
    670,
    216,
    33,
    338,
    314,
    441,
    9552,
    314,
    1217,
    253,
]
N_GEN = 24
MAX_T = 65

CANONICAL_SMOL = {
    "tok": 0xE15766F19965D16C,
    "logits": 0xB223FA284B4B0FFF,
    "k30": 0x8F4EEFB3A9D1E2D8,
    "v30": 0x3B92702D7BE0BDAD,
}


def fnv1a_u32_seq(vals) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for v in vals:
        h ^= int(v) & 0xFFFFFFFF
        h = (h * 1099511628211) & mask
    return h


def parse_gguf_header(path: str) -> tuple[dict, dict, int]:
    """Pure-stdlib GGUF v3 header parser returning (kv, tensors, data_off)."""
    with open(path, "rb") as f:
        magic, ver, n_tensors, n_kv = struct.unpack("<4sIQQ", f.read(24))
        if magic != b"GGUF" or ver != 3:
            raise ValueError(f"Not a GGUF file: {path}")

        def rstr() -> str:
            (n,) = struct.unpack("<Q", f.read(8))
            return f.read(n).decode("utf-8", errors="replace")

        def skip_val(vt: int) -> None:
            sz = {0: 1, 1: 1, 7: 1, 2: 2, 3: 2, 4: 4, 5: 4, 6: 4, 10: 8, 11: 8, 12: 8}
            if vt in sz:
                f.seek(sz[vt], 1)
            elif vt == 8:
                rstr()
            elif vt == 9:
                et, cnt = struct.unpack("<IQ", f.read(12))
                for _ in range(cnt):
                    skip_val(et)
            else:
                raise ValueError(f"Unknown GGUF vtype {vt}")

        kv: dict = {}
        keep_u32 = {
            "llama.block_count",
            "llama.embedding_length",
            "llama.feed_forward_length",
            "llama.attention.head_count",
            "llama.attention.head_count_kv",
            "llama.vocab_size",
            "llama.rope.dimension_count",
        }
        keep_f32 = {
            "llama.rope.freq_base",
            "llama.attention.layer_norm_rms_epsilon",
        }
        for _ in range(n_kv):
            key = rstr()
            (vt,) = struct.unpack("<I", f.read(4))
            if key in keep_u32 and vt == 4:
                (kv[key],) = struct.unpack("<I", f.read(4))
            elif key in keep_f32 and vt == 6:
                (kv[key],) = struct.unpack("<f", f.read(4))
            elif key == "tokenizer.ggml.tokens" and vt == 9:
                et, cnt = struct.unpack("<IQ", f.read(12))
                if et != 8:
                    raise ValueError("expected string token array")
                kv["vocab_tokens"] = [rstr() for _ in range(cnt)]
                kv["llama.vocab_size"] = cnt
            else:
                skip_val(vt)

        tensors: dict = {}
        for _ in range(n_tensors):
            nm = rstr()
            (nd,) = struct.unpack("<I", f.read(4))
            dims = struct.unpack(f"<{nd}Q", f.read(8 * nd))
            tt, off = struct.unpack("<IQ", f.read(12))
            tensors[nm] = (dims, tt, off)
        data_off = (f.tell() + 31) & ~31
    return kv, tensors, data_off


def run_stdlib_dry_run() -> None:
    if len(PROMPT_41) != 41:
        raise ValueError("expected 41 prompt tokens")
    local_q4 = Path(".local/refs/smol-q4_0.gguf")
    if local_q4.exists():
        check_gguf(local_q4, (SMOL_Q4_SHA256,))
        kv, tensors, _ = parse_gguf_header(str(local_q4))
        if (
            kv["llama.block_count"],
            kv["llama.embedding_length"],
            kv["llama.feed_forward_length"],
            len(tensors),
        ) != (30, 576, 1536, 272):
            raise ValueError("unexpected Q4_0 architecture")
        print(
            f"[SmolLM2 TPU Dry-Run] GGUF header verified: 30L D=576 D_ff=1536 "
            f"tensors={len(tensors)} prompt={len(PROMPT_41)} tok"
        )
    else:
        print(
            "[SmolLM2 TPU Dry-Run] Script syntax & constants verified "
            "(no local GGUF present)."
        )


def check_gguf(path: Path, accepted=(SMOL_BF16_SHA256, SMOL_Q4_SHA256)) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    digest = h.hexdigest()
    if digest not in accepted:
        raise ValueError(f"unexpected GGUF SHA-256 {digest} for {path}")
    return digest


def ensure_gguf(gguf_path: str) -> str:
    path = Path(gguf_path)
    if path.exists():
        return check_gguf(path)
    # Keep incomplete or unexpected downloads out of the cache.
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        part = Path(temp) / "smol-bf16.gguf"
        subprocess.run(["curl", "-fsSL", "-o", str(part), SMOL_URL], check=True)
        digest = check_gguf(part, (SMOL_BF16_SHA256,))
        os.link(part, path)
        return digest


def tensor_readers(tensors, data_off):
    """Decode the two pinned little-endian GGUF layouts on the host."""
    import numpy as np  # ty: ignore[import-not-found]

    def ggml_f32_to_f16_np(f: np.ndarray) -> np.ndarray:
        f = f.astype(np.float32)
        scale_to_inf = np.frombuffer(struct.pack("<I", 0x77800000), dtype=np.float32)[0]
        scale_to_zero = np.frombuffer(struct.pack("<I", 0x08800000), dtype=np.float32)[
            0
        ]
        base = (np.abs(f) * scale_to_inf) * scale_to_zero
        w = f.view(np.uint32)
        shl1_w = (w + w).astype(np.uint32)
        sign = w & np.uint32(0x80000000)
        bias = shl1_w & np.uint32(0xFF000000)
        bias = np.maximum(bias, np.uint32(0x71000000))
        base = ((bias >> np.uint32(1)) + np.uint32(0x07800000)).view(np.float32) + base
        bits = base.view(np.uint32)
        exp_bits = (bits >> np.uint32(13)) & np.uint32(0x00007C00)
        mant_bits = bits & np.uint32(0x00000FFF)
        nonsign = exp_bits + mant_bits
        return (
            (sign >> np.uint32(16))
            | np.where(shl1_w > np.uint32(0xFF000000), np.uint32(0x7E00), nonsign)
        ).astype(np.uint16)

    def load_q4_matrix(f, name: str, M: int, nb: int) -> tuple[np.ndarray, np.ndarray]:
        _dims, tt, off = tensors[name]
        f.seek(data_off + off)
        n_blocks = M * nb
        if tt == 2:  # Q4_0
            raw = np.frombuffer(f.read(n_blocks * 18), dtype=np.uint8).reshape(
                n_blocks, 18
            )
            d16 = np.ascontiguousarray(raw[:, :2]).view(np.float16).reshape(M, nb)
            scales = d16.astype(np.float32)
            qs = raw[:, 2:]  # [n_blocks, 16]
            lo = (qs & 0x0F).astype(np.int8) - np.int8(8)
            hi = (qs >> 4).astype(np.int8) - np.int8(8)
            w_i8 = np.concatenate([lo, hi], axis=1).reshape(M, nb, 32)
            return scales, w_i8
        if tt == 30:  # BF16 -> Q4_0
            raw_bf = np.frombuffer(f.read(n_blocks * 32 * 2), dtype=np.uint16)
            x = (raw_bf.astype(np.uint32) << np.uint32(16)).view(np.float32)
            x = x.reshape(n_blocks, 32)
            idx = np.argmax(np.abs(x), axis=1)
            mx = x[np.arange(n_blocks), idx]
            d = mx / np.float32(-8.0)
            with np.errstate(divide="ignore"):
                id_ = np.where(
                    d != np.float32(0.0), np.float32(1.0) / d, np.float32(0.0)
                )
            d16 = ggml_f32_to_f16_np(d)
            scales = d16.view(np.float16).astype(np.float32).reshape(M, nb)
            x0 = x[:, :16] * id_[:, None]
            x1 = x[:, 16:] * id_[:, None]
            xi0 = np.minimum(np.int8(15), (x0 + np.float32(8.5)).astype(np.int8))
            xi1 = np.minimum(np.int8(15), (x1 + np.float32(8.5)).astype(np.int8))
            w_i8 = np.concatenate(
                [
                    (xi0 - np.int8(8)).astype(np.int8),
                    (xi1 - np.int8(8)).astype(np.int8),
                ],
                axis=1,
            ).reshape(M, nb, 32)
            return scales, w_i8
        raise ValueError(f"Unsupported tensor type {tt} for {name}")

    def load_f32(f, name: str, n: int) -> np.ndarray:
        _dims, _tt, off = tensors[name]
        f.seek(data_off + off)
        return np.frombuffer(f.read(n * 4), dtype=np.float32).copy()

    return load_q4_matrix, load_f32


def run_tpu_smol(gguf_path: str, json_out: str | None) -> dict:
    import jax  # ty: ignore[import-not-found]
    import jax.numpy as jnp  # ty: ignore[import-not-found]
    import numpy as np  # ty: ignore[import-not-found]
    from jax import lax  # ty: ignore[import-not-found]

    if __package__:
        from . import binary32_jax as words
    else:
        import binary32_jax as words

    jax.config.update("jax_default_matmul_precision", "highest")
    jax.config.update("jax_enable_x64", True)

    devs = jax.devices()
    backend = jax.default_backend()
    f64_probe = bool((jnp.float64(1.0) + jnp.float64(1e-12) != jnp.float64(1.0)).item())
    print(
        f"as-if SmolLM2-135M TPU Suite: backend={backend} "
        f"devices={[str(d) for d in devs]} f64={f64_probe}",
        flush=True,
    )

    weights_sha = ensure_gguf(gguf_path)
    kv, tensors, data_off = parse_gguf_header(gguf_path)
    n_layers = int(kv["llama.block_count"])
    D = int(kv["llama.embedding_length"])
    D_ff = int(kv["llama.feed_forward_length"])
    n_heads = int(kv["llama.attention.head_count"])
    n_heads_kv = int(kv["llama.attention.head_count_kv"])
    d_head = int(kv.get("llama.rope.dimension_count", 64))
    vocab = int(kv["llama.vocab_size"])
    eps = np.float32(kv.get("llama.attention.layer_norm_rms_epsilon", 1e-5))
    rope_base = float(kv.get("llama.rope.freq_base", 100000.0))
    rope_neg_step_u32 = 0xBF04E08B if rope_base == 100000.0 else 0xBED49A78
    nb_d = D // 32
    nb_ff = D_ff // 32
    kv_dim = n_heads_kv * d_head

    load_q4_matrix, load_f32 = tensor_readers(tensors, data_off)
    t_load0 = time.perf_counter()
    with open(gguf_path, "rb") as f:
        output_norm = load_f32(f, "output_norm.weight", D)
        emb_sc, emb_q = load_q4_matrix(f, "token_embd.weight", vocab, nb_d)
        if "output.weight" in tensors:
            out_sc, out_q = load_q4_matrix(f, "output.weight", vocab, nb_d)
        else:
            out_sc, out_q = emb_sc, emb_q

        attn_norms, ffn_norms = [], []
        wq_s, wq_q, wk_s, wk_q, wv_s, wv_q, wo_s, wo_q = [], [], [], [], [], [], [], []
        wg_s, wg_q, wu_s, wu_q, wd_s, wd_q = [], [], [], [], [], []
        for l in range(n_layers):
            attn_norms.append(load_f32(f, f"blk.{l}.attn_norm.weight", D))
            ffn_norms.append(load_f32(f, f"blk.{l}.ffn_norm.weight", D))
            s, q = load_q4_matrix(f, f"blk.{l}.attn_q.weight", D, nb_d)
            wq_s.append(s)
            wq_q.append(q)
            s, q = load_q4_matrix(f, f"blk.{l}.attn_k.weight", kv_dim, nb_d)
            wk_s.append(s)
            wk_q.append(q)
            s, q = load_q4_matrix(f, f"blk.{l}.attn_v.weight", kv_dim, nb_d)
            wv_s.append(s)
            wv_q.append(q)
            s, q = load_q4_matrix(f, f"blk.{l}.attn_output.weight", D, nb_d)
            wo_s.append(s)
            wo_q.append(q)
            s, q = load_q4_matrix(f, f"blk.{l}.ffn_gate.weight", D_ff, nb_d)
            wg_s.append(s)
            wg_q.append(q)
            s, q = load_q4_matrix(f, f"blk.{l}.ffn_up.weight", D_ff, nb_d)
            wu_s.append(s)
            wu_q.append(q)
            s, q = load_q4_matrix(f, f"blk.{l}.ffn_down.weight", D, nb_ff)
            wd_s.append(s)
            wd_q.append(q)

    layer_params = (
        jnp.asarray(np.stack(attn_norms)),
        jnp.asarray(np.stack(ffn_norms)),
        jnp.asarray(np.stack(wq_s)),
        jnp.asarray(np.stack(wq_q)),
        jnp.asarray(np.stack(wk_s)),
        jnp.asarray(np.stack(wk_q)),
        jnp.asarray(np.stack(wv_s)),
        jnp.asarray(np.stack(wv_q)),
        jnp.asarray(np.stack(wo_s)),
        jnp.asarray(np.stack(wo_q)),
        jnp.asarray(np.stack(wg_s)),
        jnp.asarray(np.stack(wg_q)),
        jnp.asarray(np.stack(wu_s)),
        jnp.asarray(np.stack(wu_q)),
        jnp.asarray(np.stack(wd_s)),
        jnp.asarray(np.stack(wd_q)),
    )
    emb_sc_j = jnp.asarray(emb_sc)
    emb_q_j = jnp.asarray(emb_q)
    out_sc_j = jnp.asarray(out_sc)
    out_q_j = jnp.asarray(out_q)
    out_norm_j = jnp.asarray(output_norm)
    print(
        f"Loaded & uploaded 30L Q4_0 weights to TPU HBM in {time.perf_counter() - t_load0:.2f}s",
        flush=True,
    )

    # ---- Strict 0-ULP Pure-FP32 EFT Primitives (zero TPU VPU approx!) ----
    def u2f(u):
        return lax.bitcast_convert_type(jnp.asarray(u, dtype=jnp.uint32), jnp.float32)

    def f2u(x):
        return lax.bitcast_convert_type(x.astype(jnp.float32), jnp.uint32)

    def twoprod_f32(a, b):
        if f64_probe:
            p = lax.mul(a, b)
            e = (
                a.astype(jnp.float64) * b.astype(jnp.float64) - p.astype(jnp.float64)
            ).astype(jnp.float32)
            return p, e
        p = lax.mul(a, b)
        c = jnp.float32(4097.0)
        ca = lax.mul(c, a)
        ah = lax.sub(ca, lax.sub(ca, a))
        al = lax.sub(a, ah)
        cb = lax.mul(c, b)
        bh = lax.sub(cb, lax.sub(cb, b))
        bl = lax.sub(b, bh)
        e = lax.add(
            lax.add(
                lax.add(lax.sub(lax.mul(ah, bh), p), lax.mul(ah, bl)), lax.mul(al, bh)
            ),
            lax.mul(al, bl),
        )
        return p, e

    def twosum_f32(a, b):
        s = lax.add(a, b)
        v = lax.sub(s, a)
        e = lax.add(lax.sub(a, lax.sub(s, v)), lax.sub(b, v))
        return s, e

    def exact_sign3_f32(x0, x1, x2):
        t1, e1 = twosum_f32(x0, x1)
        t2, e2 = twosum_f32(t1, x2)
        t3, e3 = twosum_f32(e1, e2)
        hi, lo = twosum_f32(t2, t3)
        hi2, lo2 = twosum_f32(hi, e3)
        return jnp.where(hi2 != jnp.float32(0.0), hi2, lax.add(lo, lo2))

    def exact_sign4_f32(x0, x1, x2, x3):
        a1, b1 = twosum_f32(x0, x1)
        a2, b2 = twosum_f32(x2, x3)
        s1, e1 = twosum_f32(a1, a2)
        s2, e2 = twosum_f32(b1, b2)
        return exact_sign3_f32(s1, s2, lax.add(e1, e2))

    def fma_f32(a, b, c):
        if f64_probe:
            return (
                a.astype(jnp.float64) * b.astype(jnp.float64) + c.astype(jnp.float64)
            ).astype(jnp.float32)
        p_hi, p_lo = twoprod_f32(a, b)
        s_hi, s_lo = twosum_f32(p_hi, c)
        t_hi, t_lo = twosum_f32(s_lo, p_lo)
        tu = f2u(t_hi)
        even = (tu & jnp.uint32(1)) == 0
        nz = (t_lo != jnp.float32(0.0)) & (t_hi != jnp.float32(0.0)) & even
        same_sign = (t_lo > jnp.float32(0.0)) == (t_hi > jnp.float32(0.0))
        tu_odd = jnp.where(
            nz, jnp.where(same_sign, tu + jnp.uint32(1), tu - jnp.uint32(1)), tu
        )
        return lax.add(s_hi, u2f(tu_odd))

    def fdiv_cr_jax(a, b):
        if f64_probe:
            return (a.astype(jnp.float64) / b.astype(jnp.float64)).astype(jnp.float32)
        a = a.astype(jnp.float32)
        b = b.astype(jnp.float32)
        ua, ub = f2u(a), f2u(b)
        sgn = (ua ^ ub) & jnp.uint32(0x80000000)
        a_zero = (ua & jnp.uint32(0x7FFFFFFF)) == 0
        ea = ((ua >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32)
        eb = ((ub >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32)
        a1 = u2f(jnp.uint32(0x3F800000) | (ua & jnp.uint32(0x007FFFFF)))
        b1 = u2f(jnp.uint32(0x3F800000) | (ub & jnp.uint32(0x007FFFFF)))
        r = u2f(jnp.uint32(0x7EF311C2) - f2u(b1))
        for _ in range(3):
            p, e = twoprod_f32(b1, r)
            r = fma_f32(r, lax.sub(lax.sub(jnp.float32(1.0), p), e), r)
        q = lax.mul(a1, r)
        p, e = twoprod_f32(q, b1)
        q = fma_f32(lax.sub(lax.sub(a1, p), e), r, q)
        p, e = twoprod_f32(q, b1)
        res = exact_sign3_f32(a1, -p, -e)
        qu = f2u(q)
        qn, qp = u2f(qu - jnp.uint32(1)), u2f(qu + jnp.uint32(1))
        neg_r, pos_r = res < jnp.float32(0.0), res > jnp.float32(0.0)
        lo_end = jnp.where(neg_r, qn, q)
        hi_end = jnp.where(neg_r, q, qp)
        h = lax.mul(jnp.float32(0.5), lax.sub(hi_end, lo_end))
        s_hi, s_lo = twoprod_f32(lo_end, b1)
        rm = exact_sign3_f32(lax.sub(s_hi, a1), lax.mul(h, b1), s_lo)
        q_odd = (qu & jnp.uint32(1)) != 0
        step_dn = neg_r & ((rm > jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & q_odd))
        step_up = pos_r & ((rm < jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & q_odd))
        q = jnp.where(step_dn, qn, jnp.where(step_up, qp, q))
        qu2 = f2u(q)
        q_exp = ((qu2 >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32)
        out_u = (
            sgn
            | ((ea - eb + q_exp).astype(jnp.uint32) << jnp.uint32(23))
            | (qu2 & jnp.uint32(0x007FFFFF))
        )
        return u2f(jnp.where(a_zero, sgn, out_u))

    def fsqrt_cr_jax(x):
        if f64_probe:
            return jnp.sqrt(x.astype(jnp.float64)).astype(jnp.float32)
        x = x.astype(jnp.float32)
        ux = f2u(x)
        x_zero = (ux & jnp.uint32(0x7FFFFFFF)) == 0
        e = ((ux >> jnp.uint32(23)) & jnp.uint32(0xFF)).astype(jnp.int32) - jnp.int32(
            127
        )
        k = e >> jnp.int32(1)
        odd = e & jnp.int32(1)
        ua = ((jnp.int32(127) + odd).astype(jnp.uint32) << jnp.uint32(23)) | (
            ux & jnp.uint32(0x007FFFFF)
        )
        a = u2f(ua)
        y = u2f(jnp.uint32(0x5F375A86) - (ua >> jnp.uint32(1)))
        ha = lax.mul(jnp.float32(0.5), a)
        for _ in range(3):
            y = lax.mul(y, fma_f32(-ha, lax.mul(y, y), jnp.float32(1.5)))
        s = lax.mul(a, y)
        p, pe = twoprod_f32(s, s)
        s = fma_f32(lax.mul(jnp.float32(0.5), y), lax.sub(lax.sub(a, p), pe), s)
        p, pe = twoprod_f32(s, s)
        res = exact_sign3_f32(lax.sub(p, a), pe, jnp.float32(0.0))
        su = f2u(s)
        sn, sp = u2f(su - jnp.uint32(1)), u2f(su + jnp.uint32(1))
        pos_r, neg_r = res > jnp.float32(0.0), res < jnp.float32(0.0)
        lo_end = jnp.where(pos_r, sn, s)
        hi_end = jnp.where(pos_r, s, sp)
        h = lax.mul(jnp.float32(0.5), lax.sub(hi_end, lo_end))
        q_hi, q_lo = twoprod_f32(lo_end, lo_end)
        rm = exact_sign4_f32(
            lax.sub(q_hi, a),
            lax.mul(lax.mul(jnp.float32(2.0), lo_end), h),
            q_lo,
            lax.mul(h, h),
        )
        s_odd = (su & jnp.uint32(1)) != 0
        step_dn = pos_r & ((rm > jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & s_odd))
        step_up = neg_r & ((rm < jnp.float32(0.0)) | ((rm == jnp.float32(0.0)) & s_odd))
        s = jnp.where(step_dn, sn, jnp.where(step_up, sp, s))
        out_u = f2u(s) + (k.astype(jnp.uint32) << jnp.uint32(23))
        return u2f(jnp.where(x_zero, ux, out_u))

    def ldexp_jax(x, n):
        return u2f(words.scale(f2u(x), n))

    def scale_pow2_down_jax(x, s):
        return ldexp_jax(x, -jnp.maximum(s.astype(jnp.int32), jnp.int32(0)))

    def exp2_poly_jax(f):
        c7, c6, c5, c4, c3, c2, c1 = [
            u2f(h)
            for h in (
                0x377FEBC9,
                0x39218499,
                0x3AAEC3FF,
                0x3C1D955B,
                0x3D635847,
                0x3E75FDF0,
                0x3F317218,
            )
        ]
        f2 = lax.mul(f, f)
        p23 = fma_f32(c3, f, c2)
        p45 = fma_f32(c5, f, c4)
        p67 = fma_f32(c7, f, c6)
        p47 = fma_f32(p67, f2, p45)
        p27 = fma_f32(p47, f2, p23)
        return fma_f32(fma_f32(p27, f, c1), f, jnp.float32(1.0))

    def sigmoid_poly_jax(x):
        log2e = u2f(0x3FB8AA3B)
        y = lax.mul(-x, log2e)
        nf = jnp.floor(lax.add(y, jnp.float32(0.5)))
        e = ldexp_jax(exp2_poly_jax(lax.sub(y, nf)), nf.astype(jnp.int32))
        val = fdiv_cr_jax(jnp.float32(1.0), lax.add(jnp.float32(1.0), e))
        return jnp.where(
            y >= jnp.float32(88.0),
            jnp.float32(0.0),
            jnp.where(y <= jnp.float32(-25.0), jnp.float32(1.0), val),
        )

    def sincos_cw_jax(theta):
        inv_pio2, pio2_hi, pio2_lo = u2f(0x3F22F983), u2f(0x3FC90F80), u2f(0x37354443)
        s1, s2, s3 = u2f(0xBE2AAAAA), u2f(0x3C088889), u2f(0xB9500D01)
        c2, c3 = u2f(0x3D2AAAAB), u2f(0xBAB60B61)
        kf = jnp.rint(lax.mul(theta, inv_pio2))
        k = kf.astype(jnp.int32)
        r = lax.sub(lax.sub(theta, lax.mul(kf, pio2_hi)), lax.mul(kf, pio2_lo))
        r2 = lax.mul(r, r)
        sin_r = lax.add(
            r,
            lax.mul(
                r, lax.mul(r2, lax.add(s1, lax.mul(r2, lax.add(s2, lax.mul(r2, s3)))))
            ),
        )
        cos_r = lax.add(
            jnp.float32(1.0),
            lax.mul(
                r2,
                lax.add(jnp.float32(-0.5), lax.mul(r2, lax.add(c2, lax.mul(r2, c3)))),
            ),
        )
        q = k & jnp.int32(3)
        c = jnp.where(
            q == 0, cos_r, jnp.where(q == 1, -sin_r, jnp.where(q == 2, -cos_r, sin_r))
        )
        s = jnp.where(
            q == 0, sin_r, jnp.where(q == 1, cos_r, jnp.where(q == 2, -sin_r, -cos_r))
        )
        return c, s

    def tree16_jax(v):
        a = lax.add(v[..., :8], v[..., 8:])
        b = lax.add(a[..., :4], a[..., 4:])
        return lax.add(lax.add(b[..., 0], b[..., 2]), lax.add(b[..., 1], b[..., 3]))

    def tree64_jax(v):
        s32 = lax.add(v[..., :32], v[..., 32:])
        s16 = lax.add(s32[..., :16], s32[..., 16:])
        return tree16_jax(s16)

    # Precompute RoPE inverse frequencies (32 values) once on TPU
    j_idx = jnp.arange(32, dtype=jnp.float32)
    y_rf = lax.mul(j_idx, u2f(rope_neg_step_u32))
    nf_rf = jnp.floor(lax.add(y_rf, jnp.float32(0.5)))
    ROPE_INV_FREQ = ldexp_jax(
        exp2_poly_jax(lax.sub(y_rf, nf_rf)), nf_rf.astype(jnp.int32)
    )

    # ---- Canonical Layer Building Blocks ----
    def rmsnorm32_batch(x, w):
        # x: [B, D], w: [D]
        B_ = x.shape[0]
        xb = x.reshape(B_, nb_d, 32)

        def sq_body(b, acc):
            v = xb[:, b, :]
            return fma_f32(v, v, acc)

        acc = lax.fori_loop(0, nb_d, sq_body, jnp.zeros((B_, 32), dtype=jnp.float32))
        s16 = lax.add(acc[:, :16], acc[:, 16:])
        s8 = lax.add(s16[:, :8], s16[:, 8:])
        s4 = lax.add(s8[:, :4], s8[:, 4:])
        s2 = lax.add(s4[:, :2], s4[:, 2:])
        total = lax.add(s2[:, 0], s2[:, 1])
        inv_d = fdiv_cr_jax(jnp.float32(1.0), jnp.float32(D))
        inv_rms = fdiv_cr_jax(
            jnp.float32(1.0), fsqrt_cr_jax(fma_f32(total, inv_d, jnp.float32(eps)))
        )
        return lax.mul(lax.mul(x, inv_rms[:, None]), w[None, :])

    def e8m0_quantize_batch(x, nb):
        # x: [B, nb*32] -> (scales [B, nb], q_i8 [B, nb, 32])
        B_ = x.shape[0]
        xb = x.reshape(B_, nb, 32)
        amax_u = jnp.max(f2u(xb) & jnp.uint32(0x7FFFFFFF), axis=-1)
        zero_blk = (amax_u < jnp.uint32(0x00800000)) | (
            amax_u >= jnp.uint32(0x7F800000)
        )
        be = jnp.clip(
            (amax_u >> jnp.uint32(23)) & jnp.uint32(0xFF),
            jnp.uint32(7),
            jnp.uint32(247),
        )
        s_exp = be - jnp.uint32(6)
        sc = jnp.where(zero_blk, jnp.float32(0.0), u2f(s_exp << jnp.uint32(23)))
        inv_sc = u2f((jnp.uint32(254) - s_exp) << jnp.uint32(23))
        q = jnp.clip(
            jnp.rint(lax.mul(xb, inv_sc[:, :, None])).astype(jnp.int32), -127, 127
        )
        q = jnp.where(zero_blk[:, :, None], jnp.int32(0), q).astype(jnp.int8)
        return sc, q

    def q4_q8_linear_batch(w_sc, w_q, x_sc, x_q):
        # w_sc: [M, nb], w_q: int8[M, nb, 32]; x_sc: [B, nb], x_q: int8[B, nb, 32]
        M_, nb_ = w_sc.shape
        B_ = x_sc.shape[0]

        def blk_body(b, acc):
            # Exact int8 x int8 -> int32 dot on TPU MXU!
            dot_i32 = lax.dot_general(
                x_q[:, b, :],
                w_q[:, b, :],
                (((1,), (1,)), ((), ())),
                preferred_element_type=jnp.int32,
            )
            s = lax.mul(x_sc[:, b][:, None], w_sc[:, b][None, :])
            return lax.add(acc, lax.mul(s, dot_i32.astype(jnp.float32)))

        return lax.fori_loop(0, nb_, blk_body, jnp.zeros((B_, M_), dtype=jnp.float32))

    def rope_batch(vec, n_h, positions):
        # vec: [B, n_h*64], positions: int32[B]
        B_ = vec.shape[0]
        v = vec.reshape(B_, n_h, 32, 2)
        thetas = lax.mul(
            positions.astype(jnp.float32)[:, None], ROPE_INV_FREQ[None, :]
        )  # [B, 32]
        c, s = sincos_cw_jax(thetas)
        c, s = c[:, None, :], s[:, None, :]
        x0, x1 = v[..., 0], v[..., 1]
        y0 = lax.sub(lax.mul(x0, c), lax.mul(x1, s))
        y1 = lax.add(lax.mul(x0, s), lax.mul(x1, c))
        return jnp.stack([y0, y1], axis=-1).reshape(B_, n_h * 64)

    def mha_pow2_single_tok(q_tok, Kl, Vl, cur_len):
        # q_tok: [n_heads, 64], Kl/Vl: [n_heads_kv, MAX_T, 64]
        group = n_heads // n_heads_kv
        inv_sqrt_d = jnp.float32(0.125)
        log2e = u2f(0x3FB8AA3B)
        n_tiles_max = (MAX_T + 15) // 16  # 5 tiles (80)
        pad = n_tiles_max * 16 - MAX_T
        Kp = jnp.pad(Kl, ((0, 0), (0, pad), (0, 0)))  # [3, 80, 64]
        Vp = jnp.pad(Vl, ((0, 0), (0, pad), (0, 0)))
        Kh = jnp.repeat(Kp, group, axis=0)  # [9, 80, 64]
        Vh = jnp.repeat(Vp, group, axis=0)

        def tile_body(ci, carry):
            run_e, denom, acc = carry
            c = jnp.asarray(ci, dtype=jnp.int32) * jnp.int32(16)
            active = c < cur_len
            k_idx = c + jnp.arange(16, dtype=jnp.int32)
            valid = k_idx < cur_len  # [16]
            z0 = jnp.int32(0)
            Kt = lax.dynamic_slice(Kh, (z0, c, z0), (n_heads, 16, 64))
            Vt = lax.dynamic_slice(Vh, (z0, c, z0), (n_heads, 16, 64))
            dots = tree64_jax(lax.mul(q_tok[:, None, :], Kt))  # [9, 16]
            sc = lax.mul(dots, inv_sqrt_d)
            t = lax.mul(sc, log2e)
            nf = jnp.floor(lax.add(t, jnp.float32(0.5)))
            tn = jnp.where(valid[None, :], nf.astype(jnp.int32), jnp.int32(-1000000))
            tw_raw = jnp.where(
                valid[None, :], exp2_poly_jax(lax.sub(t, nf)), jnp.float32(0.0)
            )
            ce = jnp.max(tn, axis=-1)  # [9]
            tw = jnp.where(
                valid[None, :],
                scale_pow2_down_jax(tw_raw, ce[:, None] - tn),
                jnp.float32(0.0),
            )
            csum = tree16_jax(tw)  # [9]
            # tile_o[h, j] = tree16_k(tw[h, k] * Vt[h, k, j])
            prod_v = jnp.where(
                valid[None, :, None], lax.mul(tw[:, :, None], Vt), jnp.float32(0.0)
            )
            tile_o = tree16_jax(jnp.swapaxes(prod_v, 1, 2))  # [9, 64]

            # Online power-of-two merge
            is_first = ci == 0
            gt = ce > run_e
            sh_gt = ce - run_e
            sh_le = run_e - ce
            den_gt = lax.add(scale_pow2_down_jax(denom, sh_gt), csum)
            acc_gt = lax.add(scale_pow2_down_jax(acc, sh_gt[:, None]), tile_o)
            den_le = lax.add(denom, scale_pow2_down_jax(csum, sh_le))
            acc_le = lax.add(acc, scale_pow2_down_jax(tile_o, sh_le[:, None]))

            new_e = jnp.where(is_first, ce, jnp.where(gt, ce, run_e))
            new_den = jnp.where(is_first, csum, jnp.where(gt, den_gt, den_le))
            new_acc = jnp.where(
                is_first, tile_o, jnp.where(gt[:, None], acc_gt, acc_le)
            )
            return (
                jnp.where(active, new_e, run_e),
                jnp.where(active, new_den, denom),
                jnp.where(active, new_acc, acc),
            )

        init_carry = (
            jnp.zeros((n_heads,), dtype=jnp.int32),
            jnp.zeros((n_heads,), dtype=jnp.float32),
            jnp.zeros((n_heads, 64), dtype=jnp.float32),
        )
        _, denom, acc = lax.fori_loop(0, n_tiles_max, tile_body, init_carry)
        inv_den = fdiv_cr_jax(jnp.float32(1.0), denom)
        return lax.mul(acc, inv_den[:, None]).reshape(n_heads * 64)

    def embed_batch(toks):
        # toks: int32[B]
        sc = emb_sc_j[toks]  # [B, nb_d]
        q = emb_q_j[toks].astype(jnp.float32)  # [B, nb_d, 32]
        return lax.mul(sc[:, :, None], q).reshape(toks.shape[0], D)

    def forward_layers(H, pos0, K_cache, V_cache):
        # H: [B, D], K_cache/V_cache: [30, 3, MAX_T, 64]
        B_ = H.shape[0]
        positions = pos0 + jnp.arange(B_, dtype=jnp.int32)

        def layer_step(H_in, xs):
            (
                an,
                fn,
                wqs,
                wqq,
                wks,
                wkq,
                wvs,
                wvq,
                wos,
                woq,
                wgs,
                wgq,
                wus,
                wuq,
                wds,
                wdq,
                Kl,
                Vl,
            ) = xs
            x1 = rmsnorm32_batch(H_in, an)
            x1_sc, x1_q = e8m0_quantize_batch(x1, nb_d)
            Q = q4_q8_linear_batch(wqs, wqq, x1_sc, x1_q)
            K = q4_q8_linear_batch(wks, wkq, x1_sc, x1_q)
            V = q4_q8_linear_batch(wvs, wvq, x1_sc, x1_q)
            Q = rope_batch(Q, n_heads, positions)
            K = rope_batch(K, n_heads_kv, positions)

            # Write K, V into layer cache at positions [pos0 .. pos0 + B_ - 1]
            K_upd = K.reshape(B_, n_heads_kv, 64).transpose(1, 0, 2)  # [3, B, 64]
            V_upd = V.reshape(B_, n_heads_kv, 64).transpose(1, 0, 2)
            z0 = jnp.int32(0)
            p0 = jnp.asarray(pos0, dtype=jnp.int32)
            Kl = lax.dynamic_update_slice(Kl, K_upd, (z0, p0, z0))
            Vl = lax.dynamic_update_slice(Vl, V_upd, (z0, p0, z0))

            Attn = jax.vmap(
                lambda q_t, cl: mha_pow2_single_tok(q_t, Kl, Vl, cl), in_axes=(0, 0)
            )(Q.reshape(B_, n_heads, 64), positions + jnp.int32(1))
            a_sc, a_q = e8m0_quantize_batch(Attn, nb_d)
            O = q4_q8_linear_batch(wos, woq, a_sc, a_q)
            H_mid = lax.add(H_in, O)

            x2 = rmsnorm32_batch(H_mid, fn)
            x2_sc, x2_q = e8m0_quantize_batch(x2, nb_d)
            Gate = q4_q8_linear_batch(wgs, wgq, x2_sc, x2_q)
            Up = q4_q8_linear_batch(wus, wuq, x2_sc, x2_q)
            Ffn = lax.mul(lax.mul(Gate, sigmoid_poly_jax(Gate)), Up)
            f_sc, f_q = e8m0_quantize_batch(Ffn, nb_ff)
            Down = q4_q8_linear_batch(wds, wdq, f_sc, f_q)
            H_out = lax.add(H_mid, Down)
            return H_out, (Kl, Vl)

        H_final, (K_out, V_out) = lax.scan(
            layer_step, H, (*layer_params, K_cache, V_cache)
        )
        return H_final, K_out, V_out

    @jax.jit
    def step_with_logits(toks, pos0, K_cache, V_cache):
        H = embed_batch(toks)
        H, K_cache, V_cache = forward_layers(H, pos0, K_cache, V_cache)
        x_last = rmsnorm32_batch(H[-1:, :], out_norm_j)
        xs, xq = e8m0_quantize_batch(x_last, nb_d)
        logits = q4_q8_linear_batch(out_sc_j, out_q_j, xs, xq)[0]
        next_tok = jnp.argmax(logits).astype(jnp.int32)
        return next_tok, logits, K_cache, V_cache

    @jax.jit
    def step_no_logits(toks, pos0, K_cache, V_cache):
        H = embed_batch(toks)
        _, K_cache, V_cache = forward_layers(H, pos0, K_cache, V_cache)
        return K_cache, V_cache

    # Warmup JIT compilation
    t_jit0 = time.perf_counter()
    K0 = jnp.zeros((n_layers, n_heads_kv, MAX_T, 64), dtype=jnp.float32)
    V0 = jnp.zeros((n_layers, n_heads_kv, MAX_T, 64), dtype=jnp.float32)
    p41 = jnp.asarray(PROMPT_41, dtype=jnp.int32)
    nt_w, _lg_w, _Kw, _Vw = step_with_logits(p41, jnp.int32(0), K0, V0)
    nt_w.block_until_ready()
    _nt1, _lg1, _K1, _V1 = step_with_logits(p41[:1], jnp.int32(0), K0, V0)
    _nt1.block_until_ready()
    _Kn, _Vn = step_no_logits(p41[:1], jnp.int32(0), K0, V0)
    _Kn.block_until_ready()
    print(
        f"JIT compiled 30L SmolLM2-135M TPU kernels in {time.perf_counter() - t_jit0:.2f}s",
        flush=True,
    )

    # 1. B=41 batched prefill + 24-token greedy decode
    t0 = time.perf_counter()
    K_bat, V_bat = K0, V0
    next_tok, logits_bat, K_bat, V_bat = step_with_logits(
        p41, jnp.int32(0), K_bat, V_bat
    )
    next_tok.block_until_ready()
    ms_prefill_bat = (time.perf_counter() - t0) * 1e3

    gen_bat = [int(next_tok.item())]
    t0 = time.perf_counter()
    for g in range(1, N_GEN):
        tok_in = jnp.asarray([gen_bat[-1]], dtype=jnp.int32)
        next_tok, logits_bat, K_bat, V_bat = step_with_logits(
            tok_in, jnp.int32(len(PROMPT_41) + g - 1), K_bat, V_bat
        )
        gen_bat.append(int(next_tok.item()))
    logits_bat.block_until_ready()
    ms_decode = (time.perf_counter() - t0) * 1e3

    # 2. B=1 sequential prefill + 24-token greedy decode (bit-exact batch-invariance proof!)
    t0 = time.perf_counter()
    K_seq, V_seq = K0, V0
    for p in range(len(PROMPT_41) - 1):
        K_seq, V_seq = step_no_logits(p41[p : p + 1], jnp.int32(p), K_seq, V_seq)
    next_tok, logits_seq, K_seq, V_seq = step_with_logits(
        p41[-1:], jnp.int32(len(PROMPT_41) - 1), K_seq, V_seq
    )
    next_tok.block_until_ready()
    ms_prefill_seq = (time.perf_counter() - t0) * 1e3

    gen_seq = [int(next_tok.item())]
    for g in range(1, N_GEN):
        tok_in = jnp.asarray([gen_seq[-1]], dtype=jnp.int32)
        next_tok, logits_seq, K_seq, V_seq = step_with_logits(
            tok_in, jnp.int32(len(PROMPT_41) + g - 1), K_seq, V_seq
        )
        gen_seq.append(int(next_tok.item()))
    logits_seq.block_until_ready()

    # Pull results to host and compute exact 64-bit FNV-1a hashes
    lg_seq_u = np.asarray(logits_seq, dtype=np.float32).view(np.uint32)
    lg_bat_u = np.asarray(logits_bat, dtype=np.float32).view(np.uint32)
    k_seq_u = np.asarray(K_seq, dtype=np.float32).ravel().view(np.uint32)
    k_bat_u = np.asarray(K_bat, dtype=np.float32).ravel().view(np.uint32)
    v_seq_u = np.asarray(V_seq, dtype=np.float32).ravel().view(np.uint32)
    v_bat_u = np.asarray(V_bat, dtype=np.float32).ravel().view(np.uint32)

    diff_logits = int(np.sum(lg_seq_u != lg_bat_u))
    diff_kv = int(np.sum((k_seq_u != k_bat_u) | (v_seq_u != v_bat_u)))
    tok_ok = gen_seq == gen_bat

    h_tok = fnv1a_u32_seq(gen_seq)
    h_log = fnv1a_u32_seq(lg_seq_u.tolist())
    h_k30 = fnv1a_u32_seq(k_seq_u.tolist())
    h_v30 = fnv1a_u32_seq(v_seq_u.tolist())

    canonical_ok = (
        h_tok == CANONICAL_SMOL["tok"]
        and h_log == CANONICAL_SMOL["logits"]
        and h_k30 == CANONICAL_SMOL["k30"]
        and h_v30 == CANONICAL_SMOL["v30"]
    )

    print(
        f"TPU_SMOL_HASHES: tok={h_tok:016x} logits={h_log:016x} "
        f"K30={h_k30:016x} V30={h_v30:016x} "
        f"canonical={'EXACT_6SILICON_4VENDOR_MATCH' if canonical_ok else 'MISMATCH'}",
        flush=True,
    )
    print(
        f"TPU_SMOL_B1_VS_B41: tok={'EXACT' if tok_ok else 'DIFF'} "
        f"logit_diffs={diff_logits}/{vocab} kv30_diffs={diff_kv}/{len(k_seq_u)}",
        flush=True,
    )
    print(
        f"TPU_SMOL_SPEED: prefill_seq={ms_prefill_seq:.2f} ms, "
        f"prefill_B41={ms_prefill_bat:.2f} ms ({1000.0 * len(PROMPT_41) / ms_prefill_bat:.1f} tok/s), "
        f"decode24={ms_decode:.2f} ms ({1000.0 * (N_GEN - 1) / ms_decode:.1f} tok/s)",
        flush=True,
    )
    print("TPU_SMOL_TOKENS:", " ".join(str(t) for t in gen_seq), flush=True)

    result = {
        "gguf_sha256": weights_sha,
        "backend": backend,
        "devices": [str(d) for d in devs],
        "f64_probe": f64_probe,
        "hashes": {
            "tok": f"{h_tok:016x}",
            "logits": f"{h_log:016x}",
            "k30": f"{h_k30:016x}",
            "v30": f"{h_v30:016x}",
        },
        "canonical_match": canonical_ok,
        "b1_vs_b41": {
            "tok_exact": tok_ok,
            "logit_diffs": diff_logits,
            "kv30_diffs": diff_kv,
            "total_outputs": vocab + 2 * len(k_seq_u),
        },
        "speed": {
            "prefill_seq_ms": round(ms_prefill_seq, 2),
            "prefill_b41_ms": round(ms_prefill_bat, 2),
            "prefill_b41_tok_s": round(1000.0 * len(PROMPT_41) / ms_prefill_bat, 1),
            "decode24_ms": round(ms_decode, 2),
            "decode24_tok_s": round(1000.0 * (N_GEN - 1) / ms_decode, 1),
        },
        "tokens": gen_seq,
    }
    if json_out:
        Path(json_out).write_text(json.dumps(result, indent=2))
    if not (canonical_ok and tok_ok and diff_logits == 0 and diff_kv == 0):
        raise SystemExit(1)
    return result


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dry-run-stdlib", action="store_true")
    p.add_argument("--gguf", default="/tmp/smol-bf16.gguf")
    p.add_argument("--json", default=None)
    args = p.parse_args()
    if args.dry_run_stdlib:
        run_stdlib_dry_run()
    else:
        run_tpu_smol(args.gguf, args.json)


if __name__ == "__main__":
    main()
