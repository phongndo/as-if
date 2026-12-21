"""Compare tensor loading, tokenization and decoder order with a pinned HF release."""

import argparse
import hashlib
from pathlib import Path

import checkpoint
import sequence as seq
import torch  # ty: ignore[import-not-found]
import transformers  # ty: ignore[import-not-found]
from transformers.models.qwen3 import modeling_qwen3 as hf  # ty: ignore[import-not-found]


def match(label, a, b):
    if not seq.identical(a, b):
        raise ValueError(
            f"difference at {label}, own {seq.digest(a)}, HF {seq.digest(b)}"
        )


@torch.inference_mode()
def run(key, base):
    if transformers.__version__ != "4.51.3":
        raise ValueError("use Transformers 4.51.3")
    code = Path(hf.__file__).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(code)).encode() + b"\0" + code).hexdigest()
    if blob != "5fec83d47888e44a0f3e0ffb2b067ce08e4712d3":
        raise ValueError(f"unexpected Transformers implementation {blob}")
    torch.set_num_threads(1)
    print("torch", torch.__version__, "transformers", transformers.__version__, blob)
    folder, config, tensors = checkpoint.inspect(key, base)
    seq.verify_tokens(folder)
    model = hf.Qwen3ForCausalLM.from_pretrained(
        folder,
        attn_implementation="eager",
        torch_dtype=torch.bfloat16,
        local_files_only=True,
    ).eval()
    w = seq.weights(tensors, torch.bfloat16, "cpu", tied=config["tie_word_embeddings"])
    official = model.state_dict()
    if official.keys() != w.keys():
        raise ValueError("different tensor names")
    for name, tensor in official.items():
        match(name, w[name], tensor)
    print("checked all parameter words")
    ours = seq.Decoder(config, w)
    match("inverse frequencies", ours.freq, model.model.rotary_emb.inv_freq)
    source = seq.prompts()
    # A single prefill, a distractor and a cached step at nonzero position.
    observed = {}

    def hook(name):
        def remember(module, inputs, result):
            observed[name] = result[0] if isinstance(result, tuple) else result

        return remember

    handles = []
    for i, layer in enumerate(model.model.layers):
        label = f"{i:02d}."
        for name, mod in [
            ("norm", layer.input_layernorm),
            ("q_raw", layer.self_attn.q_proj),
            ("k_raw", layer.self_attn.k_proj),
            ("v", layer.self_attn.v_proj),
            ("projection", layer.self_attn.o_proj),
            ("post", layer.post_attention_layernorm),
            ("hidden", layer),
        ]:
            handles.append(mod.register_forward_hook(hook(label + name)))
    handles.append(model.model.norm.register_forward_hook(hook("final")))
    for name in ("sequence", "code"):
        tokens = torch.tensor([source[name]["ids"]])
        if name == "code":
            tokens = torch.cat((tokens, tokens.flip(1)))
        current = None
        history = None
        for step in range(2):
            observed.clear()
            expected = model(tokens, past_key_values=history, use_cache=True)
            history = expected.past_key_values
            result = ours.forward(tokens, current, all_scores=True)
            current = result.cache
            if len(observed) != ours.layers * 7 + 1 or len(history) != len(current):
                raise ValueError("missing observations")
            for stage, target in observed.items():
                x = result.trace[stage]
                match(stage, x, target[0].reshape_as(x))
            for i, (k, v) in enumerate(current):
                match(f"{i}.K", k, history[i][0])
                match(f"{i}.V", v, history[i][1])
            match("all scores", result.scores, expected.logits)
            print("match", name, step, list(tokens.shape), seq.digest(result.scores))
            tokens = expected.logits[:, -1].argmax(-1, keepdim=True)
    for handle in handles:
        handle.remove()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("key", choices=checkpoint.ARCH)
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    args = parser.parse_args()
    run(args.key, args.base)
