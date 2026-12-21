"""Capture all steps of the inherited driver, with optional barrier experiments."""

import argparse
from hashlib import sha256
from pathlib import Path

masks = {"baseline": 0, "linear": 2, "rotate": 4, "both": 6, "post": 14, "all": 15}
parser = argparse.ArgumentParser()
parser.add_argument("--mode", choices=list(masks), default="baseline")
mask = masks[parser.parse_args().mode]
path = Path("build/inherited-smol.py")
if (
    sha256(path.read_bytes()).hexdigest()
    != "6ace5913080fbcc4f69041cb435fbf78700815fd69e95c2bb2661f714486cae4"
):
    raise ValueError("expected asif_smol_tpu.py at 75a79f76")
source = path.read_text()
for mode in ("seq", "bat"):
    start = f"    gen_{mode} = [int(next_tok.item())]"
    end = f"        gen_{mode}.append(int(next_tok.item()))"
    source = source.replace(start, start + f"\n    scores_{mode} = [logits_{mode}]")
    source = source.replace(end, end + f"\n        scores_{mode}.append(logits_{mode})")
    point = "    h_tok = fnv1a_u32_seq(gen_seq)"
    source = source.replace(
        point,
        f"""    with open("build/inherited-{mode}.words","wb") as stream:
        stream.write(np.asarray(gen_{mode}, dtype="<u4").tobytes())
        stream.write(np.asarray(scores_{mode}, dtype="<f4").tobytes())
        stream.write(k_{mode}_u.tobytes())
        stream.write(v_{mode}_u.tobytes())
"""
        + point,
    )
if mask:
    edges = [
        source.index(f"    def {name}(")
        for name in ("u2f", "q4_q8_linear_batch", "rope_batch", "mha_pow2_single_tok")
    ]
    regions = list(zip(edges, [*edges[1:], len(source)], strict=True))
    source = (
        source[: edges[0]]
        + """    def sep(a, b):
        return lax.optimization_barrier(lax.mul(a, b))

"""
        + "".join(
            source[i:j].replace("lax.mul(", "sep(") if mask & (1 << n) else source[i:j]
            for n, (i, j) in enumerate(regions)
        )
    )
for mode in ("seq", "bat"):
    # Never compare stale files if this run fails to reach the dump.
    Path(f"build/inherited-{mode}.words").unlink(missing_ok=True)
Path("build/instrumented-smol.py").write_text(source)
