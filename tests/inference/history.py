"""Expose two blind spots in private copies of the original drivers at 75a79f76."""

import hashlib
import sys
from pathlib import Path

PAGE = "6930c127513b20aadf8d38e6bd38754c75fc8fed0e74a77daffb434914ba841d"
CUDA = "32c962283eb58f1e89b8aaa886d0289d2657e9ac800e3e13afb0510e840e75b9"


def original(path: Path, digest: str) -> str:
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != digest:
        raise ValueError(f"wrong original file {path}")
    return source.decode()


def main(root: Path) -> None:
    page = root / "tests/kernels/llm_paged_attn.c"
    source = original(page, PAGE)
    # Observe every decision before running a control which computes every score.
    point = "        size_t total_logit_diffs = 0;"
    trace = """        for (int rr = 0; rr < R; ++rr) {
            printf("request=%d", rr);
            for (int j = 0; j < GEN_LEN; ++j)
                printf(" %u/%u", gen_ref[rr][j], gen_pg[rr][j]);
            putchar('\\n');
        }
"""
    source = source.replace(point, trace + point)
    page.with_name("observed.c").write_text(source)
    source = source.replace("(g + 1u == GEN_LEN) ?", "1 ?")
    page.with_name("rescored.c").write_text(source)

    cuda = root / "kernels/cuda/asif_smol_cuda.cu"
    source = original(cuda, CUDA)
    point = "    gen_seq[0] = host_argmax(logits_seq, H.vocab);"
    fault = """    if (host_argmax(logits_seq, H.vocab) == 0) return 2;
    uint32_t before = host_f2u(logits_seq[0]);
    logits_seq[0] = host_u2f(before ^ 1u);
    printf("corrupt score[0,0] %08x -> %08x\\n", before, host_f2u(logits_seq[0]));
"""
    cuda.with_name("corrupt.cu").write_text(source.replace(point, fault + point, 1))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
