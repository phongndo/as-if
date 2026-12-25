"""Time lleaves and treelite against LightGBM without and with the patch.

The table of docs/lightgbm-predict.md comes from an earlier program, with two more models and on LightGBM main.

usage: PYTHONPATH=build/lightgbm/compilers taskset -c 11 build/lightgbm/venv/bin/python benchmarks/lightgbm/compilers.py OUT.json
Run it after `build.sh lleaves`, on a quiet host. One thread, raw scores, the medians of 5 rounds with the tools in turn.
This is a screen without the protocol of the paired blocks: lleaves is no arm of the plan.
"""

import ctypes
import json
import sys
import time
from pathlib import Path
from statistics import median

import lightgbm
import lleaves
import numpy as np
import treelite
from lightgbm import basic

BUILD = Path("build/lightgbm")
ROWS = 20000
# model, blocks that lleaves compiles: its default, and one for all trees, which keeps the order of the sums
MODELS = (
    ("covtype-100x31", ("default", "one")),
    ("california-300x31", ("default", "one")),
)
ROUNDS = 5


def rows(model):
    """Rows that no model has seen. California has 5,000 and repeats them."""
    data = np.load(BUILD / f"models/rows-{model.rpartition('-')[0]}.npy")
    return np.resize(data, (ROWS, data.shape[1])).astype(np.float64)


def timed(call, x):
    start = time.perf_counter()
    y = np.asarray(call(x))
    return time.perf_counter() - start, y.reshape(-1)


def pays_from(compiled, slow, fast):
    """Rows after which compiling has cost less time than it saved, or None if it never does."""
    return round(compiled / (slow - fast) * ROWS) if slow > fast else None


def main():
    out = Path(sys.argv[1])
    found = {}
    for model, forms in MODELS:
        x, file = rows(model), str(BUILD / f"models/{model}.txt")
        tools, compiled = {}, {}
        for arm in ("again", "pass"):
            basic._LIB = library = ctypes.CDLL(str(BUILD / f"lib-{arm}.so"))
            library.LGBM_GetLastError.restype = ctypes.c_char_p
            booster = lightgbm.Booster(model_file=file)

            def predict(x, booster=booster, library=library):
                basic._LIB = library
                return booster.predict(x, raw_score=True, num_threads=1)

            tools[arm] = predict
        for form in forms:
            compiler = lleaves.Model(model_file=file)
            start = time.perf_counter()
            compiler.compile(
                raw_score=True, **({"fblocksize": 10**6} if form == "one" else {})
            )
            compiled[f"lleaves {form}"] = time.perf_counter() - start
            tools[f"lleaves {form}"] = lambda x, m=compiler: m.predict(x, n_jobs=1)
        forest = treelite.frontend.load_lightgbm_model(file)
        tools["treelite"] = lambda x, m=forest: treelite.gtil.predict(
            m, x, nthread=1, pred_margin=True
        )
        samples, words = {name: [] for name in tools}, {}
        for i in range(ROUNDS + 1):
            for name, call in tools.items():
                spent, y = timed(call, x)
                words[name] = y
                if i:  # the first round warms up
                    samples[name].append(spent)
        want = words["again"].view(np.int64)
        middle = {name: median(some) for name, some in samples.items()}
        found[model] = {
            name: {
                "seconds": samples[name],
                "other_words": int((words[name].view(np.int64) != want).sum()),
                **(
                    {
                        "compile_seconds": compiled[name],
                        "pays_from_against_again": pays_from(
                            compiled[name], middle["again"], middle[name]
                        ),
                        "pays_from_against_pass": pays_from(
                            compiled[name], middle["pass"], middle[name]
                        ),
                    }
                    if name in compiled
                    else {}
                ),
            }
            for name in tools
        }
    out.write_text(json.dumps({"rows": ROWS, "models": found}, indent=1) + "\n")


if __name__ == "__main__":
    main()
