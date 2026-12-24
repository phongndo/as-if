# External materials and dependencies

This inventory describes research dependencies. Keep the original license and notices with any permitted redistribution. External downloads and locally generated artifacts are excluded from this source distribution.

| Material | Reference and handling |
| --- | --- |
| LLVM and Clang | Compiler and plugin APIs. Review [LLVM licensing](https://llvm.org/docs/DeveloperPolicy.html) for reused source. |
| Lean | Toolchain pinned by lean-toolchain. The Lake manifest lists no additional packages at the reference revision. |
| llama.cpp | MIT, revision 9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567. The optional benchmark build retains the upstream license. See [llama.cpp experiments](docs/llama.md). |
| llama.cpp, ik_llama.cpp and pull request 31504 | MIT, at the revisions in [build.sh](benchmarks/llama_batch/build.sh). The patches there carry lines of llama.cpp. The sources are fetched, checked by SHA-256 and not included. See [equal logits in every batch](docs/llama-batch.md). |
| Qwen3-8B and Qwen2.5-1.5B-Instruct | Apache-2.0 GGUF files, fetched and checked by SHA-256, not included. See [the plan](benchmarks/llama-batch-plan.md). |
| Qwen3-1.7B | Apache-2.0 GGUF file and importance matrix from unsloth/Qwen3-1.7B-GGUF, fetched and checked by SHA-256, not included. The [patches](benchmarks/gguf_quant) carry lines of llama.cpp (MIT) at the revision in [build.sh](benchmarks/gguf_quant/build.sh). See [the plan](benchmarks/gguf-quant-plan.md). |
| SmolLM2-135M-Instruct | Alcoft BF16 GGUF revision bd2155e8c614fea6765fb5fc014d8ca99e4c746e. Weights and local Q4 conversions are separate inputs. See [model and source links](docs/llama.md). |
| CORE-MATH | External numerical reference. Preserve applicable per-file authorship and MIT notices for any reused implementation. See [cube root](docs/cbrt.md). |
| torchvision | BSD-3-Clause, revision 4174d08e42fb04453a373a1208bb086913347adf. Generated NMS code carries the upstream license. Keep detector inputs and development artifacts local. See [NMS](docs/nms.md). |
| pandas | BSD-3-Clause, release 3.1.2. [shared_corr.pyx](benchmarks/pandas/shared_corr.pyx) derives from two functions of `pandas/_libs/algos.pyx` and carries the [notice](notices/pandas.txt). [strptime.patch](benchmarks/pandas/strptime.patch) quotes and changes `pandas/_libs/tslibs/strptime.pyx` under the same license. [grouped_windows.py](benchmarks/pandas/grouped_windows.py) derives from two methods in `pandas/core` under the same license. The release is fetched, checked by SHA-256 and not included. See [correlation](docs/pandas-corr.md). |
| LightGBM | MIT, release 4.7.0 and revision cb69ca3e41bd68336eac76bc87e9a854455db515. [blocks.patch](benchmarks/lightgbm/blocks.patch) carries lines of its source and their [notice](notices/lightgbm.txt). The sources and the data for the models are fetched, checked and not included. See [blocks of rows](docs/lightgbm-predict.md). |
| scikit-learn | BSD-3-Clause, release 1.10.0. [ranking.patch](benchmarks/sklearn_ranking/ranking.patch) changes `sklearn/metrics/_ranking.py`, whose [notice](notices/scikit-learn.txt) covers it. |
| FFmpeg and audio | Revision bd505dec27ddadfdee2ee870c7eec1660a6806ae. Preserve the source headers and applicable build-specific terms. External audio has separate attribution requirements. See [RMS](docs/rms.md). |
| R | GPL-2.0-or-later, release 4.6.2. [`dist.patch`](benchmarks/r_dist/dist.patch) is derived from R's `distance.c` and keeps that license. It is not covered by the licenses of this repository. R's sources and binaries stay in the ignored `build/`. See [distances in R](docs/r-dist.md). |
| Vendor ISA materials | Use locally obtained source manuals and XML under their own terms. Do not bundle downloaded reference material. |
| SciPy | BSD-3-Clause, release 1.18.1 and revision 6030822c45ffec15ace06601ee1f866a9ff2c025. The [patch](benchmarks/rank_lines/scipy-main.patch) holds some lines of its source and carries the [notice](notices/scipy.txt). The wheel is fetched and not included. See [windows along one axis](docs/rank-lines.md). |
| SciPy's C filters | BSD-3-Clause, release 1.18.1 and revision 371676668f0dcb2869f1bea9bad88151b4df39bc. [lines.patch](benchmarks/scipy_ndimage/lines.patch) changes files of `scipy/ndimage/src` and carries their [notice](notices/scipy.txt). The sources are fetched, checked by SHA-256 and not included. See [lines side by side](docs/ndimage-lines.md). |
| NumPy | BSD-3-Clause, revision 5515fbb2f501cd4874fec539f539813f473d349f. The patch holds a few lines of its source as context. The source and pull request 33591 are separate inputs. See [running sums](docs/accumulate.md). |
| NumPy, argsort | BSD-3-Clause, the same revision. The two patches add headers of our own and hold a few lines of NumPy as context. See [stable argsort](docs/stable-argsort.md). |
| XLA and JAX | Apache-2.0, at the revisions in [sorts on XLA's GPU backend](docs/xla-sorts.md). The [patches](benchmarks/xla_sorts) derive from their files and carry lines of them, and keep that license. The archives hold HLO that JAX printed. The sources, and those of Eigen, ml_dtypes, FarmHash and HighwayHash, are fetched by [build.sh](benchmarks/xla_sorts/build.sh) and not included. |
| cuDF | Apache-2.0, release 26.12.0. The replacement for `quantile` in [batch.py](benchmarks/cudf_sorts/batch.py) follows cuDF's function of that name. The packages are fetched by hash and not included. See [sorts in cuDF](docs/cudf-sorts.md). |

For reference, the pinned [ggml notice](notices/ggml.txt) and [torchvision notice](notices/torchvision.txt) are included with trailing whitespace normalized. These notices apply to their respective materials.
