SHELL := bash
.SHELLFLAGS := -eu -o pipefail -c
.DEFAULT_GOAL := check
.DELETE_ON_ERROR:

EX := experiments/quantize257
FLAGS := -std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fno-lto
# The pinned compiler wrappers enable signed wrapping. Restore ordinary C
# semantics in the UBSan builds so the signed overflow check can fire.
UNDEFINED := -fsanitize=undefined -fno-wrapv
export LEAN_NUM_THREADS ?= 4
# all, rest or I/N, see tools/replay_shards.py
REPLAY_SHARD ?= all

.PHONY: check doctor lint proof replay replay-fresh ir asm smoke exhaustive bench-test agents colab-setup clean

check: doctor proof ir smoke bench-test

doctor:
	@for tool in lean lake elan jj clang clang++ llvm-config opt llc llvm-objdump llvm-objcopy spirv-as spirv-val spirv-dis FileCheck cmake ninja python3 uv; do command -v "$$tool" >/dev/null || { echo "Missing $$tool. Enter the Nix shell." >&2; exit 1; }; done
	@lean --version | grep -F "version $$(sed 's/.*:v//' lean-toolchain),"
	@lake --version
	@jj --version
	@clang --version | grep -F "clang version $$(llvm-config --version)"
	@opt --version | grep -F "LLVM version $$(llvm-config --version)"
	@test -f "$$(llvm-config --cmakedir)/LLVMConfig.cmake"
	@pkg-config --modversion mpfr
	@python3 --version
	@uv --version

lint:
	uv run ruff check
	uv run ruff format --check
	uv run ty check

proof:
	python3 -B tools/lean_build.py
	lake env lean -DwarningAsError=true tests/Audit.lean

# What the sources of the proofs may not say. This needs no build.
.PHONY: proof-sources
proof-sources:
	python3 -BO tests/check_audit.py --sources

.PHONY: proof-coverage
proof-coverage: proof | build
	lake env python3 -BO tests/check_audit.py

replay: $(if $(findstring /,$(REPLAY_SHARD)),,proof)
	python3 -BO tools/replay_shards.py --shard $(REPLAY_SHARD)

replay-fresh: proof
	LEAN_NUM_THREADS=1 lake env "$$(lean --print-prefix)/bin/leanchecker" --fresh --verbose AsIf

# The part that needs Mathlib: distances to real functions. The first run downloads the
# compiled modules that it imports. The checker replays our modules on top of Mathlib's.
.PHONY: proof-real
proof-real: proof
	cd real && lake exe cache get $$(sed -En "s/^(public )?import (Mathlib[^ ]*).*/\2/p" \
		AsIfReal/*.lean AsIfReal/Math64/*.lean | sort -u)
	cd real && python3 -B ../tools/lean_build.py
	cd real && lake env lean -DwarningAsError=true Audit.lean
	cd real && lake env python3 -BO ../tests/check_audit.py AsIfReal Audit.lean
	cd real && lake env "$$(lean --print-prefix)/bin/leanchecker" AsIfReal.Nearest AsIfReal.NeighbourCache AsIfReal.Exp2 \
		AsIfReal.ExpCore AsIfReal.Exp AsIfReal.Exp10 AsIfReal.Rsqrt \
		AsIfReal.Pi AsIfReal.Sinpi AsIfReal.Cospi AsIfReal.Tanpi \
		AsIfReal.LogTools AsIfReal.Log2 AsIfReal.Logf AsIfReal.Log10 \
		AsIfReal.Expm1 \
		AsIfReal.Elu \
		AsIfReal.Sinh \
		AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Sqrt1pm1 AsIfReal.Rsqrt1p AsIfReal.Lorentz AsIfReal.Rcbrt \
		AsIfReal.Cosh \
		AsIfReal.Asin AsIfReal.Sech AsIfReal.Cauchy AsIfReal.Atan AsIfReal.Atanpi \
		AsIfReal.Acos AsIfReal.Acospi AsIfReal.Asinpi AsIfReal.LogNormPdf \
		AsIfReal.Laplace AsIfReal.AtOver AsIfReal.Coshm1 AsIfReal.SinhOver \
		AsIfReal.ErfTools AsIfReal.Erff AsIfReal.SigmoidDeriv AsIfReal.TanhDeriv AsIfReal.Sigmoid1 AsIfReal.CauchyCdf \
		AsIfReal.Silu AsIfReal.Tanhf AsIfReal.Asinh \
		AsIfReal.TanhOver AsIfReal.Atanh AsIfReal.Acosh AsIfReal.LogCauchy AsIfReal.Gumbel \
		AsIfReal.BesselI AsIfReal.BesselITools AsIfReal.BesselICells AsIfReal.BesselIFar AsIfReal.BesselINear AsIfReal.I0 AsIfReal.I1 AsIfReal.LambertWFun AsIfReal.LambertWDomain AsIfReal.LambertWTools AsIfReal.LambertWOps AsIfReal.LambertWPass AsIfReal.LambertWHalley AsIfReal.LambertWChain AsIfReal.LambertWGuess AsIfReal.LambertWStart AsIfReal.LambertWGrid AsIfReal.LambertWLibrary AsIfReal.LambertWLast AsIfReal.LambertW AsIfReal.Exp2m1Real AsIfReal.Exp2m1Value AsIfReal.Exp2m1Line AsIfReal.Exp2m1Cases AsIfReal.Exp2m1 AsIfReal.Erfcf \
		AsIfReal.SoftplusTools AsIfReal.Softplus AsIfReal.Mish AsIfReal.GeluTanh AsIfReal.Exprel AsIfReal.Invcloglog AsIfReal.Logsigmoid \
		AsIfReal.BesselIFine AsIfReal.BesselIScaled AsIfReal.BesselIScaledNear AsIfReal.BesselISmall AsIfReal.BesselITight AsIfReal.BesselITiny AsIfReal.BesselIWide AsIfReal.I0e AsIfReal.I1e AsIfReal.Normcdf AsIfReal.Logcosh AsIfReal.InvsoftplusWalk AsIfReal.Invsoftplus AsIfReal.Exp10m1Real AsIfReal.Exp10m1Value AsIfReal.Exp10m1Line AsIfReal.Exp10m1Cases AsIfReal.Exp10m1 \
		AsIfReal.Gelu1 AsIfReal.LogitWalk AsIfReal.LogitLog AsIfReal.Logit AsIfReal.Log1mexp AsIfReal.CloglogLog AsIfReal.Cloglog \
		AsIfReal.BesselK AsIfReal.BesselKBelow AsIfReal.BesselKCells AsIfReal.BesselKDeep AsIfReal.BesselKFar AsIfReal.BesselKFirst AsIfReal.BesselKLow AsIfReal.BesselKNear AsIfReal.BesselKRise AsIfReal.BesselKStar AsIfReal.BesselKSums AsIfReal.BesselKTable AsIfReal.BesselKTail AsIfReal.BesselKTrail AsIfReal.BesselKValue AsIfReal.BesselKWide AsIfReal.E1Tools AsIfReal.E1Log AsIfReal.TrigPi AsIfReal.Stirling AsIfReal.StirlingPairs AsIfReal.K0 AsIfReal.K0e AsIfReal.K1 AsIfReal.K1e AsIfReal.ExpNegSq \
		AsIfReal.E1 AsIfReal.E1Big AsIfReal.E1Cells AsIfReal.E1e AsIfReal.E1eHard AsIfReal.E1eLast AsIfReal.E1eLow AsIfReal.E1eStart AsIfReal.E1eTail AsIfReal.E1eTop AsIfReal.E1Frac AsIfReal.E1Fun AsIfReal.E1Gt AsIfReal.E1High AsIfReal.E1Inverse AsIfReal.E1Last AsIfReal.E1Le AsIfReal.E1Loop AsIfReal.E1Series AsIfReal.E1Start AsIfReal.E1Walk AsIfReal.E1Zone AsIfReal.Erfcx AsIfReal.ErfcxNear \
		AsIfReal.StirlingModel AsIfReal.ErfInvTools AsIfReal.ErfInvStep AsIfReal.ErfcInvWalk AsIfReal.ErfcInvGuess AsIfReal.ErfcInvStart AsIfReal.ErfcInvCenter AsIfReal.ErfcInvTail AsIfReal.ErfcInv AsIfReal.ErfInvLinear AsIfReal.ErfInv AsIfReal.NormcdfInvTools AsIfReal.NormcdfInvTail AsIfReal.NormcdfInv AsIfReal.SeluConst AsIfReal.SeluLine AsIfReal.SeluValue AsIfReal.SeluCheck AsIfReal.Selu \
		AsIfReal.NormPdf AsIfReal.Dawsn AsIfReal.LogerfcNear AsIfReal.Logerfc AsIfReal.Log1pNear AsIfReal.Log1pLow AsIfReal.Log1pWalk AsIfReal.Log1pFar AsIfReal.Log1p AsIfReal.Log2p1Tiny AsIfReal.Log2p1Series AsIfReal.Log2p1Small AsIfReal.Log2p1Target AsIfReal.Log2p1Walk AsIfReal.Log2p1Main AsIfReal.Log2p1 \
		AsIfReal.BesselJ AsIfReal.BesselJAmp AsIfReal.BesselJBlock AsIfReal.BesselJBlocks AsIfReal.BesselJChunk AsIfReal.BesselJCode AsIfReal.BesselJDeep AsIfReal.BesselJInv AsIfReal.BesselJLink AsIfReal.BesselJNear AsIfReal.BesselJNearCode AsIfReal.BesselJOsc AsIfReal.BesselJPack AsIfReal.BesselJRound AsIfReal.BesselJRows AsIfReal.BesselJSame AsIfReal.BesselJScan AsIfReal.BesselJSweep AsIfReal.BesselJTaylor AsIfReal.BesselJTop AsIfReal.BesselJTurn AsIfReal.BesselJWave AsIfReal.BesselY AsIfReal.BesselYCells AsIfReal.BesselYConst AsIfReal.BesselYFar AsIfReal.BesselYLow AsIfReal.BesselYPrime AsIfReal.BesselYSum AsIfReal.BesselYTiny AsIfReal.BesselYTop AsIfReal.GammaPoly AsIfReal.GammaRef AsIfReal.LgammaLog AsIfReal.Log10p1 AsIfReal.Log10p1Far AsIfReal.Log10p1Near AsIfReal.Log10p1Tiny AsIfReal.Log1pDiv AsIfReal.Log1pDivBig AsIfReal.Log1pDivCases AsIfReal.Log1pDivFar AsIfReal.Log1pDivLow AsIfReal.Log1pDivMakes AsIfReal.Log1pDivMid AsIfReal.Logndtr AsIfReal.LogndtrNear AsIfReal.StirlingRound AsIfReal.TgammaPairs AsIfReal.TgammaPoly AsIfReal.Y1 AsIfReal.Y1High \
		AsIfReal.J1 AsIfReal.Tanf AsIfReal.TanfArc AsIfReal.TanfBox AsIfReal.TanfBoxes AsIfReal.TanfCode AsIfReal.TanfExact AsIfReal.TanfGrow AsIfReal.TanfLast AsIfReal.TanfMain AsIfReal.TanfPoly AsIfReal.TanfRound AsIfReal.TanfTan AsIfReal.TanfTans AsIfReal.TanfTile AsIfReal.TanfVec AsIfReal.TrigReduce AsIfReal.TrigReduceCore AsIfReal.TrigReduceFar AsIfReal.TrigReduceMid AsIfReal.Y0 AsIfReal.Y0High \
		AsIfReal.Digamma AsIfReal.DigammaAsym AsIfReal.DigammaBinades AsIfReal.DigammaCell AsIfReal.DigammaEnds AsIfReal.DigammaExact AsIfReal.DigammaLarge AsIfReal.DigammaLog AsIfReal.DigammaLow AsIfReal.DigammaModel AsIfReal.DigammaNeg AsIfReal.DigammaOn AsIfReal.DigammaPairs AsIfReal.DigammaParts AsIfReal.DigammaPlane AsIfReal.DigammaPoint AsIfReal.DigammaPos AsIfReal.DigammaRange AsIfReal.DigammaRoot AsIfReal.DigammaScale AsIfReal.DigammaSeries AsIfReal.DigammaSlim AsIfReal.DigammaStrips1 AsIfReal.DigammaStrips2 AsIfReal.DigammaStrips3 AsIfReal.DigammaStrips4 AsIfReal.DigammaTile AsIfReal.DigammaTiny AsIfReal.DigammaTurn AsIfReal.DigammaTurns1 AsIfReal.DigammaTurns2 AsIfReal.DigammaTurns3 AsIfReal.DigammaTurns4 AsIfReal.DigammaWord AsIfReal.J0 AsIfReal.J0Tiny AsIfReal.LgammaLanes AsIfReal.Trigamma AsIfReal.TrigammaAll AsIfReal.TrigammaModel AsIfReal.TrigammaNeg AsIfReal.TrigammaOn AsIfReal.TrigammaPairs AsIfReal.TrigammaPlane AsIfReal.TrigammaPoint AsIfReal.TrigammaPos AsIfReal.TrigammaRange AsIfReal.TrigammaRight AsIfReal.TrigammaSlices AsIfReal.TrigammaSmall AsIfReal.TrigammaSpecial AsIfReal.TrigammaTail AsIfReal.TrigammaTailParts AsIfReal.TrigammaTiles AsIfReal.TrigammaWord \
		AsIfReal.Sinf AsIfReal.SinfArc AsIfReal.SinfBinade AsIfReal.SinfBox AsIfReal.SinfLast AsIfReal.SinfSmall AsIfReal.SinfSweep AsIfReal.SinfTurns AsIfReal.SinfWave AsIfReal.Tgamma AsIfReal.TgammaBump AsIfReal.TgammaCell AsIfReal.TgammaCodes AsIfReal.TgammaDeep AsIfReal.TgammaDrive AsIfReal.TgammaEnds AsIfReal.TgammaFactor AsIfReal.TgammaLeft AsIfReal.TgammaLoop AsIfReal.TgammaModel AsIfReal.TgammaPlus AsIfReal.TgammaPoint AsIfReal.TgammaPoles AsIfReal.TgammaPos AsIfReal.TgammaRight AsIfReal.TgammaRings AsIfReal.TgammaSine AsIfReal.TgammaSmall AsIfReal.TgammaTiny AsIfReal.TgammaValue AsIfReal.TgammaWords AsIfReal.TrigBin AsIfReal.TrigCis AsIfReal.TrigCore AsIfReal.TrigFar AsIfReal.TrigLane AsIfReal.TrigLevel AsIfReal.TrigRound AsIfReal.TrigSep AsIfReal.TrigSmall AsIfReal.TrigSweep \
		AsIfReal.Lgamma AsIfReal.LgammaAll AsIfReal.LgammaCost AsIfReal.LgammaEnd AsIfReal.LgammaFar AsIfReal.LgammaHighs AsIfReal.LgammaLaneA AsIfReal.LgammaLaneAll AsIfReal.LgammaLaneB AsIfReal.LgammaLaneC AsIfReal.LgammaLaneD AsIfReal.LgammaLaneE AsIfReal.LgammaLaneF AsIfReal.LgammaLarge AsIfReal.LgammaLeft AsIfReal.LgammaLow AsIfReal.LgammaLowB AsIfReal.LgammaModel AsIfReal.LgammaNeg AsIfReal.LgammaPoint AsIfReal.LgammaPos AsIfReal.LgammaRange AsIfReal.LgammaSeries AsIfReal.LgammaSlope AsIfReal.LgammaStrips AsIfReal.LgammaSweep AsIfReal.LgammaTable AsIfReal.LgammaTiny AsIfReal.LgammaTop AsIfReal.LgammaTwo AsIfReal.LgammaWord AsIfReal.LgammaZone \
		AsIfReal.TrigSinc AsIfReal.TrigSincBlocks AsIfReal.TrigSincDeep AsIfReal.TrigSincLanes AsIfReal.TrigSincMain AsIfReal.TrigSincMask AsIfReal.TrigSincNear AsIfReal.TrigSincReduce AsIfReal.TrigSincRun AsIfReal.TrigSincScan AsIfReal.TrigSincSmallErr AsIfReal.TrigSincSmallMain AsIfReal.TrigSincSmallWalk AsIfReal.TrigSincTurn
	cd real && lake env "$$(lean --print-prefix)/bin/leanchecker" \
		$$(ls AsIfReal/Math64/*.lean AsIfReal/Machine/*.lean AsIfReal/PTX*.lean AsIfReal/TPU*.lean | sed 's|/|.|g; s|\.lean$$||')

build:
	mkdir -p $@

build/check-channel: $(EX)/channel.c $(EX)/check.c Makefile | build
	clang $(FLAGS) $(EX)/channel.c $(EX)/check.c -lm -o $@

smoke: build/check-channel
	./$<

exhaustive: build/check-channel
	./$< --exhaustive

build/channel.ll: $(EX)/channel.c Makefile | build
	clang $(FLAGS) -S -emit-llvm $< -o $@

ir: build/channel.ll
	opt -passes=verify -disable-output $<
	FileCheck llvm/channel.check --input-file=$<
	@echo "Verified fixture: $<"

asm: build/channel.ll
	llc -O3 $< -o build/channel.s
	@echo "Inspect build/channel.s"

.PHONY: claim-review
claim-review:
	python3 -BO tools/claims.py

bench-test: | build
	python3 -BO benchmarks/unit.py

EVIDENCE_CHECKS := evidence-core evidence-quotient evidence-vision evidence-bf16 evidence-inference evidence-math evidence-records
.PHONY: evidence $(EVIDENCE_CHECKS)
evidence: $(EVIDENCE_CHECKS)

evidence-core:
	python3 -B benchmarks/evidence.py
	python3 -B benchmarks/passes.py --retained original
	python3 -B benchmarks/passes.py --retained hypot_cbrt

evidence-quotient:
	python3 -B benchmarks/quotient_evidence.py
	python3 -B tests/colab/folds.py show --detail
	python3 -B benchmarks/folds_arm.py show benchmarks/evidence/folds-m4.json.gz

evidence-vision:
	python3 -B benchmarks/nms_evidence.py
	python3 -B benchmarks/tiles_evidence.py

evidence-bf16:
	python3 -B benchmarks/bfone_evidence.py

evidence-inference:
	python3 -BO benchmarks/nv_q8_evidence.py
	python3 -BO benchmarks/mean_evidence.py
	python3 -BO benchmarks/ordered_evidence.py
	python3 -BO benchmarks/columns_evidence.py
	python3 -BO benchmarks/projection.py
	python3 -B benchmarks/greedy_evidence.py --verify docs/greedy-data.md
	python3 -B benchmarks/team_evidence.py --verify docs/team-data.md

evidence-math:
	python3 -BO benchmarks/exp_evidence.py
	python3 -BO benchmarks/cubic.py --current
	python3 -BO benchmarks/direct.py --current
	python3 -BO benchmarks/direct_x86_evidence.py
	python3 -BO benchmarks/force_cuda.py --current
	python3 -BO benchmarks/staged_evidence.py
	python3 -BO benchmarks/shifted_evidence.py
	python3 -B benchmarks/hypot_evidence.py
	python3 -B benchmarks/cbrt_evidence.py
	python3 -B benchmarks/explog_evidence.py

evidence-records:
	python3 -BO benchmarks/archives.py
	python3 -B benchmarks/readout_evidence.py
	python3 -B benchmarks/retime.py
	python3 -B benchmarks/retained.py --stream benchmarks/evidence/retained.xz
	python3 -B tools/replay_radv.py --record-only
	python3 -B tests/llvm/refine.py --read tests/llvm/evidence/refine.jsonl tests/llvm/evidence/refine-shapes.jsonl tests/llvm/evidence/refine-bitwuzla.jsonl
	python3 -B tests/llvm/refine_passes.py --read tests/llvm/evidence/refine-passes.jsonl tests/llvm/evidence/refine-passes-bitwuzla.jsonl
	python3 -B tests/llvm/exact_refine.py --read tests/llvm/evidence/exact-refine.jsonl
	python3 -B tests/llvm/lin_rec_refine.py --read tests/llvm/evidence/lin-rec-refine.jsonl
	python3 -B tests/llvm/row_nest_refine.py --read tests/llvm/evidence/row-nest-refine.jsonl
	python3 -B benchmarks/exact_reduce_evidence.py
	python3 -B benchmarks/frem_evidence.py
	python3 -B benchmarks/array_tile_evidence.py
	python3 -B benchmarks/vmath_evidence.py
	python3 -B benchmarks/lin_rec_evidence.py
	python3 -B benchmarks/row_nest_evidence.py
	python3 -B benchmarks/gguf_quant_evidence.py
	python3 -B benchmarks/ndimage_zoom_evidence.py
	python3 -B benchmarks/morphology_bits_evidence.py
	python3 -B benchmarks/gguf_quant_evidence.py --iq
	python3 -B benchmarks/torch_rng_evidence.py
	python3 -B benchmarks/rank_lines_evidence.py
	python3 -B benchmarks/llama_batch_gaps_evidence.py
	python3 -B benchmarks/ndimage_lines_evidence.py
	python3 -B benchmarks/llama_batch_rejected.py
	python3 -B benchmarks/llama_batch_evidence.py
	python3 -B benchmarks/sklearn_ranking_evidence.py
	python3 -B benchmarks/pandas_windows_evidence.py
	python3 -B benchmarks/pandas_dates_evidence.py
	python3 -B benchmarks/lightgbm_screens.py
	python3 -B benchmarks/pandas_strftime_evidence.py
	python3 -B benchmarks/r_dist_evidence.py
	python3 -B benchmarks/pandas_corr_evidence.py
	python3 -B benchmarks/accumulate_evidence.py
	python3 -B benchmarks/audit_losses_evidence.py
	python3 -B benchmarks/exact_moments_evidence.py
	python3 -B benchmarks/xla_sorts_evidence.py --verify docs/xla-sorts.md
	python3 -B benchmarks/cudf_sorts_evidence.py --verify docs/cudf-sorts.md

agents:
	python3 tools/worker.py check

colab-setup:
	uv sync
	uv run colab --help >/dev/null

clean:
	rm -rf build .lake/build

include kernels/targets.mk
include kernels/fixed.mk
include tests/kernels/ordered_sq.mk
include tests/kernels/square_mean.mk
include tests/kernels/ordered_sum.mk
include tests/kernels/expf/targets.mk
include tests/kernels/expf/gates.mk
include llvm/targets.mk
include experiments/root/targets.mk
include experiments/root/inverse.mk
include experiments/odd/targets.mk
include experiments/divide/targets.mk
include benchmarks/llama.mk
include benchmarks/team.mk
include benchmarks/ffmpeg.mk
include benchmarks/nms.mk
include benchmarks/hypot.mk
include benchmarks/cbrt.mk
include benchmarks/explog.mk
include tests/oracle/targets.mk
include tests/kernels/vmath/targets.mk
include tests/training/targets.mk
include tests/cross/targets.mk
include benchmarks/staged.mk
include benchmarks/direct_x86.mk
include benchmarks/nv_q8.mk
include benchmarks/nv_q8_direct.mk
include benchmarks/mean.mk
include llvm/pin.mk
include llvm/byte_lookup.mk
include llvm/ordered.mk
include llvm/ordered_sum.mk
include llvm/exact_reduce.mk
include llvm/lin_rec.mk
include llvm/frem.mk
include llvm/row_nest.mk
include benchmarks/ordered.mk
include benchmarks/exact_reduce.mk
include benchmarks/lin_rec.mk
include benchmarks/frem.mk
include benchmarks/accumulate.mk
include benchmarks/argsort.mk
include benchmarks/exact_moments.mk
include benchmarks/row_nest.mk
include benchmarks/vmath.mk
include benchmarks/pin_merge.mk
include benchmarks/nv_q8_scale.mk
include benchmarks/nv_byte.mk
include benchmarks/shifted.mk
include tests/cross/scale.mk
include tests/inference/targets.mk
include benchmarks/columns.mk
include tools/ci.mk

# Require both compilers to diagnose the control and stop its execution.
UNDEFINED_TESTS := $(addprefix build/,test-product-ubsan greedy-sanitize test-greedy-sanitize retained-sanitize test-team-sanitize \
	team-sanitize dispatch-sanitize readout-sanitize bfone-census-ubsan bfone-precision-ubsan bfone-v3-two-ub.o bfone-zen-two-ub.o bfone-v3-packed-ub.o \
	bfone-zen-packed-ub.o test-bfone-ubsan test-fixed-ubsan nv-sanitize nvq8-sanitize nvq8-direct-sanitize sq-sanitize signed-sanitize \
	mean-sanitize scale-sanitize)
$(UNDEFINED_TESTS): build/undefined-seen
build/undefined-seen: tests/kernels/overflow.c Makefile | build
	set -e; for cc in clang gcc; do \
		$$cc $(FLAGS) $(UNDEFINED) -fno-sanitize-recover=all $< -o build/overflow; \
		if ./build/overflow 2> build/overflow.txt || ! grep 'signed integer overflow' build/overflow.txt; then \
			echo "$$cc does not stop at a signed overflow" >&2; exit 1; \
		fi; \
	done
	touch $@
