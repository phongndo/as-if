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
	uv run --locked ruff check
	uv run --locked ruff format --check
	uv run --locked ty check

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
	python3 -BO tools/replay_shards.py --real
	python3 -BO tests/oracle/checked32_controls.py
	python3 -BO tests/oracle/shift_questions.py
	python3 -BO tests/cross/vector_policy.py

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
	python3 -BO tests/mutations.py --self-test
	python3 -BO benchmarks/unit.py

EVIDENCE_CHECKS := evidence-core evidence-quotient evidence-vision evidence-bf16 evidence-inference evidence-math evidence-records
.PHONY: evidence $(EVIDENCE_CHECKS)
evidence: $(EVIDENCE_CHECKS)

evidence-core:
	python3 -BO benchmarks/portfolio.py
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
	python3 -BO benchmarks/line_codes.py
	python3 -BO benchmarks/line_recovery.py
	python3 -BO benchmarks/ndimage_refusal.py
	python3 -BO benchmarks/study_tables.py filters

evidence-bf16:
	python3 -B benchmarks/bfone_evidence.py
	python3 -BO benchmarks/study_tables.py bf16

evidence-inference:
	python3 -BO tests/inference/head_query_records.py
	python3 -BO tests/inference/softmax_records.py
	python3 -BO benchmarks/nv_q8_evidence.py
	python3 -BO benchmarks/mean_evidence.py
	python3 -BO benchmarks/ordered_evidence.py
	python3 -BO benchmarks/columns_evidence.py
	python3 -BO benchmarks/projection.py
	python3 -B benchmarks/greedy_evidence.py --verify docs/greedy-data.md
	python3 -B benchmarks/team_evidence.py --verify docs/team-data.md

evidence-math:
	python3 -BO tests/oracle/ports_record.py
	python3 -BO tests/oracle/apple_direct.py
	python3 -BO tests/oracle/scalar_record.py
	python3 -BO tests/oracle/shift_record.py
	python3 -BO tests/oracle/shift_tests.py
	python3 -BO tests/oracle/shift_costs.py
	python3 -BO tests/oracle/shift_layers.py
	python3 -BO tests/oracle/shift_vector_plan.py
	python3 -BO tests/observations/guard_mean.py
	python3 -BO tests/observations/accessible.py
	python3 -BO tests/observations/positive.py
	python3 -BO tests/oracle/cuda_words.py
	python3 -BO tests/oracle/packet_record.py
	python3 -BO tests/oracle/second_record.py
	python3 -BO tests/oracle/norm_record.py
	python3 -BO tests/oracle/reduction_record.py
	python3 -BO tests/oracle/vector_record.py
	python3 -BO tests/oracle/vector_fault.py
	python3 -BO tests/observations/nan_message.py
	python3 -BO tests/observations/nan_packet.py
	python3 -BO tests/observations/apple_record.py
	python3 -BO tests/oracle/math64_record.py
	python3 -BO tests/oracle/rsqrt_record.py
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
	python3 -BO benchmarks/boolean_distances_screens.py
	python3 -B benchmarks/readout_evidence.py
	python3 -B benchmarks/retime.py
	python3 -B benchmarks/retained.py --stream benchmarks/evidence/retained.xz
	python3 -B tools/replay_radv.py --record-only
	python3 -BO tests/cross/leaf_record.py
	python3 -B tests/llvm/refine.py --read tests/llvm/evidence/refine.jsonl tests/llvm/evidence/refine-shapes.jsonl tests/llvm/evidence/refine-bitwuzla.jsonl
	python3 -B tests/llvm/refine_passes.py --read tests/llvm/evidence/refine-passes.jsonl tests/llvm/evidence/refine-passes-bitwuzla.jsonl
	python3 -BO tests/llvm/frozen_record.py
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
include benchmarks/row_study.mk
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
include tests/observations/targets.mk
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
