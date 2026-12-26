# This slice builds without Mathlib, native SIMD or any private inputs.
.PHONY: observations observation-replay observation-oracles
check portable-proof: observations

observation-replay: proof-sources
	python3 -B tools/lean_build.py AsIf.Observations
	python3 -BO tools/replay_shards.py --observations

observation-oracles:
	python3 -BO tests/observations/counterexamples.py
	python3 -BO tests/observations/guards.py
	python3 -BO tests/observations/guard_mean.py
	python3 -BO tests/observations/accessible.py
	python3 -BO tests/observations/positive.py
	python3 -BO tests/observations/sharing.py
	python3 -BO tests/observations/line_visibility.py
	python3 -BO tests/observations/line_identification.py
	python3 -BO tests/observations/line_storage.py
	python3 -BO tests/observations/line_tradeoff.py
	python3 -BO tests/observations/nan_message.py
	python3 -BO tests/observations/nan_packet.py
	python3 -BO tests/llvm/bfone_message.py
	python3 -BO tests/llvm/bfone_preview.py
	python3 -BO tests/observations/thresholds.py
	python3 -BO tests/observations/softmax.py
	python3 -BO tests/observations/softmax_guard.py
	python3 -BO tests/inference/head_queries.py
	python3 -BO tests/inference/head_frontier.py
	python3 -BO tests/inference/head_survey.py
	python3 -BO tests/inference/head_resume.py
	python3 -BO tests/inference/head_star.py
	python3 -BO tests/inference/head_weighted.py
	python3 -BO tests/inference/head_weighted_support.py
	python3 -BO tests/inference/head_robust.py
	python3 -BO tests/inference/head_feedback.py
	python3 -BO tests/inference/head_menu.py
	python3 -BO tests/inference/head_support.py
	python3 -BO tests/inference/head_query_records.py
	python3 -BO tests/inference/softmax_records.py

observations: observation-replay observation-oracles
	lake env lean -DwarningAsError=true --run tests/observations/Run.lean | \
		python3 -BO tests/observations/check.py

.PHONY: softmax-check softmax-sweep apple-controls
check portable-kernels: softmax-check apple-controls

# Exercise the recorder and regenerate the expected word stream on Linux.
# The Metal and NEON measurements themselves are read by evidence-math.
build/gaps-control: tests/observations/gaps_control.c tests/observations/gaps.h \
		tests/observations/targets.mk Makefile | build
	clang $(FLAGS) $< -o $@

apple-controls: build/gaps-control
	python3 -BO tests/observations/gaps_record.py --controls $<
	python3 -BO tests/observations/apple.py --oracle

SOFTMAX_SRC := tests/observations/softmax.c tests/sweep_threads.h \
	kernels/x86_64/math_core_cr.h tests/observations/targets.mk

build/softmax-check: $(SOFTMAX_SRC) | build
	clang -std=c11 $(ORACLE_FLAGS) -pthread $< -lm -o $@

softmax-check: build/softmax-check
	./build/softmax-check
	python3 -BO tests/observations/softmax_row.py ./$<

# Separate from the portable checks. The full sweep needs FMA on the host.
check: softmax-sweep
build/softmax-sweep: $(SOFTMAX_SRC) | build
	clang -std=c11 $(ORACLE_FLAGS) -mfma -pthread $< -lm -o $@

SOFTMAX_THREADS ?= 4
softmax-sweep: build/softmax-sweep
	./build/softmax-sweep --all $(SOFTMAX_THREADS)
