# Fixed-pitch row-order kernels with exclusive ownership of whole tile rows.
TEAM_HEADERS := experiments/matrix/team.h experiments/matrix/range.h experiments/matrix/product.h \
	kernels/x86_64/fixed.h build/fixed.inc benchmarks/team.mk

build/team.o: experiments/matrix/team.c $(TEAM_HEADERS) | build
	$(ROW_CC) -Ibuild -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/team-isa: tests/isa/team.c build/team.o $(TEAM_HEADERS)
	$(ROW_CC) -Ibuild $< build/team.o -o $@

.PHONY: team-isa
team-isa: proof build/team-isa
	./build/team-isa | lake env lean -DwarningAsError=true --run tests/isa/Team.lean

TEAM_TEST := tests/kernels/team.c tests/kernels/dot_reference.h tests/kernels/ggml_text.h \
	$(TEAM_HEADERS) $(FIXED_HEADERS) build/fixed.o $(LLAMA_LIB)
TEAM_FLAGS := $(ROW_CC) -Ibuild -pthread $(LLAMA_INC)
TEAM_SAN := -O2 -fsanitize=address $(UNDEFINED) -fno-sanitize-recover=all
build/test-team: $(TEAM_TEST) build/team.o
	$(TEAM_FLAGS) $< build/team.o build/fixed.o $(LLAMA_LINK) -ldl -o $@

build/test-team-sanitize: $(TEAM_TEST) experiments/matrix/team.c
	$(TEAM_FLAGS) $(TEAM_SAN) $< experiments/matrix/team.c build/fixed.o $(LLAMA_LINK) -ldl -o $@

.PHONY: team-native team-sanitize
team-native: build/test-team
	./$<
	python3 -B tools/check_fixed.py --mapped-only $<

team-sanitize: build/test-team-sanitize
	./$<
	python3 -B tools/check_fixed.py --mapped-only $<

POOL_DEPS := $(GREEDY_COMMON) $(TEAM_HEADERS) $(FIXED_HEADERS) benchmarks/pool.c \
	benchmarks/pool.h benchmarks/matrix.h benchmarks/team_teacher.h build/fixed.o
POOL_FLAGS := $(ROW_CC) $(MATRIX_FLAGS) -DAS_IF_TEAM -pthread
POOL_BINS := build/team build/team-alt
$(POOL_BINS): $(POOL_DEPS) build/team.o
	$(POOL_FLAGS) \
		$(if $(filter %-alt,$@),build/fixed.o build/team.o benchmarks/pool.c \
			$(GREEDY)/verify.c benchmarks/greedy.c,$(GREEDY_DRIVER) benchmarks/pool.c build/team.o build/fixed.o) \
		$(GREEDY_LINK) -o $@

build/team-sanitize: $(POOL_DEPS) experiments/matrix/team.c
	$(POOL_FLAGS) $(TEAM_SAN) $(GREEDY_DRIVER) benchmarks/pool.c experiments/matrix/team.c \
		build/fixed.o $(GREEDY_LINK) -o $@

DISPATCH_BINS := build/dispatch build/dispatch-alt
$(DISPATCH_BINS): $(POOL_DEPS) build/team.o
	$(POOL_FLAGS) -DAS_IF_DISPATCH \
		$(if $(filter %-alt,$@),build/fixed.o build/team.o benchmarks/pool.c \
			$(GREEDY)/verify.c benchmarks/greedy.c,$(GREEDY_DRIVER) benchmarks/pool.c build/team.o build/fixed.o) \
		$(GREEDY_LINK) -o $@

build/dispatch-sanitize: $(POOL_DEPS) experiments/matrix/team.c
	$(POOL_FLAGS) -DAS_IF_DISPATCH $(TEAM_SAN) $(GREEDY_DRIVER) benchmarks/pool.c experiments/matrix/team.c \
		build/fixed.o $(GREEDY_LINK) -o $@

.PHONY: bench-dispatch
bench-dispatch: $(DISPATCH_BINS) build/dispatch-sanitize $(TEAM_REFS)
	python3 -B tools/check_fixed.py --mapped-only $(DISPATCH_BINS) build/dispatch-sanitize
	python3 -B tools/check_library.py $(LLAMA_BIN)/libggml-cpu.so $(DISPATCH_BINS) build/dispatch-sanitize
	python3 -B benchmarks/dispatch.py --cpu $(TEAM_CPU) --check

.PHONY: team-text
TEAM_IMAGES := $(POOL_BINS) build/team-sanitize build/test-team build/test-team-sanitize
team-text: proof $(TEAM_IMAGES)
	python3 -B tools/check_fixed.py --mapped-only $(TEAM_IMAGES)
	python3 -B tools/check_library.py $(LLAMA_BIN)/libggml-cpu.so $(TEAM_IMAGES)

TEAM_CPU ?= 15
TEAM_REFS := build/greedy-plain build/retained-plain build/smol-all build/smol-stock
.PHONY: team-check team-asan
team-check: team-text $(TEAM_REFS)
	python3 -B benchmarks/team_check.py --cpu $(TEAM_CPU)

team-asan: build/team-sanitize $(TEAM_REFS)
	python3 -B benchmarks/team_check.py --cpu $(TEAM_CPU) --sanitize

.PHONY: bench-team
bench-team: $(POOL_BINS) $(TEAM_REFS)
	python3 -B benchmarks/team_time.py --cpu $(TEAM_CPU) --check

.PHONY: readout-isa readout-check readout-team readout-sanitize readout-bindings readout-certs
readout-isa: fixed-replay library-text
	LEAN_PATH=build LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -R tests/isa \
		-o build/CheckReadout.olean tests/isa/CheckReadout.lean
	LEAN_PATH=build LEAN_NUM_THREADS=1 lake env "$$(lean --print-prefix)/bin/leanchecker" \
		--fresh --verbose CheckReadout

readout-bindings: $(LLAMA_LIB)
	python3 -BO tools/check_readout_bindings.py
	python3 -BO tools/check_readout_controls.py --lean

readout-certs: proof
	python3 -B tools/certify_readout.py

build/readout-plain: benchmarks/readout.c benchmarks/inference_wait.h tests/kernels/live.h tests/kernels/ggml_text.h $(LLAMA_LIB)
	$(ROW_CC) -Ibenchmarks -Itests/kernels $(LLAMA_INC) $< $(SMOL_LIBS) -o $@

build/readout build/readout-sanitize: benchmarks/readout.c benchmarks/inference_wait.h tests/kernels/live.h tests/kernels/ggml_text.h $(LLAMA_LIB)
	$(ROW_CC) -Ibenchmarks -Itests/kernels $(MATRIX_FLAGS) -DINSPECT $(if $(filter %-sanitize,$@),$(TEAM_SAN)) \
		$< $(SMOL_LIBS) -o $@

readout-check: build/readout build/readout-plain $(POOL_BINS)
	python3 -B benchmarks/readout.py --cpu $(TEAM_CPU) --live --team

readout-sanitize: build/readout build/readout-plain build/readout-sanitize build/team-sanitize
	python3 -B benchmarks/readout.py --cpu $(TEAM_CPU) --live --sanitize

readout-team: $(POOL_BINS) build/team-sanitize
	python3 -B benchmarks/readout.py --cpu $(TEAM_CPU) --team --sanitize
