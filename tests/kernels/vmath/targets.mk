# Vector tanh, softplus, cbrt, erf and gelu, correctly rounded. See docs/vmath.md.
VMATH := tests/kernels/vmath
VMATH_FLAGS := -std=c11 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror
VMATH_HEADERS := $(foreach i,avx2 avx512,kernels/x86_64/vmath_$(i).h kernels/x86_64/vmath_$(i).inc)
VMATH_avx2 := x86-64-v3
VMATH_avx512 := x86-64-v4

build/vmath:
	mkdir -p $@

build/vmath/hard: $(VMATH)/hard.c $(VMATH)/functions.h build/oracle-candidate.o $(VMATH)/targets.mk | build/vmath
	clang $(VMATH_FLAGS) $< build/oracle-candidate.o -lm -o $@

build/vmath/lists: $(VMATH)/lists.py build/vmath/hard
	python3 -B $<
	touch $@

build/vmath/check-%: $(VMATH)/check.c $(VMATH)/kernels.h $(VMATH)/functions.h $(VMATH_HEADERS) tests/sweep_threads.h build/oracle-candidate.o $(VMATH)/targets.mk | build/vmath
	clang $(VMATH_FLAGS) -march=$(VMATH_$*) -pthread $< build/oracle-candidate.o -lm -o $@

ifeq ($(ARCH),x86_64)
VMATH_ISAS := avx2 $(shell grep -qw avx512dq /proc/cpuinfo && echo avx512)
.PHONY: vmath vmath-all vmath-record vmath-generate vmath-lane-controls
check: vmath vmath-lane-controls

vmath-lane-controls:
	python3 -BO $(VMATH)/lane_controls.py

# The hard words, special words and regressions, then every 1021st word. Then
# planted defects, each of which the list must catch.
vmath: build/vmath/lists build/vmath/check-avx2 build/vmath/check-avx512
	set -e; for i in $(VMATH_ISAS); do \
	  ./build/vmath/check-$$i list build/vmath; ./build/vmath/check-$$i sample 1021 2; done
	$(if $(filter avx512,$(VMATH_ISAS)),,@echo "AVX-512 kernels built but NOT RUN: this CPU has none")
	python3 -B $(VMATH)/defects.py $(VMATH_ISAS)

# All 2^32 words of every kernel. To rebuild in isolation and record a new run:
#   python3 -BO tests/kernels/vmath/record.py --sweep "$(nproc)"
vmath-all: build/vmath/check-avx2 build/vmath/check-avx512
	./build/vmath/check-avx2 all $$(nproc)
	./build/vmath/check-avx512 all $$(nproc)

# Fit the tables again. numpy and mpmath come from the pinned nixpkgs.
VMATH_PYTHON := nix shell --impure --expr 'with (builtins.getFlake (toString ./.)).inputs.nixpkgs.legacyPackages.$${builtins.currentSystem}; python3.withPackages (p: [ p.numpy p.mpmath ])' --command python3
vmath-generate: build/vmath/lists
	$(VMATH_PYTHON) -B $(VMATH)/generate.py $(if $(WRITE),--write)
endif

check portable-kernels: vmath-record
vmath-record:
	python3 -B $(VMATH)/record.py
