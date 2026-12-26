# Acquisition rebuilds these same targets in a clean directory and records
# the commands. Retain the separate C translation unit for the four kernels.
NORM_DIR := tests/oracle
NORM_FLAGS := -O3 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -fno-lto
NORM_CXX := clang++ -std=c++20 $(NORM_FLAGS)
NORM_BASE := $(NORM_DIR)/norm_rows.h $(NORM_DIR)/norm.mk
NORM_READ := $(NORM_BASE) $(NORM_DIR)/norm_table.h
NORM_CALL := $(NORM_DIR)/norm_packet.h

build/norm-cells: $(NORM_DIR)/norm_cells.cpp $(NORM_BASE) tests/sweep_threads.h | build
	$(NORM_CXX) $< $$(pkg-config --cflags --libs flint mpfr) -pthread -o $@

build/norm-view: $(NORM_DIR)/norm_view.cpp $(NORM_READ) | build
	$(NORM_CXX) $< -o $@

build/norm-packet.o: $(NORM_DIR)/norm_packet.c $(NORM_CALL) kernels/hypot_midpoint.h kernels/x86_64/hypot.h $(NORM_DIR)/norm.mk | build
	clang -std=c11 $(NORM_FLAGS) -march=x86-64-v4 -fno-math-errno -fno-builtin-hypotf -c $< -o $@

build/norm-live: $(NORM_DIR)/norm_live.cpp build/norm-packet.o $(NORM_READ) $(NORM_CALL) tests/sweep_threads.h | build
	$(NORM_CXX) -march=x86-64-v4 $< build/norm-packet.o -lm -pthread -o $@

build/norm-cross: $(NORM_DIR)/norm_cross.cpp $(NORM_BASE) tests/sweep_threads.h | build
	$(NORM_CXX) -march=x86-64-v4 -fno-math-errno $< -pthread -o $@

build/norm-mpfr: $(NORM_DIR)/norm_mpfr.cpp $(NORM_BASE) tests/sweep_threads.h | build
	$(NORM_CXX) $< $$(pkg-config --cflags --libs flint mpfr) -pthread -o $@
