# Pass run on Machine IR after VEX compression. The portable check
# builds x86-64 ELF via Clang on Linux x86-64 and never enters the code.
PIN_PASS := build/PinMerge.so
PIN_FLAGS := -O3 -relocation-model=pic -verify-machineinstrs
PIN_DEPS := llvm/pin.mk Makefile
$(PIN_PASS): llvm/PinMerge.cpp llvm/targets.mk $(PIN_DEPS) | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs codegen) -o $@

build/pin-base.mir: benchmarks/nv_q8_direct.c $(NVQ_DEPS) $(PIN_DEPS) kernels/x86_64/nv_q8_direct.h kernels/nv_q8.h kernels/nvfp4.h | build
	clang $(NVQ_FLAGS) -DROW -S $< -mllvm -stop-after=x86-compress-evex -o $@
build/pin-row.mir: build/pin-base.mir $(PIN_DEPS)
	llc $(PIN_FLAGS) -run-pass=none $< -o $@
build/pin-merge.mir: build/pin-base.mir $(PIN_PASS) $(PIN_DEPS)
	llc $(PIN_FLAGS) -load $(PIN_PASS) -as-if-pin-unobserved-status -run-pass=as-if-pin-merge $< -o $@
build/pin-%.o: build/pin-%.mir $(PIN_DEPS)
	llc $(PIN_FLAGS) -start-after=x86-compress-evex -filetype=obj $< -o $@

.PHONY: pin-mir
pin-mir: build/nvqd-row.o build/pin-row.o build/pin-merge.o $(PIN_PASS)
	python3 -BO tests/llvm/pin.py
	python3 -BO tests/llvm/pin_corrupt.py
	python3 -BO tests/llvm/pin_row_status.py

ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: pin-mir
.PHONY: pin-status
check: pin-status
build/pin-flags: tests/llvm/pin_flags.c tests/llvm/pin_flags.S $(PIN_DEPS) | build
	clang $(FLAGS) tests/llvm/pin_flags.c tests/llvm/pin_flags.S -o $@
pin-status: $(PIN_PASS) build/pin-flags
	python3 -BO tests/llvm/pin_status.py
	./build/pin-flags
.PHONY: pin-decoded
check portable-proof: pin-decoded
pin-decoded: proof build/pin-flags build/nvqd-row.o build/pin-row.o build/pin-merge.o
	python3 -BO tests/llvm/pin_bytes.py
endif
