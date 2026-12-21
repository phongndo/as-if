# Both row functions have the same object-relative entry address. Align
# the object sections before link so the loops coincide modulo 64.
build/pin-aligned-%.o: build/pin-%.o benchmarks/pin_merge.mk
	llvm-objcopy --set-section-alignment=.text=64 --redefine-sym=row=$* $< $@
PIN_TIMED := build/nvq-timer.o build/nvq-ggml.o build/nvq-pack.o build/pin-aligned-row.o build/pin-aligned-merge.o
build/nvpm.so build/nvpm-alt.so: $(PIN_TIMED) benchmarks/pin_merge.mk
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$(PIN_TIMED)),$(PIN_TIMED)) -lm -o $@

.PHONY: pin-bench pin-native
pin-bench: build/nvpm.so build/nvpm-alt.so
pin-native: pin-mir pin-bench
	python3 -BO benchmarks/pin_merge.py --controls
	python3 -BO tests/llvm/pin_row_status.py --native
