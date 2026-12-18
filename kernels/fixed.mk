ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
# The default check audits the soundness proof, compares mapped bytes
# and tests the decoder against hardware. `fixed-replay` also regenerates
# the per-symbol Lean certificates and rechecks them in a fresh kernel.
build/fixed.S build/fixed.inc &: kernels/x86_64/fixed.py | build
	python3 -B $<

build/fixed.o: build/fixed.S kernels/fixed.mk
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

FIXED_HEADERS := tests/kernels/fixed_text.h tests/kernels/live.h kernels/x86_64/fixed.h build/fixed.inc
FIXED_DEPS := tests/kernels/fixed.c tests/kernels/dot_reference.h $(FIXED_HEADERS) build/fixed.o kernels/fixed.mk
FIXED_TEST := build/test-fixed build/test-fixed-ubsan
$(FIXED_TEST): $(FIXED_DEPS)
	clang $(FLAGS) -Ibuild $(if $(filter %-ubsan,$@),-O2 -fsanitize=undefined -fsanitize-trap=all) \
		$< build/fixed.o -o $@

build/fixed-isa: tests/isa/fixed.c tests/isa/tile.S $(FIXED_HEADERS) build/fixed.o kernels/fixed.mk
	clang $(FLAGS) -Ibuild -DFIXED_ISA $< tests/isa/tile.S build/fixed.o -o $@

.PHONY: fixed fixed-isa fixed-replay fixed-ubsan
check: fixed fixed-isa
fixed: build/test-fixed
	./$<

fixed-ubsan: build/test-fixed-ubsan
	./$<

fixed-isa: proof build/test-fixed build/fixed-isa
	python3 -B tools/check_fixed.py --mapped-only build/test-fixed build/fixed-isa
	./build/fixed-isa | lake env lean -DwarningAsError=true --run tests/isa/Tile.lean fixed

fixed-replay: proof $(FIXED_TEST) build/fixed-isa
	python3 -B tools/check_fixed.py $(FIXED_TEST) build/fixed-isa
endif
