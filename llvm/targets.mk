PLUGIN := build/AsIf.so
PLUGIN_FLAGS := -fPIC -shared -O2 -Wall -Wextra -Wno-unused-parameter -Werror
OPT_AS_IF := opt -load-pass-plugin=$(PLUGIN) -passes=as-if -verify-each
OPT_FMA := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-fma -verify-each
OPT_CUTS := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-cuts -verify-each
OPT_ODD := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-odd -verify-each
OPT_BFONE := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-bfone -verify-each
OPT_BFPACK := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-bfpack -verify-each
OPT_DIVIDE := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-divide -verify-each
OPT_RESIDUAL := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-divide-fma -verify-each
OPT_DIVIDE_BITS := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-divide-bits -verify-each

$(PLUGIN): llvm/AsIf.cpp llvm/Chain.h llvm/Odd.h llvm/BFOne.h llvm/Divide.h llvm/targets.mk | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: plugin root-ir root-proof
plugin: $(PLUGIN)

root-ir: $(PLUGIN)
	$(OPT_AS_IF) -S tests/llvm/root.ll -o build/root.after.ll
	FileCheck tests/llvm/root.ll --input-file=build/root.after.ll
	$(OPT_FMA) -S tests/llvm/dynamic.ll -o build/dynamic.fixture.ll
	FileCheck tests/llvm/dynamic.ll --input-file=build/dynamic.fixture.ll

root-proof: $(PLUGIN) proof
	python3 -B tests/llvm/roots.py
	python3 -B tests/llvm/dynamic.py

.PHONY: chain-ir chain-proof
chain-ir: $(PLUGIN)
	$(OPT_CUTS) -S tests/llvm/chains.ll -o build/chains.fixture.ll
	FileCheck tests/llvm/chains.ll --input-file=build/chains.fixture.ll

chain-proof: $(PLUGIN) proof
	python3 -B tests/llvm/chains.py

.PHONY: chain-native
chain-native: chain-proof
	python3 -B tests/llvm/chain_native.py
	$(ROW_CC) -fno-math-errno -Ibuild tests/llvm/chain_native.c build/chain-{call,stock,cuts,soft}.o -o build/test-chains
	./build/test-chains

.PHONY: odd-proof
odd-proof: $(PLUGIN) proof
	python3 -B tests/llvm/odd.py

.PHONY: bfone-proof bfpack-proof
bfone-proof: $(PLUGIN) proof
	python3 -B tests/llvm/bfone.py

bfpack-proof: $(PLUGIN) proof
	python3 -B tests/llvm/bfpack.py

.PHONY: divide-proof divide-native
divide-proof: $(PLUGIN) proof
	python3 -B tests/llvm/divide.py

divide-native: divide-proof
	python3 -B tests/llvm/divide_native.py
	$(ROW_CC) -Ibuild tests/llvm/divide_native.c build/divide-{call,stock,opt}.o -o build/test-divide
	./build/test-divide
	$(ROW_CC) -DRESIDUAL -Ibuild tests/llvm/divide_native.c build/residual-{call,stock,opt}.o -o build/test-residual
	./build/test-residual
	$(ROW_CC) -DRESIDUAL=2 -Ibuild tests/llvm/divide_native.c build/residual-{call,stock}.o build/mixed-opt.o -o build/test-mixed
	./build/test-mixed
	$(ROW_CC) -DPROMOTE=1 -Ibuild tests/llvm/divide_native.c build/promote-{call,stock,opt}.o -o build/test-promote
	./build/test-promote
	$(ROW_CC) -DPROMOTE=2 -Ibuild tests/llvm/divide_native.c build/promote_fma-{call,stock,opt}.o -o build/test-promote-fma
	./build/test-promote-fma
	$(ROW_CC) -DPROMOTE=3 -Ibuild tests/llvm/divide_native.c build/promote_fma-{call,stock}.o build/promote_bits-opt.o -o build/test-promote-bits
	./build/test-promote-bits

.PHONY: difference-proof difference-native
difference-proof: $(PLUGIN) proof
	python3 -B tests/llvm/difference.py

difference-native: difference-proof
	python3 -B tests/llvm/difference.py --native
	$(ROW_CC) -DDIFFERENCE=1 -Ibuild tests/llvm/divide_native.c build/difference-{call,stock,opt}.o -o build/test-difference
	./build/test-difference
	$(ROW_CC) -DDIFFERENCE=2 -Ibuild tests/llvm/divide_native.c build/difference_ext-{call,stock,opt}.o -o build/test-difference-ext
	./build/test-difference-ext

check: root-ir root-proof chain-ir chain-proof odd-proof bfone-proof bfpack-proof divide-proof difference-proof
