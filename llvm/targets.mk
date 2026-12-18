PLUGIN := build/AsIf.so
PLUGIN_FLAGS := -fPIC -shared -O2 -Wall -Wextra -Wno-unused-parameter -Werror
OPT_AS_IF := opt -load-pass-plugin=$(PLUGIN) -passes=as-if -verify-each

$(PLUGIN): llvm/AsIf.cpp llvm/targets.mk | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: plugin root-ir root-proof
plugin: $(PLUGIN)

root-ir: $(PLUGIN)
	$(OPT_AS_IF) -S tests/llvm/root.ll -o build/root.after.ll
	FileCheck tests/llvm/root.ll --input-file=build/root.after.ll

root-proof: $(PLUGIN) proof
	python3 -B tests/llvm/roots.py

check: root-ir root-proof
