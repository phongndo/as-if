LINREC_PASS := build/LinRec.so
$(LINREC_PASS): llvm/LinRec.cpp llvm/HardwareFP.h llvm/targets.mk llvm/lin_rec.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: lin-rec lin-rec-extended
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: lin-rec
endif
lin-rec: $(LINREC_PASS)
	python3 -BO tests/kernels/lin_rec.py x86-64
lin-rec-extended: lin-rec
	python3 -BO tests/kernels/lin_rec.py x86-64-v3 --first 10 --seeds 10
	python3 -BO tests/kernels/lin_rec.py znver5 --first 20 --seeds 10
