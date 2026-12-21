
.PHONY: expf-ledger expf-panel
check portable-kernels: expf-ledger
expf-ledger:
	python3 -BO $(EXP_TEST)/ledger.py

ifeq ($(ARCH),x86_64)
check: expf-panel
endif
build/expf-panel: $(EXP_TEST)/panel.c build/expf-v3-clang.o build/expf-v4-clang.o $(EXP_TEST)/gates.mk Makefile | build
	clang $(FLAGS) -march=x86-64 $(filter %.c %.o,$^) -lm -o $@
expf-panel: build/expf-panel build/expf-oracle
	python3 -BO $(EXP_TEST)/panel.py $<
	python3 -BO $(EXP_TEST)/mutate.py
