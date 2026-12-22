# Kernels: three x86 levels by three builds. SQLite: see lin-rec-plan.md.
LINREC_CASES := tests/kernels/lin_rec_cases.c
LINREC_FLAGS := -std=gnu11 -O3 -fno-lto -fPIC -w
LINREC_v1 := x86-64
LINREC_v3 := x86-64-v3
LINREC_v5 := znver5
LINREC_OBJS :=

define linrec_level
build/linrec-stock-$(1).o: $(LINREC_CASES) benchmarks/lin_rec.mk | build
	clang $(LINREC_FLAGS) -march=$(LINREC_$(1)) '-DF(x)=x##_stock_$(1)' -c $$< -o $$@
build/linrec-pass-$(1).o: $(LINREC_CASES) $(LINREC_PASS) benchmarks/lin_rec.mk | build
	clang $(LINREC_FLAGS) -march=$(LINREC_$(1)) -fpass-plugin=$(LINREC_PASS) '-DF(x)=x##_pass_$(1)' -c $$< -o $$@
build/linrec-gcc-$(1).o: $(LINREC_CASES) benchmarks/lin_rec.mk | build
	gcc $(LINREC_FLAGS) -march=$(LINREC_$(1)) '-DF(x)=x##_gcc_$(1)' -c $$< -o $$@
LINREC_OBJS += build/linrec-stock-$(1).o build/linrec-pass-$(1).o build/linrec-gcc-$(1).o
endef
$(foreach t,v1 v3 v5,$(eval $(call linrec_level,$(t))))

build/linrec-hand-%.o: benchmarks/lin_rec_hand.c benchmarks/lin_rec.mk | build
	clang $(LINREC_FLAGS) -march=$(LINREC_$*) '-DHAND(x)=x##_hand_$*' -c $< -o $@
build/linrec-bench.o: benchmarks/lin_rec.c benchmarks/clock.h benchmarks/lin_rec.mk | build
	clang $(LINREC_FLAGS) -c $< -o $@
LINREC_HANDS := build/linrec-hand-v3.o build/linrec-hand-v5.o

build/bench-linrec.so: build/linrec-bench.o $(LINREC_OBJS) $(LINREC_HANDS)
	clang -shared $^ -o $@
build/bench-linrec-alt.so: $(LINREC_HANDS) $(foreach t,v5 v3 v1,$(foreach b,gcc pass stock,build/linrec-$(b)-$(t).o)) build/linrec-bench.o
	clang -shared $^ -o $@

.PHONY: bench-linrec bench-wal
bench-linrec: build/bench-linrec.so build/bench-linrec-alt.so
	python3 -B benchmarks/lin_rec.py kernels --check

# SQLITE_SOURCE holds sqlite3.c and sqlite3.h of benchmarks/sqlite_wal/SHA256SUMS.
WAL_BASE = -O2 -fPIC -fno-lto -w -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION -I$(SQLITE_SOURCE)
WAL_sse2 := v1
WAL_avx2 := v3
WAL_znver5 := v5
WAL_LIBS :=

.PHONY: wal-source
wal-source:
	cd "$(SQLITE_SOURCE)" && sha256sum --quiet -c $(CURDIR)/benchmarks/sqlite_wal/SHA256SUMS

# SQLite with the handwritten checksum. Only the call sites' name is taken.
build/wal-hand.c: benchmarks/lin_rec.mk | build wal-source
	{ echo 'void walChecksumBytes(int, unsigned char *, int, const unsigned *, unsigned *);'; \
	  sed 's/^static void walChecksumBytes($$/static void walChecksumUnused(/' "$(SQLITE_SOURCE)/sqlite3.c"; } > $@
	test "$$(grep -c '^static void walChecksumUnused($$' $@)" = 1

define wal_level
build/wal-stock-$(1).o: benchmarks/lin_rec.mk | build wal-source
	clang $$(WAL_BASE) -march=$(LINREC_$(WAL_$(1))) -c $$(SQLITE_SOURCE)/sqlite3.c -o $$@
build/wal-pass-$(1).o: $(LINREC_PASS) benchmarks/lin_rec.mk | build wal-source
	clang $$(WAL_BASE) -march=$(LINREC_$(WAL_$(1))) -fpass-plugin=$(LINREC_PASS) -c $$(SQLITE_SOURCE)/sqlite3.c -o $$@
build/wal-gcc-$(1).o: benchmarks/lin_rec.mk | build wal-source
	gcc $$(WAL_BASE) -march=$(LINREC_$(WAL_$(1))) -c $$(SQLITE_SOURCE)/sqlite3.c -o $$@
build/wal-hand-$(1).o: build/wal-hand.c build/linrec-hand-$(WAL_$(1)).o
	clang $$(WAL_BASE) -march=$(LINREC_$(WAL_$(1))) -DwalChecksumBytes=wal_checksum_hand_$(WAL_$(1)) -c $$< -o $$@.tmp.o
	clang -r $$@.tmp.o build/linrec-hand-$(WAL_$(1)).o -o $$@
	rm $$@.tmp.o
endef
$(foreach t,sse2 avx2 znver5,$(eval $(call wal_level,$(t))))

build/wal-recover.o: benchmarks/sqlite_wal/wal.c benchmarks/clock.h benchmarks/lin_rec.mk | build wal-source
	clang -O2 -fPIC -w -I$(SQLITE_SOURCE) -c $< -o $@

define wal_library
build/bench-wal-$(1).so: build/wal-recover.o build/wal-$(1).o
	clang -shared -Wl,-Bsymbolic $$^ -lm -lpthread -o $$@
build/bench-wal-$(1)-alt.so: build/wal-$(1).o build/wal-recover.o
	clang -shared -Wl,-Bsymbolic $$^ -lm -lpthread -o $$@
WAL_LIBS += build/bench-wal-$(1).so build/bench-wal-$(1)-alt.so
endef
$(foreach t,sse2 avx2 znver5,$(foreach b,stock pass gcc,$(eval $(call wal_library,$(b)-$(t)))))
$(foreach t,avx2 znver5,$(eval $(call wal_library,hand-$(t))))

bench-wal: $(WAL_LIBS)
	python3 -B benchmarks/lin_rec.py wal --check
