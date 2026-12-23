# Running sums over rows in NumPy. See docs/accumulate.md.
# Needs the builds of benchmarks/numpy_accumulate/build.sh, so it is not part of check.
.PHONY: numpy-accumulate
numpy-accumulate:
	python3 -B tests/kernels/accumulate.py
	python3 -B tests/kernels/accumulate.py defects
