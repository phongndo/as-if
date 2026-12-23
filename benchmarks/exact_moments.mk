# The exact sums behind Python's statistics.mean and stdev. See docs/exact-moments.md.
# Needs the headers of the running Python. The benchmark needs benchmarks/cpython/build.sh.
.PHONY: exact-moments
check: exact-moments
exact-moments: | build
	python3 -B tests/kernels/python_statistics.py
