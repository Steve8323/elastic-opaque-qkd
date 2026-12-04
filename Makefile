UNAME_S := $(shell uname -s)
ifeq ($(UNAME_S),Darwin)
  SHLIB := c_engine/libelastic_qkd.dylib
  SHFLAGS := -dynamiclib
else
  SHLIB := c_engine/libelastic_qkd.so
  SHFLAGS := -shared
endif

CC ?= clang
CFLAGS := -O3 -mcpu=native -Wall -Wextra -std=c11

.PHONY: all verify c-engine bench test checks paper arxiv clean

all: verify c-engine test

verify:
	cd lean && lake build && lake env leanchecker VerifiedQKD && lake exe qkd_verify && lake exe qkd_engine

c-engine:
	$(CC) $(CFLAGS) $(SHFLAGS) -fPIC c_engine/elastic_qkd.c -o $(SHLIB)
	$(CC) $(CFLAGS) c_engine/elastic_qkd.c c_engine/bench_qkd.c -lm -o c_engine/bench_qkd

bench: c-engine
	./c_engine/bench_qkd

test: c-engine
	PYTHONPATH=python python3 -m pytest -v tests/test_qkd.py

checks: c-engine
	./scripts/run_all_checks.sh

paper:
	python3 scripts/generate_paper_figures.py
	cd paper && tectonic --keep-intermediates elastic_opaque_qkd.tex
	$(MAKE) arxiv

arxiv:
	cd paper && tar -czf arxiv_submission.tar.gz elastic_opaque_qkd.tex elastic_opaque_qkd.bbl references.bib figures/*.pdf

clean:
	rm -f c_engine/bench_qkd c_engine/*.dylib c_engine/*.so c_engine/*.o
	rm -f paper/*.aux paper/*.out paper/*.log paper/*.blg paper/arxiv_submission.tar.gz
