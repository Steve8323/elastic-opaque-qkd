export PATH := $(HOME)/.elan/bin:$(PATH)
UNAME_S := $(shell uname -s)
ifeq ($(UNAME_S),Darwin)
  SHLIB := c_engine/libelastic_qkd.dylib
  SHLIB_V3 := c_engine/libverified_qkd_v3.dylib
  SHFLAGS := -dynamiclib
else
  SHLIB := c_engine/libelastic_qkd.so
  SHLIB_V3 := c_engine/libverified_qkd_v3.so
  SHFLAGS := -shared
endif

CC ?= clang
CFLAGS := -O3 -mcpu=native -Wall -Wextra -std=c11

.PHONY: all verify codegen c-engine c-engine-v3 arm64-audit bench bench-v3 bench-baselines bench-mesh test checks paper arxiv clean

all: verify c-engine c-engine-v3 arm64-audit test

verify:
	cd lean && lake build && lake env leanchecker VerifiedQKD && lake exe qkd_verify && lake exe qkd_engine

codegen:
	cd lean && lake build qkd_codegen && lake exe qkd_codegen > ../c_engine/verified_generated_m127.h

c-engine:
	$(CC) $(CFLAGS) $(SHFLAGS) -fPIC c_engine/elastic_qkd.c -o $(SHLIB)
	$(CC) $(CFLAGS) c_engine/elastic_qkd.c c_engine/bench_qkd.c -lm -o c_engine/bench_qkd

c-engine-v3:
	$(CC) $(CFLAGS) -Werror $(SHFLAGS) -fPIC c_engine/verified_qkd_v3.c -o $(SHLIB_V3)
	$(CC) $(CFLAGS) -Werror c_engine/verified_qkd_v3.c c_engine/bench_v3.c -lm -o c_engine/bench_v3

arm64-audit: c-engine-v3
ifeq ($(UNAME_S),Darwin)
	otool -tv $(SHLIB_V3) | (cd lean && lake exe qkd_arm64_audit)
else
	@echo "arm64-audit uses macOS otool -tv (skipping on $(UNAME_S))"
endif

OPENSSL_PREFIX ?= /opt/homebrew/opt/openssl@3
bench-baselines:
	$(CC) $(CFLAGS) -Werror -I$(OPENSSL_PREFIX)/include -L$(OPENSSL_PREFIX)/lib c_engine/verified_qkd_v3.c c_engine/elastic_qkd.c c_engine/bench_baselines.c -lcrypto -lm -o c_engine/bench_baselines
	./c_engine/bench_baselines

bench: c-engine
	./c_engine/bench_qkd

bench-v3: c-engine-v3
	./c_engine/bench_v3

bench-mesh: c-engine-v3
	PYTHONPATH=python python3 scripts/bench_mesh_hil.py

test: c-engine c-engine-v3
	PYTHONPATH=python python3 -m pytest -v tests/

checks: c-engine c-engine-v3
	./scripts/run_all_checks.sh

paper:
	python3 scripts/generate_paper_figures.py
	cd paper && tectonic --keep-intermediates elastic_opaque_qkd.tex
	$(MAKE) arxiv

arxiv:
	cd paper && tar -czf arxiv_submission.tar.gz elastic_opaque_qkd.tex elastic_opaque_qkd.bbl references.bib figures/fig_architecture.pdf figures/fig_fiber_survival.pdf figures/fig_burst_reservoir.pdf figures/fig_mesh_hil_v3.pdf figures/fig_v4_eval.pdf

clean:
	rm -f c_engine/bench_qkd c_engine/bench_v3 c_engine/bench_baselines c_engine/*.dylib c_engine/*.so c_engine/*.o
	rm -f paper/*.aux paper/*.out paper/*.log paper/*.blg paper/arxiv_submission.tar.gz
