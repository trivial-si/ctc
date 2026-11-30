PYTHON ?= python3
WORKERS ?= 4
N ?= 10
SOLVER ?= cli
KEEP ?= 0
OUT ?= out

.PHONY: help lean check-axioms quick formulas verify verify-n16-40 drat-trim figures paper clean

help:
	@echo "Reproducibility targets for Conway's thrackle conjecture (n <= 16, m <= floor(5(n-1)/4)):"
	@echo "  make lean              Build standalone Lean 4.33.1 projects (lean/formula, lean/lratcheck)"
	@echo "  make check-axioms      Verify zero sorry and standard axioms only in Lean proofs"
	@echo "  make quick             Full ~2-3 min verification (Lean build, axioms, 488 speccheck, graphs, parity, sharpness, n=5..9 live solve+streamcheck, wrong-proofs)"
	@echo "  make formulas          Regenerate all 488 CNFs (n=5..16) and verify SHA-256 digests"
	@echo "  make verify N=10       Write CNFs with Lean and run live CaDiCaL + streamcheck for N vertices (WORKERS=$(WORKERS), SOLVER=$(SOLVER), KEEP=$(KEEP))"
	@echo "  make verify-n16-40     Independently solve + streamcheck the 40 distinct non-parity-excluded n=16 cases"
	@echo "  make drat-trim         Compile bundled tools/drat-trim.c (for archived n <= 15 DRAT/LRAT replay)"
	@echo "  make figures           Regenerate paper fig4.pdf and fig5.pdf via figs.py + rsvg-convert"
	@echo "  make paper             Compile paper/article/thrackles.pdf and paper/short/thrackles-short.pdf"
	@echo "  make clean             Remove out/ and LaTeX auxiliary files"

lean:
	cd lean/formula && lake build
	cd lean/lratcheck && lake build

check-axioms: lean
	@set -e; \
	THM=$$(cd lean/formula && lake env lean ThrackleFormula/Theorem.lean 2>&1); \
	STR=$$(cd lean/formula && lake env lean ThrackleFormula/Stream.lean 2>&1); \
	echo "$$THM"; echo "$$STR"; \
	echo "$$THM" | grep -q "'Thrackle.formula_sat' depends on axioms: \[propext, Classical.choice, Quot.sound\]"; \
	echo "$$THM" | grep -q "'Thrackle.formulaOf_noZero' depends on axioms: \[propext, Classical.choice, Quot.sound\]"; \
	echo "$$THM" | grep -q "'Thrackle.no_pattern_of_lrat' depends on axioms: \[propext, Classical.choice, Quot.sound\]"; \
	echo "$$STR" | grep -q "'Thrackle.no_pattern_of_steps' depends on axioms: \[propext, Classical.choice, Quot.sound\]"; \
	echo "OK: kernel #print axioms verified (standard axioms only, no sorry/native_decide)."

quick: check-axioms
	lean/formula/.lake/build/bin/speccheck instances
	$(PYTHON) tests/graphs_check.py --max 16
	$(PYTHON) tests/parity_check_16.py
	$(PYTHON) tests/sharpness_check_16.py
	$(PYTHON) stream_summary.py 16 data/n16/machine1/stream_16.txt data/n16/machine1/copies_16.txt data/n16/machine2/stream_16.txt
	$(PYTHON) formulas.py -j $(WORKERS) 5 6 7 8 9
	lean/formula/.lake/build/bin/formula write $(OUT)/quick 5 6 7 8 9
	SOLVER=$(SOLVER) KEEP=0 $(PYTHON) verify_stream.py $(OUT)/quick $(WORKERS) $(OUT)/quick/run 5 6 7 8 9
	SOLVER=$(SOLVER) $(PYTHON) tests/stream_wrong_proofs.py $(OUT)/quick 7 wedge_3_5_rot0 theta_2_3_3_rot0 $(OUT)/quick/wrong
	@echo "ALL QUICK CHECKS PASSED."

formulas:
	$(PYTHON) formulas.py -j $(WORKERS) 5 6 7 8 9 10 11 12 13 14 15 16

verify: lean
	lean/formula/.lake/build/bin/formula write $(OUT)/n$(N) $(N)
	SOLVER=$(SOLVER) KEEP=$(KEEP) $(PYTHON) verify_stream.py $(OUT)/n$(N) $(WORKERS) $(OUT)/n$(N)/run $(N)

verify-n16-40: lean
	lean/formula/.lake/build/bin/formula write $(OUT)/n16 16
	ONLY="$$($(PYTHON) tests/parity_check_16.py --list-n16-40)" SOLVER=$(SOLVER) KEEP=$(KEEP) $(PYTHON) verify_stream.py $(OUT)/n16 $(WORKERS) $(OUT)/n16/run40 16

drat-trim:
	cc -O2 -o tools/drat-trim tools/drat-trim.c

figures:
	cd paper/article/figures && $(PYTHON) figs.py 4 5
	cp paper/article/figures/fig4.pdf paper/article/figures/fig5.pdf paper/short/

paper:
	cd paper/article && pdflatex -interaction=nonstopmode -halt-on-error thrackles.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error thrackles.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error thrackles.tex >/dev/null && rm -f thrackles.aux thrackles.log thrackles.out
	cd paper/short && pdflatex -interaction=nonstopmode -halt-on-error thrackles-short.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error thrackles-short.tex >/dev/null && rm -f thrackles-short.aux thrackles-short.log thrackles-short.out

clean:
	rm -rf $(OUT) paper/article/*.aux paper/article/*.log paper/article/*.out paper/short/*.aux paper/short/*.log paper/short/*.out
