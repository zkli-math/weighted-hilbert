PYTHON ?= python3
PDFLATEX ?= pdflatex
LEAN_NUM_THREADS ?= 2
export LEAN_NUM_THREADS

.PHONY: help integrity quick verify secondary digits mixture reproduce pdf note phases lean-deps core lean replay

help:
	@echo 'make integrity  Check the release manifest before editing'
	@echo 'make quick      Run the short examples and crossing tests'
	@echo 'make verify     Run all calculations in the paper (needs python-flint)'
	@echo 'make secondary  Use the second Python implementation'
	@echo 'make digits     Compute and certify one hundred decimal places'
	@echo 'make mixture    Check the limiting share and quadratic cost'
	@echo 'make reproduce  Regenerate proposed Lean inputs and compare (needs python-flint)'
	@echo 'make pdf        Run pdfLaTeX three times'
	@echo 'make note       Check and build the four-page companion note'
	@echo 'make phases     Check the signs and build the note on complex coefficients'
	@echo 'make lean-deps  Get the Mathlib dependency cache'
	@echo 'make core       Build and audit without the two large computations'
	@echo 'make lean       Build and audit the full formalization'
	@echo 'make replay     Recheck kernel proofs after the full build'

integrity:
	$(PYTHON) -B checks/integrity.py

quick:
	$(PYTHON) -B anc/verify.py --quick

verify:
	$(PYTHON) -B anc/verify.py

secondary:
	$(PYTHON) -B secondary/verify.py
	$(PYTHON) -BES anc/algebra.py
	$(PYTHON) -BES lean/tools/make_cells.py --check
	$(PYTHON) -BES secondary/degree.py

digits:
	$(PYTHON) -B checks/digits.py 100

mixture:
	$(PYTHON) -BES checks/mixture.py
	$(PYTHON) -BES checks/curvature.py

reproduce:
	$(PYTHON) -B checks/reproduce.py

pdf:
	$(PDFLATEX) -halt-on-error -interaction=nonstopmode hilbert.tex
	$(PDFLATEX) -halt-on-error -interaction=nonstopmode hilbert.tex
	$(PDFLATEX) -halt-on-error -interaction=nonstopmode hilbert.tex

note:
	$(PYTHON) -BES checks/elementary.py
	cd notes && $(PDFLATEX) -halt-on-error -interaction=nonstopmode selberg.tex
	cd notes && $(PDFLATEX) -halt-on-error -interaction=nonstopmode selberg.tex

phases:
	$(PYTHON) -B checks/nearby.py
	cd notes && $(PDFLATEX) -halt-on-error -interaction=nonstopmode phases.tex
	cd notes && $(PDFLATEX) -halt-on-error -interaction=nonstopmode phases.tex
	cd notes && $(PDFLATEX) -halt-on-error -interaction=nonstopmode phases.tex

lean-deps:
	cd lean && lake exe cache get

core:
	cd lean && lake build WeightedHilbert.Core && lake env lean KernelAudit.lean

lean:
	cd lean && lake build WeightedHilbert && lake env lean Audit.lean

replay:
	cd lean && lake env lean --run Replay.lean
