# Lean verification

Author dIHlHIb. AI-assisted work without human review.

From the package root run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH. The checker builds sequentially in a fresh directory, checks for banned declarations and compares every axiom report to [AXIOMS.txt](AXIOMS.txt). It allows the single `cring` tactic declaration in Ring.lean.

Clearance.lean proves the algebraic inequality. Checks.lean gives boundary examples. Slides.lean supplies the real instance, continuous paths, and the forced matching under the schedule conditions in [STATUS.md](../STATUS.md).

The MIT-licensed RelRoots arithmetic modules are bundled from the same author's reliability-roots-high-connectivity development, including a powers and list excerpt. They construct a complete Archimedean ordered field from rational Cauchy sequences. Only the Lean distribution is required.
