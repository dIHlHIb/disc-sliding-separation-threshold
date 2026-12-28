# A sharp separation threshold for monotone disc sliding

**dIHlHIb** · [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](checks.py) · [Recorded results](expected.txt)

[Abrahamsen and Halperin, §4](https://www.cgt-journal.org/index.php/cgt/article/download/85/92/889#page=13) ask about moving each unlabeled disc once. The earlier paper *Monotone sliding of unlabeled unit discs is NP-complete* (dIHlHIb, v1.0.0) forces an assignment and uses additional endpoint overlaps to impose an order. Here we eliminate every additional overlap. Hardness comes from the need to find a path even when every goal is free of other discs.

[Dumitrescu and Jiang](https://adriandumitrescu.org/coins3.pdf) allow repeated slides within a total budget. [Abellanas et al.](https://doi.org/10.1016/j.comgeo.2005.06.005) study straight translations. [Geft, Halperin and Nakar](https://arxiv.org/pdf/2104.07011) study monotone coordination and scheduling around a pivot. [Banyassady et al.](https://arxiv.org/abs/2205.07777) consider separated robots in simple polygons. The √5 bound of Solovey, Yu, Zamir and Halperin, discussed by [Farhana, Filtser and Goldshtein](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2026.43), measures clearance from obstacles. Our distance compares endpoints of **different matched pairs**.

## Result

Unit-radius discs move one at a time in the whole plane. Each disc can follow an arbitrary continuous curve once to its permanent destination. Starts and targets are rational points. Join a start to a target when their distance is strictly less than two. Require that these edges form a perfect matching, with positive matched distances.

Let δ be the minimum distance between endpoints of different pairs. This includes start to start, goal to goal and both cross distances.

- **At δ ≥ √5**, every order of straight slides along the matching works.
- **For every fixed rational 0 ≤ d < √5**, deciding feasibility with δ ≥ d is NP-complete. The constructed instances have δ strictly above both d and two.
- For a strict displacement cap 2h, with fixed rational 3/5 ≤ h ≤ 1, the same result holds with √(4 + h²) in place of √5.

The results hold with or without tangency and with the matching prescribed. The lower bound uses only two displacement lengths. The input pairs force every disc to move. The proof uses [Pilz, Theorem 10](https://dmtcs.episciences.org/articles/5521/download#page=15) and includes the geometry, grid construction and a polynomial verifier that does not require path coordinates.

## Reproduce the checks

Run from this directory with standard Python 3.9 or later and assertions enabled. No dependencies, downloads or external solvers are needed.

```sh
python3 -B run.py
```

The command runs in one process and compares all output with [expected.txt](expected.txt). The checks are independent of the proposed escape paths. Section 8 explains how ray crossings on two graphs certify either separation or connectivity. An inconclusive test stops the run.

| Test | Scope |
| --- | --- |
| Scale inequalities | Five parameter choices, up to q = 1 − 10⁻²⁴ |
| Every assignment and order | 86,436 trials on seven instances, including closed and opening five-disc cages |
| Local geometry | 2,433 candidate transitions on 120 small drawings, including reversed rooms, the two shared event types and five ring patterns |
| Grid and logic | Six formula drawings, all 96 choices of signs before the bridge, and exhaustive truth tables |
| Full geometry | All 61 active moves of a 5,452-disc witness with uniform post-state bounds, plus both endpoints of every pair at a lower bound of 2.23606797749978969640917 |

Small drawings use exhaustive subset search over active events, combining prefixes with identical moved sets. The post moves can occur in any order by the uniform clearance estimates. On the large drawings we enumerate the cuts at the bridge and propagate private events. We do not exhaust all disc permutations there.

## Generate an instance

The generator accepts nonempty simplified signed clause lists in cycle order, followed in that order by variables numbered 1 through n. Each variable occurs in at most three clauses. Independent same-sign incidences must not alternate. Use integers or fractions for h and d.

```python
from fractions import Fraction
from checks import instance

pairs = list(instance(1, [(1,), (-1,)], h=1, d=Fraction("2.23606797")))
starts, targets = zip(*pairs)
```

This example has 10,600 discs and is infeasible. Each pair contains two rational points in radius-one units. For an unlabeled input use the two point sets separately. To rebuild the paper, run `pdflatex -interaction=nonstopmode -no-shell-escape paper.tex` twice with Latin Modern installed and [rooms.pdf](rooms.pdf) alongside the source.

## Partial Lean proof

Lean proves the straight-slide half of the threshold for real coordinates and parameters, including the endpoints and uniform continuity of the path. With squared foreign separation at least 4 + h² and displacements strictly below 2h, the segment avoids contact for every choice of stationary starts and goals. The real numbers are constructed from Cauchy sequences of rationals. The original denominator-cleared proof is also included.

For the cap two, [the threshold theorem](lean/Threshold.lean) also proves that **every smaller bound admits an infeasible rational instance**. Four posts trap a fifth disc. Each post can be at either endpoint when the fifth disc tries to move. A finite mesh argument rules out every uniformly continuous detour, even with tangency allowed. The proof covers arbitrary assignments by deriving the matching from the paths.

The [order verifier](lean/Verifier.lean) accepts a list of n ranks in the range 0 through n−1 given a correct test for one moving disc. [BridgeOrder.lean](lean/BridgeOrder.lean) proves both directions of the satisfiability argument for the two opposing rows of events after contracting the incidence wires.

**The NP-completeness claim remains partial.** The proofs do not yet realize the event constraints by rooms in the plane or prove a polynomial-time single-disc connectivity test. The five-disc obstruction establishes sharpness of the universal guarantee independently of complexity.

Author dIHlHIb. The new proofs and text are AI-made without human review.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. See [STATUS.md](STATUS.md) for the statement comparison and the [Lean guide](lean/README.md) for the build.

## Limits and review

The result concerns short matched relocations, with separation across all foreign endpoints. It gives no such threshold for arbitrary assignments, separation only within the two placements or hardness for straight-only paths. A short displacement may require a long detour. The strict cap matters if contact is forbidden. The hardness construction fits every fixed real lower promise below the threshold. The language statement uses rational bounds to make validation effective. Finite tests supplement the general proof.

The proofs, programs and text were produced with heavy use of AI systems. For the original version, one independent AI reviewer re-derived the proof, including the geometry and the reduction, and wrote the accompanying checks. The additional Lean results and documentation are AI-assisted. An independent AI reader compared the earlier Lean statements with the text. No human expert or journal has reviewed this work.

Copyright 2026 dIHlHIb. [MIT for code and data, CC BY 4.0 for text and figures](LICENSE).
