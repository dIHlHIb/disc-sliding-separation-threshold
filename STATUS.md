# Partial Lean proof

| Claim of the README and paper | Coverage |
|---|---|
| At δ ≥ √(4 + h²) with displacements below 2h, every order of straight slides along the matching works | **PROVED in full** for rational endpoints, unit and h and rational positions along the slide, by `rationalSlides` in [Clearance.lean](lean/Clearance.lean), after clearing denominators |
| The same for real coordinates and positions | **PROVED** by `realSlides` in [Slides.lean](lean/Slides.lean), including endpoints and uniform continuity. The instance `realExact` supplies every law for the Cauchy reals |
| The case δ ≥ √5 | The case h = 1 of the previous rows |
| The clearance is strict, so the result holds with or without tangency | **PROVED in full**, in the same sense |
| NP-completeness for every rational bound below the threshold | **NOT covered** |
| The matching is forced, or may be prescribed in the hard instances | **PROVED** for schedules satisfying the necessary endpoint conditions by `forced`. Applying this to the specific reduction still requires verification of the constructed instances |
| Membership in NP, the verifier, the constructed instances and the checks in Python | **NOT covered** |

## Reading the statements

* `ends i false` and `ends i true` are the start and target of disc i. `gap` is the squared distance of two points and `norm` the squared length of a vector.
* `unit` is the disc radius and `h` the displacement parameter, in the same coordinate units. The separation hypothesis is 4·unit² + h² ≤ squared distance, for all endpoints of different discs. It includes start to start, target to target and both cross distances. The cap says that each squared displacement is less than 4h².
* `done` says which discs have already moved. It is arbitrary, so every order and every intermediate placement is covered. Disc i moves and disc j rests at its start or target.
* A position on the slide is given by weights p, q ≥ 0 with positive sum. The moving centre is (p·start + q·target)/(p+q). The conclusion is multiplied by (p+q)² and says that the squared distance of the centres is strictly greater than 4·unit².
* [Checks.lean](lean/Checks.lean) contains two discs with smallest foreign distance exactly √5, so the hypotheses can hold together at the threshold. `capSharp` shows that the cap must be strict: a displacement of exactly two can lead to contact halfway.

* For real parameters `segment` uses weights 1−t and t. `ContinuousSlide` uses squared distances in the uniform ε–δ condition. `realSlides` applies to each stage of every order, using the same path for every setting of the other discs.
* `Schedule` assumes distinct permanent targets and move ranks and that a target reached earlier clears every later start. It does not assume the matching. With squared matched distances below four, `forced` gives the assignment by induction on the move rank. With positive matched distances `mustMove` gives nontrivial displacements. `disjointSites` additionally uses foreign start-to-goal separation to rule out a shared site independently of any schedule.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds in a fresh temporary directory with the installed standard library and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded.

The original theorems use at most `propext` and `Quot.sound`. The real development also uses `Classical.choice`. None uses native evaluation. No geometry library is used. `Exact` lists every law the proof needs, and instances for the integers and the Cauchy reals are proved. The bundled ring tactic constructs proofs checked by Lean.

The formalization used AI systems extensively. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.
