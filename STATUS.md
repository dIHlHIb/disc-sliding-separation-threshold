# Partial Lean proof

| Claim of the README and paper | Coverage |
|---|---|
| At δ ≥ √(4 + h²) with displacements below 2h, every order of straight slides along the matching works | **PROVED in full** for rational endpoints, unit and h and rational positions along the slide, by `rationalSlides` in [Clearance.lean](lean/Clearance.lean), after clearing denominators |
| The same for real coordinates and positions | **PROVED** by `realSlides` in [Slides.lean](lean/Slides.lean), including endpoints and uniform continuity. The instance `realExact` supplies every law for the Cauchy reals |
| The case δ ≥ √5 | The case h = 1 of the previous rows |
| The clearance is strict, so the result holds with or without tangency | **PROVED in full**, in the same sense |
| Every lower bound below √5 admits infeasible instances under the cap two | **PROVED**. `Discs.threshold` combines the segment theorem with a rational family of five discs. Both contact conventions are covered |
| Logical part of the hardness reduction | **PROVED** for the contracted event conditions in `Discs.Bridge.bridge_iff`. No restriction on the input clause incidence relation is required here |
| NP-completeness for every rational bound below the threshold | **OPEN in Lean**. The bridge events have not been implemented by a proved geometric reduction |
| The matching is forced, or may be prescribed in the hard instances | **PROVED** for schedules satisfying the necessary endpoint conditions by `forced`. Applying this to the specific reduction still requires verification of the constructed instances |
| Order certificate | **PROVED** by `Discs.verifier_iff` subject to a correct single-move path test. The list contains exactly n entries in Fin n |
| Polynomial bit cost, connectivity algorithm, NP membership, full hard instances and Python checks | **OPEN in Lean** |

## Lower-side results

In [Cage.lean](lean/Cage.lean) choose a small positive rational ε, let t = 1−ε and put r = 2t. The moving disc starts at (t,0) and must finish at (3t,0). The other four start at (±r,±r) and each moves vertically outward by ε. All foreign squared distances are at least 5t². The longest matched displacement is below two.

[Trap.lean](lean/Trap.lean) proves that no path of the moving disc can exit the square of radius r. Uniform continuity gives a finite time mesh on which each step has length below ε. At the last sample before an exit one coordinate lies within ε of the boundary. Choose the corner of the corresponding side nearest in the other coordinate. In either post state the squared distance to its centre is at most (2ε)² + (2t+ε)², strictly below four at the chosen scale. [Sharp.lean](lean/Sharp.lean) proves a rational ε exists for every nonnegative real d with d² < 5, ensuring 5t² exceeds both four and d². The zero-indexed disc is trapped regardless of the other move ranks.

[Verifier.lean](lean/Verifier.lean) defines feasibility using distinct permanent targets, a serial order and actual continuous paths. The arrival conditions imply the original forced-matching hypotheses. Compressing any feasible ranks by counting earlier moves gives a bounded certificate. [Threshold.lean](lean/Threshold.lean) implements the list verifier. It performs pairwise rank checks and calls its Boolean path test at most once per moving disc. The equivalence theorem assumes that this test decides the specified single-disc free path problem. Section 7 of the paper still supplies the cell decomposition, connectivity proof and polynomial bit bound by hand.

In [BridgeOrder.lean](lean/BridgeOrder.lean) `Legal` expresses the two opposite row orders with a common bridge, conjunction branches and a merge at each vertex. Following both chains from the bridge extracts an assignment. Conversely `phase` places true signs early and false signs late, fitting the two chains between them. A finite enumeration separates simultaneous ranks. Missing variable inputs are open and unused event labels have no constraints. This is a proof about the contracted constraints. The embedding, private relay and fork events, wall separations, escape paths, and polynomial size bound for the full construction are still paper arguments. Pilz's Linked Planar 3-SAT theorem is used in that paper argument only.

Author dIHlHIb. AI-made, no human review.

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

The formalization used AI systems extensively. An independent AI reader compared the earlier Lean statements with the text. No human expert or journal has reviewed this work.
