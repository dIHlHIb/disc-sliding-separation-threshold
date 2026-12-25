import Clearance
namespace Discs

-- Two unit discs, each displaced by one. The smallest distance between
-- foreign endpoints is exactly the square root of five.
def pair (i : Fin 2) (b : Bool) : Point Int :=
  if i = 0 then (if b then (1,0) else (0,0)) else (if b then (-2,2) else (-1,2))

theorem pairSep : ∀ i j, i ≠ j → ∀ a b, 4*((1:Int)*1) + 1*1 ≤ gap (pair i a) (pair j b) := by
  decide
theorem pairTight : gap (pair 0 false) (pair 1 false) = 5 := by decide
theorem pairCap : ∀ i, gap (pair i false) (pair i true) < 4*((1:Int)*1) := by decide

-- All hypotheses hold together, so both discs slide in either order.
theorem pairSlides (done : Fin 2 → Bool) (i j : Fin 2) (ne : i ≠ j) (p q : Int)
    (pp : 0 ≤ p) (pq : 0 ≤ q) (s : 0 < p+q) :
    (p+q)*(p+q)*(4*(1*1)) <
      norm (blend p q (diff (pair i false) (pair j (done j)))
                      (diff (pair i true) (pair j (done j)))) :=
  rationalSlides pair 1 1 pairSep pairCap done i j ne p q pp pq s

-- The cap must be strict. A displacement of exactly two past a disc at
-- distance root five from both ends touches that disc halfway.
theorem capSharp : 4*((1:Int)*1)+1*1 ≤ norm ((-1,2) : Point Int) ∧
    4*((1:Int)*1)+1*1 ≤ norm ((1,2) : Point Int) ∧
    gap ((-1,2) : Point Int) (1,2) = 4*(1*1) ∧
    norm (blend 1 1 ((-1,2) : Point Int) (1,2)) = (1+1)*(1+1)*(4*(1*1)) := by decide
end Discs

-- Reports for the remaining results.
#print axioms Discs.pairSep
#print axioms Discs.pairTight
#print axioms Discs.pairCap
#print axioms Discs.pairSlides
#print axioms Discs.capSharp
