import Sharp
/-! Author dIHlHIb. AI-made, no human review.
The universal feasibility threshold and a bounded list certificate. -/
namespace Discs
open RelRoots CRing OField Cage
noncomputable section
variable {n : Nat}

def Straight (e : Board n) (r : Fin n → Nat) :=
  ∀ i, let f := segment (e i false) (e i true)
       f 0 = e i false ∧ f 1 = e i true ∧ ContinuousSlide f ∧
       ∀ j, i ≠ j → ∀ t : Real, 0 ≤ t → t ≤ 1 →
         diameterSq < gap (e j (decide (r j < r i))) (f t)

def UniversalThreshold : Prop :=
  (∀ n (e : Board n), Short e →
    (∀ i j, i ≠ j → ∀ a b, five ≤ gap (e i a) (e j b)) →
    (∀ r, Straight e r) ∧ ∀ contact, Feasible contact e) ∧ Sharp

theorem threshold : UniversalThreshold := by
  refine ⟨?_,sharp⟩
  intro n e short sep
  have straight (r) : Straight e r := by
    intro i
    have bound : ∀ j k, j ≠ k → ∀ a b,
        four (sq (1:Real)) + sq (1:Real) ≤ gap (e j a) (e k b) := by
      unfold sq; rw [mul_one]; exact sep
    obtain ⟨l,h,cont,safe⟩ := realSlides e 1 1 bound short i
    refine ⟨l,h,cont,?_⟩
    intro j ne t lo hi
    rw [symmetry]
    exact safe (fun k => decide (r k < r i)) j ne t lo hi
  refine ⟨straight,fun contact => (matched short).mpr ?_⟩
  refine ⟨Fin.val,fun _ _ h => Fin.ext h,fun i => ?_⟩
  obtain ⟨l,h,cont,safe⟩ := straight Fin.val i
  refine ⟨_,l,h,cont,?_⟩
  intro j ne t lo hi
  have s := safe j ne t lo hi
  cases contact
  · exact s
  · exact le_of_lt s

end

/-- Input certificate is a list of exactly n ranks in [0,n).
The test supplied to Accept is for one moving disc. -/
def verify (test : Fin n → (Fin n → Bool) → Bool) (l : List (Fin n)) : Bool :=
  if h : l.length = n then Accept test (fun i => l[i.val]'(by omega)) else false

theorem verifier_iff (e : Board n) (contact) (short : Short e)
    (test : Fin n → (Fin n → Bool) → Bool)
    (correct : ∀ i s, test i s = true ↔ Query contact e i s) :
    Feasible contact e ↔ ∃ l : List (Fin n), l.length = n ∧ verify test l = true := by
  rw [certificate n e contact short test correct]
  constructor
  · rintro ⟨r,h⟩
    refine ⟨List.ofFn r,by simp,?_⟩
    simp [verify,h]
  · rintro ⟨l,len,h⟩
    rw [verify,dif_pos len] at h
    exact ⟨_,h⟩

end Discs
#print axioms Discs.threshold
#print axioms Discs.verifier_iff
