import Slides
import BridgeOrder

/-! Author dIHlHIb. AI-made, no human review.
Section 7. The certificate carries only ranks. Connectivity for one
moving disc is the explicitly isolated algorithmic obligation. -/
namespace Discs
open RelRoots CRing OField
noncomputable section
variable {n : Nat}
abbrev Board (n : Nat) := Fin n → Bool → Point Real

def Clear (contact : Bool) (u v : Point Real) :=
  if contact then four (sq (1:Real)) ≤ gap u v else four (sq (1:Real)) < gap u v

def Path (contact : Bool) (i : Fin n) (a b : Point Real) (rest : Fin n → Point Real) :=
  ∃ f, f 0 = a ∧ f 1 = b ∧ ContinuousSlide f ∧
    ∀ j, i ≠ j → ∀ t : Real, 0 ≤ t → t ≤ 1 → Clear contact (rest j) (f t)

def Injective {α β : Type} (f : α → β) := ∀ i j, f i = f j → i = j

def Feasible (contact : Bool) (e : Board n) :=
  ∃ (dest : Fin n → Fin n) (r : Fin n → Nat), Injective dest ∧ Injective r ∧
    ∀ i, Path contact i (e i false) (e (dest i) true)
      (fun j => if r j < r i then e (dest j) true else e j false)

def Query (contact : Bool) (e : Board n) (i : Fin n) (done : Fin n → Bool) :=
  Path contact i (e i false) (e i true) (fun j => e j (done j))

def Short (e : Board n) := ∀ i, gap (e i false) (e i true) < four (sq (1:Real))

def Accept (test : Fin n → (Fin n → Bool) → Bool) (cert : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all (fun j => cert i != cert j || i == j) &&
    test i (fun j => decide (cert j < cert i))

def OrderCertificate : Prop :=
  ∀ n (e : Board n) contact, Short e →
    ∀ test, (∀ i s, test i s = true ↔ Query contact e i s) →
    (Feasible contact e ↔ ∃ cert, Accept test cert = true)

theorem clearWeak {contact u v} (h : Clear contact u v) : four (sq (1:Real)) ≤ gap u v := by
  unfold Clear at h
  split at h
  · exact h
  · exact le_of_lt h

theorem matched {contact} {e : Board n} (short : Short e) :
    Feasible contact e ↔ ∃ r : Fin n → Nat, Injective r ∧
      ∀ i, Query contact e i (fun j => decide (r j < r i)) := by
  have state (r : Fin n → Nat) (i) :
      (fun j => e j (decide (r j < r i))) = (fun j => if r j < r i then e j true else e j false) := by
    funext j; by_cases x : r j < r i <;> simp [x]
  constructor
  · rintro ⟨dest,r,dinj,rinj,paths⟩
    have s : Schedule e dest r := by
      refine ⟨dinj,rinj,?_⟩
      intro i j h
      have ne : i ≠ j := by intro a; subst j; omega
      obtain ⟨f,_,finish,_,free⟩ := paths i
      have fit := clearWeak (free j ne 1 (le_of_lt zero_lt_one) (le_refl _))
      dsimp only at fit
      rw [finish,if_neg (show ¬ r j < r i by omega)] at fit
      exact fit
    have eq : dest = id := funext (forced e short dest r s)
    subst dest
    refine ⟨r,rinj,fun i => ?_⟩
    unfold Query
    have h := paths i
    simp only [id_eq] at h
    dsimp only; rw [state]; exact h
  · rintro ⟨r,inj,h⟩
    refine ⟨id,r,fun _ _ x => x,inj,fun i => ?_⟩
    have p := h i
    unfold Query at p
    simp only [id_eq]
    dsimp only at p; rw [state] at p; exact p

theorem member (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val,by simp,by simp⟩

def before (r : Fin n → Nat) (i : Fin n) := (List.finRange n).filter fun j => r j < r i

theorem fewer {α : Type} {p t : α → Bool} (l : List α)
    (sub : ∀ x, p x = true → t x = true) :
    (l.filter p).length ≤ (l.filter t).length ∧
    (∀ x ∈ l, p x = false → t x = true → (l.filter p).length < (l.filter t).length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons,List.filter_cons]
    constructor
    · have := sub a
      cases hp : p a <;> cases ht : t a <;> simp [hp,ht] at * <;> omega
    · intro x m u v
      rcases List.mem_cons.mp m with eq|m
      · subst x; simp [u,v]; omega
      · have lt := ih.2 x m u v
        have := sub a
        cases hp : p a <;> cases ht : t a <;> simp [hp,ht] at * <;> omega

def compress (r : Fin n → Nat) (i : Fin n) : Fin n :=
  ⟨(before r i).length,by
    have h := (fewer (p := fun j => decide (r j < r i)) (t := fun _ => true)
      (List.finRange n) (by simp)).2 i (member i) (by simp) rfl
    rw [List.filter_eq_self.mpr (show ∀ z ∈ List.finRange n, (fun _ => true) z = true by simp)] at h
    simpa [before] using h⟩

theorem compareRank (r : Fin n → Nat) (i j : Fin n) :
    compress r i < compress r j ↔ r i < r j := by
  change (before r i).length < (before r j).length ↔ _
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro e
    have a := (fewer (p := fun k => decide (r k < r j)) (t := fun k => decide (r k < r i))
      (List.finRange n) (by simp; intros; omega)).1
    exact (Nat.not_lt.mpr a) h
  · intro e
    exact (fewer (p := fun k => decide (r k < r i)) (t := fun k => decide (r k < r j))
      (List.finRange n) (by simp; intros; omega)).2 i (member i) (by simp) (decide_eq_true e)

theorem certificate : OrderCertificate := by
  intro n e contact short test correct
  rw [matched short]
  constructor
  · rintro ⟨r,inj,h⟩
    refine ⟨compress r,List.all_eq_true.mpr ?_⟩
    intro i _
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_,(correct i _).mpr ?_⟩
    · intro j _
      by_cases eq : compress r i = compress r j
      · have a := compareRank r i j
        have b := compareRank r j i
        have same := inj i j (by omega)
        simp [same]
      · simp [eq]
    · simp only [compareRank]; exact h i
  · rintro ⟨cert,h⟩
    have row (i) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (member i))
    refine ⟨fun i => (cert i).val,?_,fun i => (correct i _).mp (row i).2⟩
    intro i j eq
    have same : cert i = cert j := Fin.ext eq
    have a := List.all_eq_true.mp (row i).1 j (member j)
    simpa [same] using a

end
end Discs
#print axioms Discs.matched
#print axioms Discs.certificate
