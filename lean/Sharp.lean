import Trap
/-! Author dIHlHIb. AI-made, no human review. -/
namespace Discs.Cage
open RelRoots CRing OField
noncomputable section

theorem separates {t ε : Real} (tp : 0 < t) (ep : 0 < ε) (i j) (ne : i ≠ j) (a b) :
    sq t + sq (t+t) ≤ gap (board t ε i a) (board t ε j b) := by
  rcases splitIndex i with rfl|⟨u,v,rfl⟩ <;> rcases splitIndex j with rfl|⟨x,y,rfl⟩
  · contradiction
  · rw [atCorner]; exact separatedPost tp ep _ _ _ _
  · rw [atCorner,symmetry]; exact separatedPost tp ep _ _ _ _
  · rw [atCorner,atCorner]; exact posts tp ep _ _ _ _ ne _ _

theorem travel (t ε : Real) (i) :
    gap (board t ε i false) (board t ε i true) = sq (t+t) ∨
    gap (board t ε i false) (board t ε i true) = sq ε := by
  rcases splitIndex i with rfl|⟨u,v,rfl⟩
  · left; change gap (t,0) (t+t+t,0) = _
    unfold gap norm diff sq; dsimp only; cring
  · right; rw [atCorner,atCorner]
    cases v <;> simp only [gap,norm,diff,post,side,shift,sq,Bool.false_eq_true,↓reduceIte] <;> cring

theorem rationalBoard (p q : Q) (i b) : Rational (board (Real.ofQ p) (Real.ofQ q) i b) := by
  rcases splitIndex i with rfl|⟨u,v,rfl⟩
  · cases b
    · exact ⟨p,0,rfl⟩
    · exact ⟨p+p+p,0,rfl⟩
  · rw [atCorner]
    refine ⟨if u then p+p else -(p+p),
      if v then p+p+(if b then q else 0) else -(p+p+(if b then q else 0)),?_⟩
    cases u <;> cases v <;> cases b <;> rfl

def ten : Real := five+five

theorem choose (d : Real) (lt : sq d < five) :
    ∃ q : Q, 0 < Real.ofQ q ∧ Real.ofQ q * ten < 1 ∧ Real.ofQ q * ten < five - sq d := by
  have p : 0 < five := by
    have a := add_pos (zero_lt_one (K := Real)) zero_le_one
    have b := add_pos a (le_of_lt a)
    exact lt_of (add_pos b zero_le_one) (by unfold five diameterSq four sq; cring)
  obtain ⟨x,xp,l,r⟩ := exists_min zero_lt_one (sub_pos lt)
  obtain ⟨c,cp,_,cx⟩ := exists_small ten xp
  obtain ⟨q,qp,m⟩ := Real.exists_rat cp
  have h := mul_lt_mul_left (add_pos p (le_of_lt p)) m
  rw [mul_comm,mul_comm _ c] at h
  exact ⟨q,Real.ofQ_lt.mpr qp,lt_of_lt_of_le (lt_trans h cx) l,lt_of_lt_of_le (lt_trans h cx) r⟩

theorem scale {d ε : Real} (ep : 0 < ε) (h : ε * ten < 1) (k : ε * ten < five - sq d) :
    let t := 1 - ε
    0 < t ∧ t < 1 ∧ ε < 1 ∧
    sq (ε+ε) + sq ((t+t)+ε) < diameterSq ∧
    diameterSq < sq t + sq (t+t) ∧ sq d < sq t + sq (t+t) := by
  have a := le_of_lt ep
  have b := add_nonneg a a
  have c := add_nonneg b b
  have e := add_nonneg c a
  have small : ε < 1 := lt_of_le_of_lt
    (le_of (add_nonneg c e) (by unfold ten five diameterSq four sq; cring)) h
  have plus : 0 ≤ sq ε := mul_self_nonneg _
  have extra := add_nonneg (add_nonneg (add_nonneg plus plus) (add_nonneg plus plus)) plus
  have p : 0 < (1+1+1+1)-(ε+ε+ε+ε+ε) :=
    lt_of (add_pos (sub_pos h) (add_nonneg e
      (add_nonneg zero_le_one (add_nonneg zero_le_one zero_le_one))))
      (by unfold ten five diameterSq four sq; cring)
  refine ⟨sub_pos small,lt_of ep (by cring),small,?_,?_,?_⟩
  · exact lt_of (mul_pos ep p) (by unfold diameterSq four sq; cring)
  · exact lt_of (add_pos (sub_pos h) extra) (by unfold ten five diameterSq four sq; cring)
  · exact lt_of (add_pos (sub_pos k) extra) (by unfold ten five diameterSq four sq; cring)

theorem sharp : Sharp := by
  intro d _ lt
  obtain ⟨q,h,a,b⟩ := choose d lt
  let ε := Real.ofQ q
  let t := 1-ε
  obtain ⟨tp,tu,eu,barrier,clear,bound⟩ := scale h a b
  have p := add_pos tp (le_of_lt tp)
  have lens (i) : 0 < gap (board t ε i false) (board t ε i true) ∧
      gap (board t ε i false) (board t ε i true) < diameterSq := by
    have d2 : diameterSq = sq ((1:Real)+1) := by unfold diameterSq four sq; cring
    rw [d2]
    rcases travel t ε i with e|e
    · rw [e]; exact ⟨mul_pos p p,strictSq p (add_lt_add tu (le_of_lt tu))⟩
    · rw [e]
      exact ⟨mul_pos h h,strictSq h (lt_of_lt_of_le eu (le_of zero_le_one (by cring)))⟩
  have short : Short (board t ε) := fun i => (lens i).2
  refine ⟨board t ε,rationalBoard (1-q) q,short,fun i => (lens i).1,?_,?_⟩
  · intro i j ne u v
    have far := separates tp h i j ne u v
    exact ⟨lt_of_lt_of_le clear far,lt_of_lt_of_le bound far⟩
  · intro contact feasible
    obtain ⟨r,_,path⟩ := (matched short).mp feasible
    exact trapped tp h barrier _ contact (path 0)
end
end Discs.Cage
#print axioms Discs.Cage.sharp
