import Cage
/-! Author dIHlHIb. AI-made, no human review. -/
namespace Discs.Cage
open RelRoots CRing OField
noncomputable section

theorem postBound {p : Point Real} {r ε a b : Real} {u v : Bool} (ep : 0 < ε)
    (hx : 0 ≤ r-side u p.1 ∧ r-side u p.1 ≤ a)
    (hy : 0 ≤ r-side v p.2 ∧ r-side v p.2 ≤ b) (m) :
    gap (post r ε u v m) p ≤ sq (a+ε) + sq (b+ε) := by
  have x := sideBound hx.1 hx.2 (le_refl 0) (le_of_lt ep)
  rw [add_zero] at x
  have z := shiftBounds ep m
  exact add_le_add x (sideBound hy.1 hy.2 z.1 z.2)

theorem trapped {t ε : Real} (tp : 0 < t) (ep : 0 < ε)
    (block : sq (ε+ε) + sq ((t+t)+ε) < diameterSq) (done : Fin 5 → Bool) (contact) :
    ¬ Query contact (board t ε) 0 done := by
  rintro ⟨f,start,finish,cont,avoid⟩
  let r := t+t
  have rp : 0 < r := add_pos tp (le_of_lt tp)
  have init : Inside r (f 0) := by
    rw [start]
    change Within (t+t) t ∧ Within (t+t) 0
    exact ⟨⟨le_of (le_of_lt (add_pos tp (le_of_lt rp))) (by unfold r; cring),
        le_of (le_of_lt tp) (by cring)⟩,le_of (le_of_lt rp) (by unfold r; cring),le_of_lt rp⟩
  have walk : Inside r (f 1) := by
    apply mesh f cont _ init ep
    intro u v lo hi inside move
    have clear (a b) : diameterSq ≤ gap (post r ε a b (done (corner a b))) (f u) := by
      have h := clearWeak (avoid (corner a b) (corner_ne a b) u lo hi)
      dsimp only at h
      rw [atCorner] at h
      exact h
    change sq ((f u).1 + -(f v).1) + sq ((f u).2 + -(f v).2) < _ at move
    constructor
    · apply Classical.byContradiction
      intro out
      obtain ⟨a,ha⟩ := almost inside.1 out (leftSq move) ep
      obtain ⟨b,hb⟩ := near inside.2
      exact block (le_trans _ _ _ (clear a b) (postBound ep ha hb _))
    · apply Classical.byContradiction
      intro out
      rw [add_comm] at move
      obtain ⟨a,ha⟩ := near inside.1
      obtain ⟨b,hb⟩ := almost inside.2 out (leftSq move) ep
      rw [add_comm] at block
      exact block (le_trans _ _ _ (clear a b) (postBound ep ha hb _))
  rw [finish] at walk
  have h : t+t+t ≤ t+t := walk.1.2
  exact (lt_of tp (show t+t+t-(t+t) = t by cring)) h

theorem symmetry (u v : Point Real) : gap u v = gap v u := by
  unfold gap norm diff sq; dsimp only; cring

theorem separatedPost {t ε : Real} (tp : 0 < t) (ep : 0 < ε)
    (u v b : Bool) (m) :
    sq t + sq (t+t) ≤ gap (board t ε 0 b) (post (t+t) ε u v m) := by
  let y := t+t + shift ε m
  have p := le_of_lt tp
  have z := monoSq (add_nonneg p p) (le_of (shiftBounds ep m).1
    (show y-(t+t) = shift ε m by unfold y; cring))
  have a : sq t ≤ sq (t+t+t) :=
    monoSq p (le_of (add_nonneg p p) (by cring))
  have b5 : sq t ≤ sq (t+t+t+t+t) :=
    monoSq p (le_of (add_nonneg (add_nonneg p p) (add_nonneg p p)) (by cring))
  have e : sq ((board t ε 0 b).1 + -(side u (t+t))) ≥ sq t := by
    cases b <;> cases u
    · exact le_trans _ _ _ a (le_of_eq (by change sq (t+t+t) = sq (t + - -(t+t)); unfold sq; cring))
    · exact le_of_eq (by change sq t = sq (t + -(t+t)); unfold sq; cring)
    · exact le_trans _ _ _ b5 (le_of_eq (by change sq (t+t+t+t+t) = sq (t+t+t + - -(t+t)); unfold sq; cring))
    · exact le_of_eq (by change sq t = sq (t+t+t + -(t+t)); unfold sq; cring)
  apply add_le_add e
  have h : (board t ε 0 b).2 = 0 := by cases b <;> rfl
  change _ ≤ sq ((board t ε 0 b).2 + -(side v y))
  rw [h]
  exact le_trans _ _ _ z (le_of_eq (by cases v <;>
    simp only [side,Bool.false_eq_true,↓reduceIte,sq] <;> cring))

theorem opposite {r a b : Real} (rp : 0 ≤ r) (ha : r ≤ a) (hb : r ≤ b)
    {u v : Bool} (ne : u ≠ v) : sq (r+r) ≤ sq (side u a + -(side v b)) := by
  apply le_trans _ _ _ (monoSq (add_nonneg rp rp) (add_le_add ha hb))
  apply le_of_eq
  cases u <;> cases v <;> first | contradiction | simp only [sq,side,Bool.false_eq_true,↓reduceIte]; cring

theorem posts {t ε : Real} (tp : 0 < t) (ep : 0 < ε)
    (u v a b : Bool) (ne : corner u v ≠ corner a b) (m l) :
    sq t + sq (t+t) ≤ gap (post (t+t) ε u v m) (post (t+t) ε a b l) := by
  let r := t+t
  have p := le_of_lt tp
  have rp : 0 ≤ r := add_nonneg p p
  have l1 : sq t + sq r ≤ sq (r+r) := by
    have h : 0 ≤ sq t := mul_self_nonneg _
    have g := add_nonneg h h
    have k := add_nonneg g g
    exact le_of (add_nonneg (add_nonneg k k) (add_nonneg g h)) (by unfold r sq; cring)
  apply le_trans _ _ _ l1
  unfold gap norm diff post
  dsimp only
  by_cases h : u = a
  · have n : v ≠ b := fun e => ne (by rw [h,e])
    have gt (i) : r ≤ r+shift ε i := le_of (shiftBounds ep i).1 (by cring)
    apply le_trans _ _ _ (opposite rp (gt m) (gt l) n)
    exact le_of (mul_self_nonneg (side u r + -(side a r))) (by unfold sq r; cring)
  · apply le_trans _ _ _ (opposite rp (le_refl _) (le_refl _) h)
    exact le_of (mul_self_nonneg (side v (r+shift ε m) + -(side b (r+shift ε l)))) (by unfold sq r; cring)
end
end Discs.Cage
#print axioms Discs.Cage.trapped
