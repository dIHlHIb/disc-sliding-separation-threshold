import Verifier
/-! Author dIHlHIb. AI-made, no human review.
A rational family of closed four-post barriers for the unit-radius problem. -/
namespace Discs.Cage
open RelRoots CRing OField
noncomputable section

def diameterSq : Real := four (sq (1:Real))
def five : Real := diameterSq + 1
def Rational (p : Point Real) := ∃ a b : Q, p = (Real.ofQ a, Real.ofQ b)

def Sharp : Prop := ∀ d : Real, 0 ≤ d → sq d < five →
  ∃ e : Board 5, (∀ i b, Rational (e i b)) ∧ Short e ∧
    (∀ i, 0 < gap (e i false) (e i true)) ∧
    (∀ i j, i ≠ j → ∀ a b, diameterSq < gap (e i a) (e j b) ∧
        sq d < gap (e i a) (e j b)) ∧
    ∀ contact, ¬ Feasible contact e

def side (b : Bool) (x : Real) := if b then x else -x
def shift (ε : Real) (b : Bool) := if b then ε else 0
def corner (a b : Bool) : Fin 5 :=
  if a then (if b then 1 else 2) else (if b then 3 else 4)

def post (r ε : Real) (a b moved : Bool) : Point Real :=
  (side a r, side b (r + shift ε moved))

def board (t ε : Real) (i : Fin 5) (m : Bool) : Point Real :=
  if i = 0 then (if m then (t+t+t,0) else (t,0))
  else post (t+t) ε (decide (i.val ≤ 2)) (decide (i.val = 1 ∨ i.val = 3)) m

theorem atCorner (t ε) (a b m) :
    board t ε (corner a b) m = post (t+t) ε a b m := by cases a <;> cases b <;> rfl

theorem splitIndex (i : Fin 5) : i = 0 ∨ ∃ a b, i = corner a b := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with e|e|e|e|e
  · exact Or.inl e
  · exact Or.inr ⟨true,true,e⟩
  · exact Or.inr ⟨true,false,e⟩
  · exact Or.inr ⟨false,true,e⟩
  · exact Or.inr ⟨false,false,e⟩

theorem corner_ne (a b) : (0:Fin 5) ≠ corner a b := by cases a <;> cases b <;> decide

theorem monoSq {a b : Real} (h : 0 ≤ a) (k : a ≤ b) : sq a ≤ sq b :=
  mul_le_mul k k h (le_trans _ _ _ h k)

theorem strictSq {a b : Real} (h : 0 < a) (k : a < b) : sq a < sq b := by
  apply lt_of (mul_pos (sub_pos k) (add_pos (lt_trans h k) (le_of_lt h)))
  unfold sq; cring

theorem leftSq {a b c : Real} (h : sq a + sq b < sq c) : sq a < sq c :=
  lt_of_le_of_lt (le_of (mul_self_nonneg b) (by unfold sq; cring)) h

/-- A uniformly continuous slide traverses any predicate stable under
steps of a fixed positive size. This proof uses an explicit finite mesh. -/
theorem mesh (f : Real → Point Real) (cont : ContinuousSlide f) (P : Point Real → Prop)
    (init : P (f 0)) {ε : Real} (ep : 0 < ε)
    (step : ∀ u v : Real, 0 ≤ u → u ≤ 1 → P (f u) → gap (f u) (f v) < sq ε → P (f v)) :
    P (f 1) := by
  obtain ⟨δ,dp,close⟩ := cont ε ep
  obtain ⟨n,lt⟩ := arch' (a := (1:Real)) dp
  have np : 0 < n := by
    cases n with
    | zero => rw [nc,zero_mul] at lt; exact False.elim (lt zero_le_one)
    | succ n => omega
  let h := Fld.inv (nc n : Real)
  have hp : 0 < h := inv_pos (nc_pos np)
  have endpt : nc n * h = 1 := Fld.mul_inv _ (ne_of_gt (nc_pos np))
  have small : h < δ := by
    intro bad
    have a := mul_le_mul_left (nc_nonneg n) bad
    rw [endpt] at a
    exact lt a
  have walk (i : Nat) (bound : i ≤ n) : P (f (nc i*h)) := by
    induction i with
    | zero => rw [nc,zero_mul]; exact init
    | succ i ih =>
      have hi := Nat.le_of_succ_le bound
      apply step (nc i*h) _ (mul_nonneg _ _ (nc_nonneg i) (le_of_lt hp)) _ (ih hi)
      · apply close
        rw [show sq (nc i*h-nc (i+1)*h) = sq h by
          change sq (nc i*h-(nc i+1)*h) = sq h; unfold sq; cring]
        exact strictSq hp small
      · exact le_trans _ _ _ (mul_le_mul (nc_le hi) (le_refl _) (le_of_lt hp) (nc_nonneg n))
          (le_of_eq endpt)
  rw [← endpt]; exact walk n (Nat.le_refl _)

def Within (r x : Real) := -r ≤ x ∧ x ≤ r
def Inside (r : Real) (p : Point Real) := Within r p.1 ∧ Within r p.2

theorem almost {r x y ε : Real} (h : Within r x) (out : ¬ Within r y)
    (small : sq (x + -y) < sq ε) (ep : 0 < ε) :
    ∃ b, 0 ≤ r - side b x ∧ r - side b x ≤ ε := by
  by_cases lt : y ≤ r
  · have low : y ≤ -r := le_of_lt (show y < -r from fun bad => out ⟨bad,lt⟩)
    refine ⟨false,le_of (sub_nonneg h.1) (by unfold side; simp only [Bool.false_eq_true,↓reduceIte]; cring),?_⟩
    apply not_lt.mp
    intro big
    have b : ε ≤ x + -y := le_trans _ _ _ (le_of_lt big) (le_of (sub_nonneg low)
      (by unfold side; simp only [Bool.false_eq_true,↓reduceIte]; cring))
    exact small (monoSq (le_of_lt ep) b)
  · refine ⟨true,sub_nonneg h.2,?_⟩
    apply not_lt.mp
    intro big
    have b : ε ≤ y - x := le_trans _ _ _ (le_of_lt big)
      (le_of (sub_nonneg (le_of_lt (show r < y from lt))) (by change _ - (r-x) = _; cring))
    rw [show sq (x + -y) = sq (y-x) by unfold sq; cring] at small
    exact small (monoSq (le_of_lt ep) b)

theorem near {r x : Real} (h : Within r x) : ∃ b, 0 ≤ r-side b x ∧ r-side b x ≤ r := by
  rcases le_total 0 x with lo|lo
  · exact ⟨true,sub_nonneg h.2,le_of lo (by change r-(r-x) = _; cring)⟩
  · refine ⟨false,?_,?_⟩
    · exact le_of (sub_nonneg h.1) (by change r- -x-0 = _; cring)
    · exact le_of (sub_nonneg lo) (by change r-(r- -x) = _; cring)

theorem sideBound {r x z a b : Real} {s : Bool}
    (h : 0 ≤ r-side s x) (k : r-side s x ≤ a) (lz : 0 ≤ z) (uz : z ≤ b) :
    sq (side s (r+z) + -x) ≤ sq (a+b) := by
  rw [show sq (side s (r+z) + -x) = sq (r-side s x+z) by
    cases s <;> simp only [side,Bool.false_eq_true,↓reduceIte,sq] <;> cring]
  exact monoSq (add_nonneg h lz) (add_le_add k uz)

theorem shiftBounds {ε} (ep : 0 < ε) (m) : 0 ≤ shift ε m ∧ shift ε m ≤ ε := by
  cases m
  · exact ⟨le_refl _,le_of_lt ep⟩
  · exact ⟨le_of_lt ep,le_refl _⟩
end
end Discs.Cage
