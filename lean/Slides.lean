import Clearance
import RelRoots.Reals

/-! Straight paths over the Cauchy reals and the assignment constraint.
Author dIHlHIb. AI-assisted work without human review. -/
namespace Discs
open RelRoots CRing OField
noncomputable section

instance realExact : Exact Real where
  aa := add_assoc
  ac := add_comm
  ma := mul_assoc
  mc := mul_comm
  dist := mul_add
  az := add_zero
  an := add_neg
  nn := neg_neg
  na := neg_add
  mn := mul_neg
  square := mul_self_nonneg
  posSquare h := mul_pos h h
  nonneg := mul_nonneg _ _
  refl := le_refl
  plus := add_le_add
  grow h n := mul_le_mul_left n h
  strict h n := mul_lt_mul_left n h
  before := lt_of_le_of_lt
  after := lt_of_lt_of_le
  shift := by
    intro a b c h
    rw [add_comm c, add_comm c]
    exact add_lt_add h (le_refl _)
  cancel h := fun k => h (add_le_add k (le_refl _))
  half h := fun k => h (add_le_add k k)

def segment (a b : Point Real) (t : Real) := blend (1-t) t a b

def ContinuousSlide (f : Real → Point Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧
    ∀ s t, sq (s-t) < sq δ → gap (f s) (f t) < sq ε

theorem continuous (a b : Point Real) : ContinuousSlide (segment a b) := by
  intro ε he
  have non : 0 ≤ gap a b := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  obtain ⟨δ,dt,du,small⟩ := exists_small (gap a b) (mul_pos he he)
  refine ⟨δ,dt,fun s t st => ?_⟩
  have id : gap (segment a b s) (segment a b t) = sq (s-t) * gap a b := by
    unfold gap segment norm diff blend sq
    dsimp only
    cring
  rw [id]
  have sd : sq (s-t) ≤ δ := le_trans _ _ _ (le_of_lt st)
    (le_trans _ _ _ (mul_le_mul_left (le_of_lt dt) du) (le_of_eq (mul_one δ)))
  exact lt_of_le_of_lt (mul_le_mul sd (le_refl _) non (le_of_lt dt)) small

theorem endpoints (a b : Point Real) :
    segment a b 0 = a ∧ segment a b 1 = b := by
  constructor <;> apply Prod.ext <;> unfold segment blend <;> dsimp only <;> cring

variable {ι : Type} (ends : ι → Bool → Point Real)

/-- Every stage of any order. The same path works against every possible
combination of stationary endpoints. -/
theorem realSlides (unit h : Real)
    (sep : ∀ i j, i ≠ j → ∀ a b,
      four (sq unit) + sq h ≤ gap (ends i a) (ends j b))
    (cap : ∀ i, gap (ends i false) (ends i true) < four (sq h)) (i : ι) :
    let f := segment (ends i false) (ends i true)
    f 0 = ends i false ∧ f 1 = ends i true ∧ ContinuousSlide f ∧
      ∀ (done : ι → Bool) j, i ≠ j → ∀ t : Real, 0 ≤ t → t ≤ 1 →
        four (sq unit) < gap (f t) (ends j (done j)) := by
  obtain ⟨left,right⟩ := endpoints (ends i false) (ends i true)
  refine ⟨left,right,continuous _ _,?_⟩
  intro done j ne t lo hi
  have s : 1-t+t = 1 := by cring
  have clear := everyOrder ends unit h sep cap done i j ne (1-t) t
    (sub_nonneg hi) lo (s.symm ▸ zero_lt_one)
  rw [s, show sq (1 : Real) = 1 from mul_one 1, one_mul] at clear
  have move (a b z : Point Real) :
      diff (segment a b t) z = blend (1-t) t (diff a z) (diff b z) := by
    apply Prod.ext <;> unfold segment blend diff <;> dsimp only <;> cring
  unfold gap
  rw [move]
  exact clear

/-- A putative assignment of starts to distinct permanent targets. The rank
of a move records its turn. A goal reached before another start departs
must be clear of it, even when contact is allowed. -/
structure Schedule (dest : ι → ι) (rank : ι → Nat) : Prop where
  distinct : ∀ i j, dest i = dest j → i = j
  serial : ∀ i j, rank i = rank j → i = j
  legal : ∀ i j, rank i < rank j →
    four (sq (1 : Real)) ≤ gap (ends j false) (ends (dest i) true)

/-- This argument applies below the straight-slide threshold as well. -/
theorem forced (short : ∀ i, gap (ends i false) (ends i true) < four (sq (1 : Real)))
    (dest : ι → ι) (rank : ι → Nat) (ok : Schedule ends dest rank) :
    ∀ i, dest i = i := by
  intro i
  generalize eq : rank i = n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    rcases Nat.lt_trichotomy (rank (dest i)) (rank i) with early | same | late
    · exact ok.distinct _ _ (ih _ (eq ▸ early) (dest i) rfl)
    · exact ok.serial _ _ same
    · exact False.elim (short (dest i) (ok.legal i (dest i) late))

/-- No site is initially a goal, independently of the schedule. -/
theorem disjointSites
    (pos : ∀ i, 0 < gap (ends i false) (ends i true))
    (far : ∀ i j, i ≠ j → four (sq (1 : Real)) ≤ gap (ends i false) (ends j true))
    (i j : ι) : ends i false ≠ ends j true := by
  have h : 0 < gap (ends i false) (ends j true) := by
    by_cases eq : i = j
    · subst j
      exact pos i
    have a : 0 < sq (1 : Real) := mul_pos zero_lt_one zero_lt_one
    have b := add_pos a (le_of_lt a)
    exact lt_of_lt_of_le (add_pos b (le_of_lt b)) (far i j eq)
  intro eq
  rw [eq] at h
  apply h
  apply le_of_eq
  unfold gap norm sq diff
  dsimp only
  cring

theorem mustMove (short : ∀ i, gap (ends i false) (ends i true) < four (sq (1 : Real)))
    (pos : ∀ i, 0 < gap (ends i false) (ends i true))
    (dest : ι → ι) (rank : ι → Nat) (ok : Schedule ends dest rank) (i : ι) :
    dest i = i ∧ ends i false ≠ ends (dest i) true := by
  rw [forced ends short dest rank ok i]
  refine ⟨rfl, fun eq => ?_⟩
  have h := pos i
  rw [eq] at h
  have z (p : Point Real) : gap p p = 0 := by
    unfold gap norm sq diff
    dsimp only
    cring
  rw [z] at h
  exact lt_irrefl _ h

#print axioms RelRoots.Real.complete
#print axioms Discs.continuous
#print axioms Discs.forced
#print axioms Discs.disjointSites
#print axioms Discs.mustMove
#print axioms realSlides
end
end Discs
