import Std
namespace Discs

-- Ring and order laws used below. No division or completeness.
class Exact (R : Type) [Zero R] [Add R] [Mul R] [Neg R] [LE R] [LT R] : Prop where
  aa (a b c : R) : a+b+c = a+(b+c)
  ac (a b : R) : a+b = b+a
  ma (a b c : R) : a*b*c = a*(b*c)
  mc (a b : R) : a*b = b*a
  dist (a b c : R) : a*(b+c) = a*b+a*c
  az (a : R) : a+0 = a
  an (a : R) : a + -a = 0
  nn (a : R) : -(-a) = a
  na (a b : R) : -(a+b) = -a + -b
  mn (a b : R) : a * -b = -(a*b)
  square (a : R) : 0 ≤ a*a
  posSquare {a : R} : 0 < a → 0 < a*a
  nonneg {a b : R} : 0 ≤ a → 0 ≤ b → 0 ≤ a*b
  refl (a : R) : a ≤ a
  plus {a b c d : R} : a ≤ b → c ≤ d → a+c ≤ b+d
  grow {a b c : R} : a ≤ b → 0 ≤ c → c*a ≤ c*b
  strict {a b c : R} : a < b → 0 < c → c*a < c*b
  before {a b c : R} : a ≤ b → b < c → a < c
  after {a b c : R} : a < b → b ≤ c → a < c
  shift {a b : R} (c : R) : a < b → c+a < c+b
  cancel {a b c : R} : a+c < b+c → a < b
  half {a b : R} : a+a < b+b → a < b

variable {R : Type} [Zero R] [Add R] [Mul R] [Neg R] [LE R] [LT R] [Exact R]
open Exact
local instance : Std.Associative (α:=R) (· + ·) := ⟨aa⟩
local instance : Std.Commutative (α:=R) (· + ·) := ⟨ac⟩
local instance : Std.Associative (α:=R) (· * ·) := ⟨ma⟩
local instance : Std.Commutative (α:=R) (· * ·) := ⟨mc⟩

theorem distR (a b c : R) : (a+b)*c = a*c+b*c := by rw [mc,dist,mc c a,mc c b]
theorem negL (a b : R) : -a*b = -(a*b) := by rw [mc,mn,mc]
def four (a : R) := (a+a)+(a+a)
def sq (a : R) := a*a
abbrev Point (R : Type) := R × R
def norm (a : Point R) := sq a.1 + sq a.2
def diff (a b : Point R) : Point R := (a.1 + -b.1,a.2 + -b.2)
def blend (p q : R) (a b : Point R) : Point R := (p*a.1+q*b.1,p*a.2+q*b.2)
def gap (a b : Point R) := norm (diff a b)

theorem component (p q a b : R) :
    sq (p*a+q*b) + p*q*sq (a + -b) =
      (p+q)*(p*sq a + q*sq b) := by
  have E : sq (a + -b) = (a*a+b*b) + (-(a*b) + -(a*b)) := by
    simp only [sq,dist,distR,mn,negL,nn,na]
    rw [mc b a]; ac_rfl
  rw [E]
  have e : p*q*(a*b) = p*a*(q*b) := by ac_rfl
  simp only [sq,dist,distR,mn,e]
  rw [mc (q*b) (p*a)]
  have c := an (p*a*(q*b))
  calc
    _ = (p*a*(p*a) + q*b*(q*b) + (p*q*(a*a)+p*q*(b*b))) +
        ((p*a*(q*b) + -(p*a*(q*b))) + (p*a*(q*b) + -(p*a*(q*b)))) := by ac_rfl
    _ = _ := by rw [c,az,az]; ac_rfl

theorem identity (p q : R) (a b : Point R) :
    norm (blend p q a b) + p*q*gap a b =
      (p+q)*(p*norm a + q*norm b) := by
  unfold gap norm blend diff
  dsimp only
  rw [dist (p*q)]
  calc
    _ = (sq (p*a.1+q*b.1)+p*q*sq (a.1 + -b.1)) +
      (sq (p*a.2+q*b.2)+p*q*sq (a.2 + -b.2)) := by ac_rfl
    _ = _ := by rw [component,component]; simp only [dist,distR]; ac_rfl

theorem weights (p q : R) : four (p*q) ≤ sq (p+q) := by
  have e : sq (p+q) = four (p*q) + (p + -q)*(p + -q) := by
    have c := an (p*q)
    simp only [four,sq,dist,distR,mn,negL,nn,na]
    rw [mc q p]
    symm
    calc
      _ = (p*p + p*q + (p*q + q*q)) + ((p*q + -(p*q)) + (p*q + -(p*q))) := by ac_rfl
      _ = _ := by rw [c,az,az]
  rw [e]
  simpa only [az] using plus (refl (four (p*q))) (square (p + -q))

theorem penalty {p q d u : R} (sum : 0 < p+q)
    (nd : 0 ≤ d) (cap : d < four u) : p*q*d < sq (p+q)*u := by
  have small := grow (weights p q) nd
  rw [mc d (four _), mc d] at small
  have h := before small (strict cap (posSquare sum))
  simp only [four,dist,distR] at h
  exact half (half (by simpa only [sq,dist,distR] using h))

theorem clearance {p q c u : R} {a b : Point R}
    (pp : 0 ≤ p) (pq : 0 ≤ q) (sum : 0 < p+q)
    (ha : c+u ≤ norm a) (hb : c+u ≤ norm b) (cap : gap a b < four u) :
    sq (p+q)*c < norm (blend p q a b) := by
  have ng : 0 ≤ gap a b := by
    have e := plus (square (diff a b).1) (square (diff a b).2)
    rw [az] at e; exact e
  have small := penalty sum ng cap
  have pos := plus pp pq
  rw [az] at pos
  have h := grow (plus (grow ha pp) (grow hb pq)) pos
  rw [← distR p q (c+u), ← ma,dist, ← identity] at h
  exact cancel (after (shift (sq (p+q)*c) small) h)

theorem translate (a b z : Point R) :
    gap (diff a z) (diff b z) = gap a b := by
  have e (x y v : R) : x + -v + -(y + -v) = x + -y := by
    rw [na,nn]
    calc
      _ = (x + -y) + (v + -v) := by ac_rfl
      _ = _ := by rw [an,az]
  unfold gap diff
  dsimp only; rw [e,e]

-- For any matched pair and any states of the other discs, test
-- the point at parameter q/(p+q), clearing the denominator.
-- unit and h are expressed in the same coordinate units.
theorem everyOrder {ι : Type} (ends : ι → Bool → Point R) (unit h : R)
    (sep : ∀ i j, i ≠ j → ∀ a b,
      four (sq unit) + sq h ≤ gap (ends i a) (ends j b))
    (cap : ∀ i, gap (ends i false) (ends i true) < four (sq h))
    (done : ι → Bool) (i j : ι) (ne : i ≠ j) (p q : R)
    (pp : 0 ≤ p) (pq : 0 ≤ q) (s : 0 < p+q) :
    sq (p+q)*four (sq unit) <
      norm (blend p q (diff (ends i false) (ends j (done j)))
                      (diff (ends i true) (ends j (done j)))) :=
  clearance pp pq s (sep i j ne false (done j)) (sep i j ne true (done j))
    (by rw [translate]; exact cap i)

instance : Exact Int where
  aa := Int.add_assoc
  ac := Int.add_comm
  ma := Int.mul_assoc
  mc := Int.mul_comm
  dist := Int.mul_add
  az := Int.add_zero
  an := Int.add_right_neg
  nn := Int.neg_neg
  na := fun _ _ => Int.neg_add
  mn := Int.mul_neg
  square := by
    intro a
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    have e := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at e; exact e
  posSquare := fun h => Int.mul_pos h h
  nonneg := Int.mul_nonneg
  refl := Int.le_refl
  plus := Int.add_le_add
  grow := Int.mul_le_mul_of_nonneg_left
  strict := Int.mul_lt_mul_of_pos_left
  before := Int.lt_of_le_of_lt
  after := Int.lt_of_lt_of_le
  shift := fun c h => Int.add_lt_add_left h c
  cancel := Int.lt_of_add_lt_add_right
  half := by intros; omega

theorem rationalSlides {n : Nat} (ends : Fin n → Bool → Point Int) (unit h : Int)
    (sep : ∀ i j, i ≠ j → ∀ a b,
      4*(unit*unit) + h*h ≤ gap (ends i a) (ends j b))
    (cap : ∀ i, gap (ends i false) (ends i true) < 4*(h*h))
    (done : Fin n → Bool) (i j : Fin n) (ne : i ≠ j) (p q : Int)
    (pp : 0 ≤ p) (pq : 0 ≤ q) (s : 0 < p+q) :
    (p+q)*(p+q)*(4*(unit*unit)) <
      norm (blend p q (diff (ends i false) (ends j (done j)))
                      (diff (ends i true) (ends j (done j)))) := by
  have fourEq (x : Int) : four (sq x) = 4*(x*x) := by unfold four sq; omega
  have r := everyOrder ends unit h
    (by intro i j m a b; rw [fourEq]; exact sep i j m a b)
    (by intro i; rw [fourEq]; exact cap i) done i j ne p q pp pq s
  rw [fourEq] at r; exact r
#print axioms identity
#print axioms clearance
#print axioms everyOrder
#print axioms rationalSlides
end Discs

-- Reports for the remaining results.
#print axioms Discs.distR
#print axioms Discs.negL
#print axioms Discs.component
#print axioms Discs.weights
#print axioms Discs.penalty
#print axioms Discs.translate
